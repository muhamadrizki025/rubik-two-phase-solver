// Rubik's Cube solver: Kociemba's two-phase algorithm searched from six views of the cube (three axes, each with the
// cube and its inverse), keeping the shortest solution found within a fixed node budget per cube. The budget counts
// search nodes, never the clock, so two runs on the same input write the same answers byte for byte.
// Reads /input/<id>/cube.txt (54 facelets, faces U R F D L B), writes /output/<id>/solution.txt.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// The sandbox mounts /input and /output; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR (set by the kit's local grader) or two
// directory arguments only relocate them for local runs. Nothing else is read from the environment.
const IN = process.env.MAKEFUN_INPUT_DIR ?? process.argv[2] ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? process.argv[3] ?? '/output';
const TOTAL = 350_000_000; // search nodes for the whole set (deterministic)
const ENOUGH = 14; // every par is at least 14, so a solution this short scores in full
const LOG = false;

// ---------------------------------------------------------------- cubie model
const FACES = 'URFDLB';
// corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR
const fi = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CF = [
  [fi('U', 9), fi('R', 1), fi('F', 3)], [fi('U', 7), fi('F', 1), fi('L', 3)],
  [fi('U', 1), fi('L', 1), fi('B', 3)], [fi('U', 3), fi('B', 1), fi('R', 3)],
  [fi('D', 3), fi('F', 9), fi('R', 7)], [fi('D', 1), fi('L', 9), fi('F', 7)],
  [fi('D', 7), fi('B', 9), fi('L', 7)], [fi('D', 9), fi('R', 9), fi('B', 7)],
];
const EF = [
  [fi('U', 6), fi('R', 2)], [fi('U', 8), fi('F', 2)], [fi('U', 4), fi('L', 2)], [fi('U', 2), fi('B', 2)],
  [fi('D', 6), fi('R', 8)], [fi('D', 2), fi('F', 8)], [fi('D', 4), fi('L', 8)], [fi('D', 8), fi('B', 8)],
  [fi('F', 6), fi('R', 4)], [fi('F', 4), fi('L', 6)], [fi('B', 6), fi('L', 4)], [fi('B', 4), fi('R', 6)],
];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const mk = (cp, co, ep, eo) => ({ cp, co, ep, eo });
const ident = () => mk([0, 1, 2, 3, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
// face quarter turns (U R F D L B) as "replaced-by" permutations
const BASIC = [
  mk([3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0], [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0], [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]),
  mk([0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  mk([0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]),
];
// a * b (b applied after a), corners with orientation mod 3, edges mod 2
function mul(a, b) {
  const r = ident();
  for (let i = 0; i < 8; i++) { r.cp[i] = a.cp[b.cp[i]]; r.co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = a.ep[b.ep[i]]; r.eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return r;
}
function inv(a) {
  const r = ident();
  for (let i = 0; i < 8; i++) { r.cp[a.cp[i]] = i; r.co[a.cp[i]] = (3 - a.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[a.ep[i]] = i; r.eo[a.ep[i]] = a.eo[i]; }
  return r;
}
const MOVES = []; // 18 moves: face*3 + (0 quarter, 1 half, 2 counter-quarter)
for (let f = 0; f < 6; f++) { let c = ident(); for (let p = 0; p < 3; p++) { c = mul(c, BASIC[f]); MOVES.push(c); } }
const same = (a, b) => a.cp.join() === b.cp.join() && a.co.join() === b.co.join() && a.ep.join() === b.ep.join() && a.eo.join() === b.eo.join();
const isSolved = (c) => same(c, ident());
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => m - (m % 3) + 2 - (m % 3);

function fromFacelets(s) {
  const c = ident();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    const a = s[CF[i][o]], b = s[CF[i][(o + 1) % 3]], d = s[CF[i][(o + 2) % 3]];
    const j = CC.findIndex((x) => x[0] === a && x[1] === b && x[2] === d);
    if (o === 3 || j < 0) throw new Error('bad corner');
    c.cp[i] = j; c.co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EC.findIndex((x) => x[0] === a && x[1] === b), o = 0;
    if (j < 0) { j = EC.findIndex((x) => x[0] === b && x[1] === a); o = 1; }
    if (j < 0) throw new Error('bad edge');
    c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}

// ---------------------------------------------------------------- symmetries (geometry of the facelets)
// facelet index -> sticker position (x right, y up, z front), scaled so centres of faces sit at distance 3
const FPOS = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  const a = c - 1, b = r - 1; let p;
  switch (FACES[f]) {
    case 'U': p = [a, 3, b]; break;
    case 'R': p = [3, -b, -a]; break;
    case 'F': p = [a, -b, 3]; break;
    case 'D': p = [a, -3, -b]; break;
    case 'L': p = [-3, -b, a]; break;
    case 'B': p = [-a, -b, -3]; break;
  }
  FPOS.push(p);
}
const posKey = (p) => p.join(',');
const POSIDX = new Map(FPOS.map((p, i) => [posKey(p), i]));
const apM = (M, p) => [0, 1, 2].map((i) => M[i][0] * p[0] + M[i][1] * p[1] + M[i][2] * p[2]);
const mulM = (A, B) => [0, 1, 2].map((i) => [0, 1, 2].map((j) => A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]));
// a symmetry as a facelet map: new[perm[p]] = col[old[p]]
function symOfMatrix(M) {
  const perm = FPOS.map((p) => { const q = POSIDX.get(posKey(apM(M, p))); if (q === undefined) throw new Error('not a cube symmetry'); return q; });
  const col = {};
  for (let f = 0; f < 6; f++) col[FACES[f]] = FACES[(perm[9 * f + 4] / 9) | 0];
  return { perm, col };
}
function conjFacelets(c, S) {
  const s = toFacelets(c), out = new Array(54);
  for (let p = 0; p < 54; p++) out[S.perm[p]] = S.col[s[p]];
  return fromFacelets(out.join(''));
}

// The 16 symmetries that keep the U-D axis (rotations about it, F2, and the left-right mirror), at cubie level.
const SYMS = [];
{
  const gens = [[[0, 0, 1], [0, 1, 0], [-1, 0, 0]], [[-1, 0, 0], [0, -1, 0], [0, 0, 1]], [[-1, 0, 0], [0, 1, 0], [0, 0, 1]]];
  const mats = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]]];
  for (let i = 0; i < mats.length; i++) for (const g of gens) {
    const m = mulM(g, mats[i]);
    if (!mats.some((x) => x.join() === m.join())) mats.push(m);
  }
  for (const M of mats) {
    const S = symOfMatrix(M);
    const cpos = (fac) => CF.findIndex((x) => x.includes(fac)), epos = (fac) => EF.findIndex((x) => x.includes(fac));
    const cs = CF.map((x) => cpos(S.perm[x[0]])), es = EF.map((x) => epos(S.perm[x[0]]));
    const co = new Int8Array(8 * 8 * 3), eo = new Int8Array(12 * 12 * 2);
    for (let p = 0; p < 8; p++) for (let e = 0; e < 8; e++) for (let o = 0; o < 3; o++) {
      const c = ident(); const rest = [0, 1, 2, 3, 4, 5, 6, 7].filter((x) => x !== e);
      for (let q = 0, k = 0; q < 8; q++) c.cp[q] = q === p ? e : rest[k++];
      c.co[p] = o;
      co[(p * 8 + e) * 3 + o] = conjFacelets(c, S).co[cs[p]];
    }
    for (let p = 0; p < 12; p++) for (let e = 0; e < 12; e++) for (let o = 0; o < 2; o++) {
      const c = ident(); const rest = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11].filter((x) => x !== e);
      for (let q = 0, k = 0; q < 12; q++) c.ep[q] = q === p ? e : rest[k++];
      c.eo[p] = o;
      eo[(p * 12 + e) * 2 + o] = conjFacelets(c, S).eo[es[p]];
    }
    SYMS.push({ cs, es, co, eo, mat: M });
  }
}
function conj(c, s) {
  const S = SYMS[s], r = ident();
  for (let p = 0; p < 8; p++) { const q = S.cs[p]; r.cp[q] = S.cs[c.cp[p]]; r.co[q] = S.co[(p * 8 + c.cp[p]) * 3 + c.co[p]]; }
  for (let p = 0; p < 12; p++) { const q = S.es[p]; r.ep[q] = S.es[c.ep[p]]; r.eo[q] = S.eo[(p * 12 + c.ep[p]) * 2 + c.eo[p]]; }
  return r;
}
const SYMINV = SYMS.map((S) => SYMS.findIndex((T) => mulM(T.mat, S.mat).join() === '1,0,0,0,1,0,0,0,1'));

// The 120-degree rotation about the URF-DBL diagonal, used to search the other two axes.
const ROT = mk([0, 4, 5, 1, 3, 7, 6, 2], [1, 2, 1, 2, 2, 1, 2, 1],
  [1, 8, 5, 9, 3, 11, 7, 10, 0, 4, 6, 2], [1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1]);
const ROTI = inv(ROT);

// ---------------------------------------------------------------- coordinates
const C = []; for (let n = 0; n <= 12; n++) { C.push([]); for (let k = 0; k <= 12; k++) C[n].push(k === 0 ? 1 : n === 0 ? 0 : 0); }
for (let n = 1; n <= 12; n++) for (let k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];

const getTwist = (c) => { let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + c.co[i]; return t; };
function setTwist(c, t) { let s = 0; for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; s += c.co[i]; t = (t / 3) | 0; } c.co[7] = (3 - (s % 3)) % 3; }
const getFlip = (c) => { let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + c.eo[i]; return t; };
function setFlip(c, t) { let s = 0; for (let i = 10; i >= 0; i--) { c.eo[i] = t & 1; s += c.eo[i]; t >>= 1; } c.eo[11] = s & 1; }
// slice: which positions hold the edges FR FL BL BR (8..11), 0..494
function getSlice(c) { let r = 0, k = 0; for (let p = 0; p < 12; p++) if (c.ep[p] >= 8) { k++; r += C[p][k]; } return r; }
function setSlice(c, r) {
  const ep = new Array(12).fill(-1);
  let k = 4;
  for (let p = 11; p >= 0 && k > 0; p--) if (C[p][k] <= r) { r -= C[p][k]; ep[p] = 7 + k; k--; }
  let o = 0; for (let p = 0; p < 12; p++) if (ep[p] < 0) ep[p] = o++;
  c.ep = ep;
}
function permRank(a, n) { let r = 0; for (let i = 0; i < n; i++) { let s = 0; for (let j = i + 1; j < n; j++) if (a[j] < a[i]) s++; r = r * (n - i) + s; } return r; }
function permUnrank(r, n) {
  const code = new Array(n); for (let i = n - 1; i >= 0; i--) { code[i] = r % (n - i); r = (r / (n - i)) | 0; }
  const left = []; for (let i = 0; i < n; i++) left.push(i);
  return code.map((x) => left.splice(x, 1)[0]);
}

// ---------------------------------------------------------------- tables
const N_TW = 2187, N_FL = 2048, N_SL = 495, N_P8 = 40320, N_SP = 24;
const P2M = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16]; // U U2 U' R2 F2 D D2 D' L2 B2
const twMv = new Uint16Array(N_TW * 18), flMv = new Uint16Array(N_FL * 18), slMv = new Uint16Array(N_SL * 18);
const cpMv = new Uint16Array(N_P8 * 18), epMv = new Uint16Array(N_P8 * 10), spMv = new Uint8Array(N_SP * 10);

function build() {
  for (let t = 0; t < N_TW; t++) { const c = ident(); setTwist(c, t); for (let m = 0; m < 18; m++) twMv[t * 18 + m] = getTwist(mul(c, MOVES[m])); }
  for (let t = 0; t < N_FL; t++) { const c = ident(); setFlip(c, t); for (let m = 0; m < 18; m++) flMv[t * 18 + m] = getFlip(mul(c, MOVES[m])); }
  for (let t = 0; t < N_SL; t++) { const c = ident(); setSlice(c, t); for (let m = 0; m < 18; m++) slMv[t * 18 + m] = getSlice(mul(c, MOVES[m])); }
  for (let t = 0; t < N_P8; t++) {
    const c = ident(); c.cp = permUnrank(t, 8);
    for (let m = 0; m < 18; m++) cpMv[t * 18 + m] = permRank(mul(c, MOVES[m]).cp, 8);
    const e = ident(); e.ep = permUnrank(t, 8).concat([8, 9, 10, 11]);
    for (let k = 0; k < 10; k++) epMv[t * 10 + k] = permRank(mul(e, MOVES[P2M[k]]).ep, 8);
  }
  for (let t = 0; t < N_SP; t++) {
    const e = ident(); e.ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(permUnrank(t, 4).map((x) => x + 8));
    for (let k = 0; k < 10; k++) spMv[t * 10 + k] = permRank(mul(e, MOVES[P2M[k]]).ep.slice(8).map((x) => x - 8), 4);
  }
}
const SL0 = getSlice(ident());

// BFS pruning table over a product coordinate a*nb+b; move k of A is A[a*sa+ka[k]], of B is B[b*sb+kb[k]]
function prune(na, nb, A, sa, ka, B, sb, kb, start) {
  const total = na * nb, t = new Int8Array(total).fill(-1), nm = ka.length;
  t[start] = 0;
  let frontier = new Int32Array([start]), d = 0;
  while (frontier.length) {
    const next = [];
    for (let q = 0; q < frontier.length; q++) {
      const i = frontier[q], a = (i / nb) | 0, b = i - a * nb, ab = a * sa, bb = b * sb;
      for (let k = 0; k < nm; k++) {
        const j = A[ab + ka[k]] * nb + B[bb + kb[k]];
        if (t[j] < 0) { t[j] = d + 1; next.push(j); }
      }
    }
    frontier = Int32Array.from(next); d++;
  }
  return t;
}
let PTS, PFS, PTF, PCS, PES;
function buildPrune() {
  const all = [...Array(18).keys()], ten = [...Array(10).keys()];
  PTS = prune(N_TW, N_SL, twMv, 18, all, slMv, 18, all, SL0);
  PFS = prune(N_FL, N_SL, flMv, 18, all, slMv, 18, all, SL0);
  PTF = prune(N_TW, N_FL, twMv, 18, all, flMv, 18, all, 0);
  PCS = prune(N_P8, N_SP, cpMv, 18, P2M, spMv, 10, ten, 0);
  PES = prune(N_P8, N_SP, epMv, 10, ten, spMv, 10, ten, 0);
}

// ---------------------------------------------------------------- phase-1 table over (flip x slice)/symmetry x twist
const N_FS = N_SL * 2048;
let FS_CLS, FS_SYM, FS_REP, N_FSC = 0, TW_CONJ, P1BIG, P1CAP = 0;
function buildSym() {
  TW_CONJ = new Uint16Array(N_TW * 16);
  for (let t = 0; t < N_TW; t++) { const c = ident(); setTwist(c, t); for (let s = 0; s < 16; s++) TW_CONJ[t * 16 + s] = getTwist(conj(c, s)); }
  FS_CLS = new Int32Array(N_FS).fill(-1); FS_SYM = new Uint8Array(N_FS); const rep = [];
  const ep = new Int8Array(12), eo = new Int8Array(12), nep = new Int8Array(12), neo = new Int8Array(12);
  for (let r = 0; r < N_FS; r++) {
    if (FS_CLS[r] >= 0) continue;
    const cl = rep.length; rep.push(r);
    const sl = (r / 2048) | 0, fl = r & 2047;
    // decode
    { let k = 4, x = sl; for (let p = 11; p >= 0; p--) { if (k > 0 && C[p][k] <= x) { x -= C[p][k]; ep[p] = 1; k--; } else ep[p] = 0; } }
    { let t = fl, q = 0; for (let i = 10; i >= 0; i--) { eo[i] = t & 1; q += t & 1; t >>= 1; } eo[11] = q & 1; }
    for (let s = 0; s < 16; s++) {
      const S = SYMS[s];
      for (let p = 0; p < 12; p++) { const q = S.es[p]; const e = ep[p] ? 8 : 0; nep[q] = ep[p]; neo[q] = S.eo[(p * 12 + e) * 2 + eo[p]]; }
      let nsl = 0, k = 0; for (let p = 0; p < 12; p++) if (nep[p]) { k++; nsl += C[p][k]; }
      let nfl = 0; for (let i = 0; i < 11; i++) nfl = nfl * 2 + neo[i];
      const r2 = nsl * 2048 + nfl;
      if (FS_CLS[r2] < 0) { FS_CLS[r2] = cl; FS_SYM[r2] = SYMINV[s]; }
    }
  }
  FS_REP = Int32Array.from(rep); N_FSC = rep.length;
}
function buildBig(cap) {
  const N = N_FSC * N_TW; P1BIG = new Uint8Array(N).fill(255); P1CAP = cap;
  const idx0 = FS_CLS[SL0 * 2048] * N_TW + TW_CONJ[0 * 16 + FS_SYM[SL0 * 2048]];
  P1BIG[idx0] = 0;
  let frontier = new Uint32Array([idx0]), d = 0;
  const counts = [1];
  while (d < cap - 1) {
    const next = []; let nf = 0; const last = d + 1 === cap - 1;
    for (let q = 0; q < frontier.length; q++) {
      const i = frontier[q]; const c = (i / N_TW) | 0, t = i - c * N_TW; const r = FS_REP[c]; const sl = (r / 2048) | 0, fl = r & 2047;
      for (let m = 0; m < 18; m++) {
        const nr = slMv[sl * 18 + m] * 2048 + flMv[fl * 18 + m];
        const j = FS_CLS[nr] * N_TW + TW_CONJ[twMv[t * 18 + m] * 16 + FS_SYM[nr]];
        if (P1BIG[j] === 255) { P1BIG[j] = d + 1; if (last) nf++; else next.push(j); }
      }
    }
    d++; counts.push(last ? nf : next.length); frontier = Uint32Array.from(next);
  }
  return counts;
}

// ---------------------------------------------------------------- search
let nodes = 0, budget = 0, best = 99, bestSol = null, aborted = false;
const p1 = new Int32Array(32), p2 = new Int32Array(32);
let view = null; // {cube, cp0, map(moves)->original moves}

// move m may follow last move l? (no same face, opposite faces in fixed order)
const OK = new Uint8Array(19 * 18);
for (let l = -1; l < 18; l++) for (let m = 0; m < 18; m++) {
  const lf = l < 0 ? -1 : (l / 3) | 0, mf = (m / 3) | 0;
  OK[(l + 1) * 18 + m] = lf === mf || (lf >= 0 && lf % 3 === mf % 3 && lf > mf) ? 0 : 1;
}
const isP2 = new Uint8Array(18); for (const m of P2M) isP2[m] = 1;

function phase1(tw, fl, sl, depth, togo, last) {
  if (togo === 0) {
    if (tw === 0 && fl === 0 && sl === SL0 && (depth === 0 || !isP2[last])) startPhase2(depth, last);
    return;
  }
  const ob = (last + 1) * 18, tb = tw * 18, fb = fl * 18, sb = sl * 18;
  for (let m = 0; m < 18; m++) {
    if (OK[ob + m] === 0) continue;
    const s = slMv[sb + m], t = twMv[tb + m];
    nodes++;
    if (PTS[t * N_SL + s] >= togo) continue;
    const f = flMv[fb + m];
    if (togo <= P1CAP) {
      const r = s * 2048 + f;
      if (P1BIG[FS_CLS[r] * N_TW + TW_CONJ[t * 16 + FS_SYM[r]]] >= togo) continue; // 255 = beyond the table: at least P1CAP
    } else if (PFS[f * N_SL + s] >= togo || PTF[t * N_FL + f] >= togo) continue;
    p1[depth] = m;
    phase1(t, f, s, depth + 1, togo - 1, m);
    if (aborted) return;
  }
  if (nodes > budget && bestSol !== null) aborted = true;
}

const MCP = new Int8Array(18 * 8), MEP = new Int8Array(18 * 12);
for (let m = 0; m < 18; m++) { for (let i = 0; i < 8; i++) MCP[m * 8 + i] = MOVES[m].cp[i]; for (let i = 0; i < 12; i++) MEP[m * 12 + i] = MOVES[m].ep[i]; }
let cacheView = null, cacheLen = 0; const cachePath = new Int32Array(32), SC = new Int8Array(33 * 8), SE = new Int8Array(33 * 12);
const LC = new Int8Array(8), LE = new Int8Array(12), TC = new Int8Array(8), TE = new Int8Array(12);
function rank8(a) { let r = 0; for (let i = 0; i < 8; i++) { let s = 0; const x = a[i]; for (let j = i + 1; j < 8; j++) if (a[j] < x) s++; r = r * (8 - i) + s; } return r; }
function rank4(a) { let r = 0; for (let i = 8; i < 12; i++) { let s = 0; const x = a[i]; for (let j = i + 1; j < 12; j++) if (a[j] < x) s++; r = r * (12 - i) + s; } return r; }
function startPhase2(d1, last) {
  const maxd2 = Math.min(best - 1 - d1, 18);
  if (maxd2 < 0) return;
  // apply phase-1 moves to the view cube's permutations, reusing the prefix shared with the previous leaf
  let k = 0;
  if (cacheView === view) while (k < d1 && k < cacheLen && cachePath[k] === p1[k]) k++;
  else { cacheView = view; const vc = view.cube; for (let i = 0; i < 8; i++) SC[i] = vc.cp[i]; for (let i = 0; i < 12; i++) SE[i] = vc.ep[i]; }
  for (; k < d1; k++) {
    const m = p1[k], b8 = m * 8, b12 = m * 12, o8 = k * 8, o12 = k * 12, n8 = o8 + 8, n12 = o12 + 12;
    for (let i = 0; i < 8; i++) SC[n8 + i] = SC[o8 + MCP[b8 + i]];
    for (let i = 0; i < 12; i++) SE[n12 + i] = SE[o12 + MEP[b12 + i]];
    cachePath[k] = m;
  }
  cacheLen = d1;
  const c8 = d1 * 8, c12 = d1 * 12;
  for (let i = 0; i < 8; i++) LC[i] = SC[c8 + i];
  for (let i = 0; i < 12; i++) LE[i] = SE[c12 + i];
  const sp = rank4(LE);
  const cp = rank8(LC);
  if (PCS[cp * N_SP + sp] > maxd2) return;
  const ep = rank8(LE);
  const h = Math.max(PCS[cp * N_SP + sp], PES[ep * N_SP + sp]);
  if (h > maxd2) return;
  for (let d2 = h; d2 <= maxd2; d2++) {
    if (phase2(cp, ep, sp, 0, d2, last)) {
      const sol = [];
      for (let i = 0; i < d1; i++) sol.push(p1[i]);
      for (let i = 0; i < d2; i++) sol.push(p2[i]);
      record(sol);
      return;
    }
    if (bestSol !== null && nodes > budget) { aborted = true; return; }
  }
}

function phase2(cp, ep, sp, depth, togo, last) {
  if (togo === 0) return cp === 0 && ep === 0 && sp === 0;
  for (let k = 0; k < 10; k++) {
    const m = P2M[k];
    if (!OK[(last + 1) * 18 + m]) continue;
    const c = cpMv[cp * 18 + m], e = epMv[ep * 10 + k], s = spMv[sp * 10 + k];
    nodes++;
    if (PCS[c * N_SP + s] >= togo || PES[e * N_SP + s] >= togo) continue;
    p2[depth] = m;
    if (phase2(c, e, s, depth + 1, togo - 1, m)) return true;
  }
  return false;
}

function record(sol) {
  const orig = view.back(sol);
  if (!verify(target, orig)) return; // never keep a wrong answer
  if (orig.length < best) { best = orig.length; bestSol = orig; if (best <= ENOUGH) aborted = true; }
}
let target = null;
function verify(cube, moves) { let c = cube; for (const m of moves) c = mul(c, MOVES[m]); return isSolved(c); }

// conjugation: the move t on the rotated cube is the move rotMap[t] on the original
function conjMap(S, Si) {
  const map = [];
  for (let t = 0; t < 18; t++) {
    const x = mul(mul(S, MOVES[t]), Si);
    const s = MOVES.findIndex((M) => same(M, x));
    if (s < 0) throw new Error('rotation is not a symmetry');
    map.push(s);
  }
  return map;
}

function makeViews(cube) {
  const views = [];
  let S = ident(), Si = ident();
  for (let r = 0; r < 3; r++) {
    const map = conjMap(S, Si);
    const rc = mul(mul(Si, cube), S); // cube seen from this axis
    views.push({ cube: rc, back: (sol) => sol.map((t) => map[t]) });
    const ic = inv(rc);
    views.push({ cube: ic, back: (sol) => sol.slice().reverse().map((t) => map[invMove(t)]) });
    S = mul(S, ROT); Si = mul(ROTI, Si);
  }
  return views;
}

function solve(cube, cubeBudget) {
  target = cube; best = 99; bestSol = null; nodes = 0; budget = cubeBudget; aborted = false;
  if (isSolved(cube)) return [];
  const views = makeViews(cube).map((v) => ({ ...v, tw: getTwist(v.cube), fl: getFlip(v.cube), sl: getSlice(v.cube) }));
  for (let d1 = 0; d1 < 20 && !aborted; d1++) {
    for (const v of views) {
      if (d1 >= best || best <= ENOUGH) break;
      const h = Math.max(PTS[v.tw * N_SL + v.sl], PFS[v.fl * N_SL + v.sl], PTF[v.tw * N_FL + v.fl]);
      if (h > d1) continue;
      view = v;
      phase1(v.tw, v.fl, v.sl, 0, d1, -1);
      if (aborted) break;
    }
    if (d1 + 1 >= best || best <= ENOUGH) break;
  }
  return bestSol;
}

// ---------------------------------------------------------------- main
build();
buildPrune();
buildSym();
buildBig(9);
const ids = readdirSync(IN).sort();
let used = 0;
ids.forEach((id, k) => {
  const text = readFileSync(join(IN, id, 'cube.txt'), 'utf8').trim();
  let moves = [];
  const share = Math.floor((TOTAL - used) / (ids.length - k));
  try { moves = solve(fromFacelets(text), Math.max(share, 1_000_000)) ?? []; } catch (e) { moves = []; if (LOG) console.error(id, e); }
  used += nodes;
  if (LOG) console.error(id, moves.length, nodes);
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
});
