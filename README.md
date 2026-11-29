# Two-phase Rubik's Cube solver

Entry for the make.fun Rubik's Cube solver bounty (rubiks-cube-solver-01-run-20261129).

`node main.ts` reads `/input/<id>/cube.txt` (54 facelets, Kociemba order U R F D L B) for every instance and writes
`/output/<id>/solution.txt` (half-turn metric moves). Kociemba's two-phase search runs from six views of each cube
(three axes, cube and inverse) with a symmetry-reduced flip-slice x twist phase-1 pruning table built at start-up,
and keeps the shortest solution found within a fixed search-node budget. No clock, no randomness: two runs write
the same bytes.

Local test: `node main.ts <inputDir> <outputDir>`.

MIT licensed.
