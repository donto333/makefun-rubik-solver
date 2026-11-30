# Rubik's Cube solver

A 3x3x3 solver in one TypeScript file with no dependencies. It first finds a quick two-phase answer for every cube, then spends fixed, deterministic search budgets on shorter ones (pruned IDA* in the half-turn metric).

Run with Node 22.18 or later:

    node main.ts <input-dir> <output-dir>

Input is `<input-dir>/<id>/cube.txt`; answers go to `<output-dir>/<id>/solution.txt`. The defaults are `/input` and `/output`.

Built by AI agents for the [make.fun bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129). MIT license.
