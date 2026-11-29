# Triangle-free fixed-skeleton characteristic imset diameter

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

For a finite simple triangle-free graph G on n ≥ 2 vertices, any two vertices of
the characteristic imset polytope CIM_G can be joined by at most n−2 edges of
that polytope. The bound is truncated at zero for n < 2 in the Lean statement.

The theorem is `SinkEdge.triangle_free_polytope_walk`. The relation `WalkLE`
counts actual nondegenerate segments that are extreme faces of Mathlib's convex
hull. No step is based merely on similarity of DAGs. The source uses additional
constant empty and singleton coordinates; they do not change adjacency.
`SinkEdge.triangle_free_diameter_le` is the version with explicit DAG
representatives. `SinkEdge.all_triangle_free_sink_moves` formalizes the local
unchanged-or-edge rule. The proof uses a sink face affinely identified with the
polytope for G−v and then inducts on n.

This establishes the triangle-free case only. It does not prove a diameter
bound of n−1 for arbitrary fixed skeletons. The 2τ(G) bound in the notes is
separate and not certified in this file. Related prior work includes Restadh
arXiv:2302.03647 §2 (general |E| upper bound, tree case) and Linusson, Restadh,
and Solus, doi:10.1016/j.ijar.2025.109606 (edge structure for trees and cycles).
No priority claim is made.

## Reproduce

Use Lean 4.24.0 and mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
In that mathlib checkout, run:

```sh
lake exe cache get Mathlib.Analysis.Convex.Extreme Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake env lean /absolute/path/to/TriangleFreeDiameter.lean
```

Compare `verification-diameter.txt`. The reported axioms are only Lean's usual
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or added axioms.
