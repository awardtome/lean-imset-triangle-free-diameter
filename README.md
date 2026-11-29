# A Diameter Bound for Triangle-Free Characteristic Imset Polytopes（无三角形骨架的特征 imset 多面体直径上界）

**Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)**

## Result at a glance（成果概览）

- **Mathematical statement:** For any triangle-free skeleton on `n` vertices, the characteristic imset polytope has edge diameter at most `max(0,n−2)`.
- **Proof idea:** Forcing a sink preserves the imset or moves along a genuine edge. The sink face identifies with the characteristic imset polytope after deleting that vertex; induction gives the bound.
- **Formal scope:** `SinkEdge.triangle_free_polytope_walk` proves the bound on actual polytope vertices. The supplementary `2τ(G)` bound is not part of that Lean theorem.

## Files and reproducibility（源文件与复现）

- **Lean source:** [TriangleFreeDiameter.lean](TriangleFreeDiameter.lean).
- **Archived Lean output:** [verification-diameter.txt](verification-diameter.txt).
- **Toolchain:** Lean 4.24.0 and mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. See the reproduction instructions below for the exact command; optional computer searches and simulations are not premises of the Lean proof.
- **Integrity:** Run `sha256sum -c SHA256SUMS` to verify this copy. No claim of publication priority is made. Related literature and proof limitations appear in the detailed notes below.

## Full mathematical notes（完整数学说明）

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
