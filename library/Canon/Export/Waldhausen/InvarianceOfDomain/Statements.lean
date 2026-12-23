/-
Invariance of domain into manifolds with boundary: statement.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Topology.Maps.Basic

/-!
# Invariance of domain into manifolds with boundary

A continuous injection of an open set of `ℝⁿ` into an `n`-manifold is open and avoids the boundary.
-/

open Set Topology

namespace Export

/-- **Invariance of domain.** Let `M` be a topological manifold of dimension `n`, possibly with
boundary, let `U` be open in `ℝⁿ` and let `j : ℝⁿ → M` be continuous on `U` and injective on `U`.
Then the restriction of `j` to `U` is an open embedding, that is, a homeomorphism of `U` onto an
open subset of `M`, and `j '' U` misses the boundary of `M`.

Catalogue: qt-thm-w-export-istopologicalmanifoldwithboundary-isopenembedding-of-injective
Convention: the dimension may be `0`; the boundary is then empty and the clause about it is asked in positive dimension alone. -/
theorem isOpenEmbedding_of_injective {n : ℕ} {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold n M) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {j : EuclideanSpace ℝ (Fin n) → M} (hj : ContinuousOn j U)
    (hji : InjOn j U) :
    IsOpenEmbedding (fun x : U => j x) ∧
      ∀ [NeZero n], Disjoint (j '' U) (TopManifold.boundary n M) :=
  sorry

end Export
