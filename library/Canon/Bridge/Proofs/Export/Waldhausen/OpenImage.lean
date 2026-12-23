/-
Invariance of domain for maps of open Euclidean sets into manifolds with boundary, over
`TopManifold.IsTopologicalManifold`.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage

/-!
# Open images of Euclidean sets in a manifold

The invariance of domain theorem of the other part of the library, stated over
`TopManifold.IsTopologicalManifold` and `TopManifold.boundary`, and completed by dimension `0`,
where a manifold is discrete.

## Main results

* `Export.isOpenEmbedding_domRestrict_of_injOn`: the restriction is an open embedding, in every
  dimension.
* `Export.disjoint_image_boundary_of_injOn`: its image misses the boundary.
-/

open Set Topology

namespace Export

variable {n : ℕ} {M : Type*} [TopologicalSpace M] {U : Set (EuclideanSpace ℝ (Fin n))}
  {j : EuclideanSpace ℝ (Fin n) → M}

/-- A map of `ℝⁿ` into an `n`-manifold that is continuous and injective on an open set restricts
there to an open embedding. -/
theorem isOpenEmbedding_domRestrict_of_injOn (hM : TopManifold.IsTopologicalManifold n M)
    (hU : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U) :
    IsOpenEmbedding (U.domRestrict j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hM.discreteTopology
    exact .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hj)
      (fun a b h => Subtype.ext (hi a.2 b.2 h)) fun _ _ => isOpen_discrete _
  · have : NeZero n := ⟨hn.ne'⟩
    exact Canon.IsTopologicalManifoldWithBoundary.isOpenEmbedding_of_injective hM.toOther
      (U := ⟨U, hU⟩) hj hi

/-- A map of `ℝⁿ` into an `n`-manifold that is continuous and injective on an open set sends it
into the complement of the boundary. -/
theorem disjoint_image_boundary_of_injOn [NeZero n] (hM : TopManifold.IsTopologicalManifold n M)
    (hU : IsOpen U) (hj : ContinuousOn j U) (hi : InjOn j U) :
    Disjoint (j '' U) (TopManifold.boundary n M) := by
  rw [← subset_compl_iff_disjoint_right, hM.compl_boundary_eq_other]
  exact (hM.toOther.isOpen_image hU hj hi).2

end Export
