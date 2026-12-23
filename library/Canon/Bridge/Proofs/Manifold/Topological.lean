import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Closed
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Closed

/-!
# Topological manifolds in the two parts of the library

`TopManifold.IsTopologicalManifold`, `TopManifold.boundary`, `TopManifold.manifoldInterior` and
`TopManifold.IsClosedManifold` compared with `Canon.IsTopologicalManifoldWithBoundary`,
`Canon.manifoldBoundary`, `Canon.manifoldInterior` and `Canon.IsClosedTopologicalManifold`.

## Main results

* `TopManifold.IsTopologicalManifold.toOther`, `TopManifold.IsTopologicalManifold.ofOther`,
  `TopManifold.isClosedManifold_iff_other`: the two notions of a manifold agree in positive
  dimension, those of a closed manifold in every dimension.
* `TopManifold.IsTopologicalManifold.boundary_eq_other`: on a manifold the boundaries agree.
-/

open Set
open scoped Manifold

namespace TopManifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A point without a Euclidean chart is in the other part of the library's boundary, and every boundary point
is of this kind, in any space. -/
theorem boundary_subset_other [NeZero n] : boundary n X ⊆ Canon.manifoldBoundary n X :=
  fun _ hx ⟨e, he⟩ => notMem_boundary_of_mem_source e he hx

section PositiveDimension

variable [NeZero n]

/-- A manifold in the sense of this library is a manifold with boundary in that of the other. -/
theorem IsTopologicalManifold.toOther (h : IsTopologicalManifold n X) :
    Canon.IsTopologicalManifoldWithBoundary n X :=
  ⟨h.t2Space, h.secondCountableTopology, h.exists_halfSpace_chart⟩

/-- A manifold with boundary in the sense of the other part of the library is a manifold in this one. -/
theorem IsTopologicalManifold.ofOther (h : Canon.IsTopologicalManifoldWithBoundary n X) :
    IsTopologicalManifold n X :=
  have := h.t2Space
  have := h.secondCountable
  isTopologicalManifold_of_forall_exists_chart h.exists_chart

/-- On a manifold the two boundaries agree. -/
theorem IsTopologicalManifold.boundary_eq_other (h : IsTopologicalManifold n X) :
    TopManifold.boundary n X = Canon.manifoldBoundary n X := by
  ext x
  exact h.mem_boundary_iff x

/-- On a manifold of the other part of the library the two boundaries agree. -/
theorem boundary_eq_other_of_other (h : Canon.IsTopologicalManifoldWithBoundary n X) :
    boundary n X = Canon.manifoldBoundary n X :=
  (IsTopologicalManifold.ofOther h).boundary_eq_other

/-- On a manifold the complement of the boundary is the other part of the library's interior. -/
theorem IsTopologicalManifold.compl_boundary_eq_other (h : IsTopologicalManifold n X) :
    (TopManifold.boundary n X)ᶜ = Canon.manifoldInterior n X := by
  rw [h.boundary_eq_other, Canon.manifoldBoundary, compl_compl]

/-- On a space charted over the closed half-space the two boundaries agree. -/
theorem boundary_eq_other_of_chartedSpace [ChartedSpace (EuclideanHalfSpace n) X] :
    boundary n X = Canon.manifoldBoundary n X := by
  rw [boundary_eq_modelBoundary, Canon.manifoldBoundary_eq_boundary]

/-- On a space charted over the closed half-space the other part of the library's interior is Mathlib's. -/
theorem other_manifoldInterior_eq_modelInterior [ChartedSpace (EuclideanHalfSpace n) X] :
    Canon.manifoldInterior n X = (𝓡∂ n).interior X := by
  rw [← compl_compl (Canon.manifoldInterior n X), ← Canon.manifoldBoundary,
    Canon.manifoldBoundary_eq_boundary, ModelWithCorners.compl_boundary]

/-- A space charted over the closed half-space has empty boundary in the sense of the other
part of the library exactly when it is boundaryless in Mathlib's sense. -/
theorem other_manifoldBoundary_eq_empty_iff [ChartedSpace (EuclideanHalfSpace n) X] :
    Canon.manifoldBoundary n X = ∅ ↔ BoundarylessManifold (𝓡∂ n) X := by
  rw [Canon.manifoldBoundary_eq_boundary]
  exact ModelWithCorners.Boundaryless.iff_boundary_eq_empty

end PositiveDimension

/-- The two notions of a closed manifold agree, in every dimension. -/
theorem isClosedManifold_iff_other :
    IsClosedManifold n X ↔ Canon.IsClosedTopologicalManifold n X := by
  rw [isClosedManifold_iff_forall_exists_chart]
  exact ⟨fun ⟨h₁, h₂, h₃, h⟩ => ⟨h₁, h₂, h₃, eq_univ_of_forall h⟩,
    fun h => ⟨h.compactSpace, h.t2Space, h.secondCountable,
      eq_univ_iff_forall.1 h.interior_eq_univ⟩⟩

/-- A closed manifold in the sense of this library is one in that of the other. -/
theorem IsClosedManifold.toOther (h : IsClosedManifold n X) :
    Canon.IsClosedTopologicalManifold n X :=
  isClosedManifold_iff_other.1 h

/-- A closed manifold in the sense of the other part of the library is one in that of this library. -/
theorem IsClosedManifold.ofOther (h : Canon.IsClosedTopologicalManifold n X) :
    IsClosedManifold n X :=
  isClosedManifold_iff_other.2 h

/-- A compact manifold with empty boundary is a closed manifold of the other part of the library. -/
theorem IsTopologicalManifold.isClosedTopologicalManifold [NeZero n] [CompactSpace X]
    (h : IsTopologicalManifold n X) (hb : TopManifold.boundary n X = ∅) :
    Canon.IsClosedTopologicalManifold n X :=
  isClosedManifold_iff_other.1
    (isClosedManifold_iff_isTopologicalManifold.2 ⟨h, inferInstance, hb⟩)

end TopManifold
