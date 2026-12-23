/-
A single truncated tetrahedron as a space.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.ConvexBody
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EuclideanPieces

/-!
# A truncated tetrahedron as a manifold

The truncated tetrahedron `standardPiece b`, cut where a barycentric coordinate is `2 / 3`, is a
compact convex set with interior points, so it is a 3-manifold with boundary.
-/

open Set

namespace ComparisonTheorems.IdealTriangulation

variable (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The truncated tetrahedron is the tetrahedron cut down by four half-spaces. -/
theorem standardPiece_eq_inter :
    standardPiece b = convexHull ℝ (range b) ∩ ⋂ a, {x | b.coord a x ≤ 2 / 3} := by
  ext
  simp [standardPiece]

/-- The truncated tetrahedron is convex. -/
theorem convex_standardPiece : Convex ℝ (standardPiece b) := by
  rw [standardPiece_eq_inter]
  exact (convex_convexHull ℝ _).inter <| convex_iInter fun a =>
    (convex_Iic (2 / 3 : ℝ)).affine_preimage (b.coord a)

/-- The truncated tetrahedron is compact. -/
theorem isCompact_standardPiece : IsCompact (standardPiece b) := by
  rw [standardPiece_eq_inter]
  exact ((finite_range b).isCompact_convexHull ℝ).inter_right <| isClosed_iInter fun a =>
    isClosed_le (b.coord a).continuous_of_finiteDimensional continuous_const

/-- The truncated tetrahedron has interior points, among them the centre of the tetrahedron. -/
theorem nonempty_interior_standardPiece : (interior (standardPiece b)).Nonempty := by
  refine ⟨baryPoint b fun _ => 1 / 4, interior_maximal (s := standardPiece b)
    (t := ⋂ a, {x | 0 < b.coord a x ∧ b.coord a x < 2 / 3}) (fun x hx => ?_) ?_ ?_⟩
  · rw [mem_iInter] at hx
    exact ⟨mem_convexHull_iff.2 fun a => (hx a).1.le, fun a => (hx a).2.le⟩
  · exact isOpen_iInter_of_finite fun a =>
      (isOpen_lt continuous_const (b.coord a).continuous_of_finiteDimensional).inter
        (isOpen_lt (b.coord a).continuous_of_finiteDimensional continuous_const)
  · refine mem_iInter.2 fun a => ?_
    rw [mem_ofPred_eq, coord_baryPoint (by norm_num)]
    norm_num

/-- A truncated tetrahedron is a 3-manifold. -/
theorem isTopologicalManifold_standardPiece :
    TopManifold.IsTopologicalManifold 3 (standardPiece b) :=
  isTopologicalManifold_of_convex (convex_standardPiece b) (isCompact_standardPiece b)
    (nonempty_interior_standardPiece b)

/-- A truncated tetrahedron has boundary points. -/
theorem nonempty_boundary_standardPiece : (TopManifold.boundary 3 (standardPiece b)).Nonempty :=
  nonempty_boundary_of_convex (convex_standardPiece b) (isCompact_standardPiece b)
    (nonempty_interior_standardPiece b)

end ComparisonTheorems.IdealTriangulation
