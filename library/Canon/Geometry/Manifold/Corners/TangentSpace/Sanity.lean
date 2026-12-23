import Canon.Geometry.Manifold.Corners.TangentSpace
import Canon.Geometry.Manifold.Corners.CriticalPoint.Sanity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Tests for the tangent space of a manifold with corners

The tangent space has the dimension of the manifold at every point, the differential of the chart
at a point identifies it with `ℝⁿ`, and at a boundary point it is strictly larger than the cone
of the inward pointing vectors.
-/

namespace CornerTangentSpaceSanity

open Set Manifold
open scoped ContDiff

noncomputable section

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

/-- Value: the tangent space has dimension `n` at every point, boundary points and corners
included. -/
theorem finrank_cornerTangentSpace (p : M) :
    Module.finrank ℝ (CornerTangentSpace n p) = n :=
  finrank_euclideanSpace_fin

/-- The construction of the source: the differential at `p` of the chart at `p` is a linear
isomorphism from `T_p M` onto the tangent space `ℝⁿ` of `ℝⁿ` at the image of `p`. -/
theorem exists_continuousLinearEquiv_mfderiv_chart
    [IsManifold (modelWithCornersEuclideanQuadrant n) 1 M] (p : M) :
    ∃ e : CornerTangentSpace n p ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (e : CornerTangentSpace n p →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
          (extChartAt (modelWithCornersEuclideanQuadrant n) p) p := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := modelWithCornersEuclideanQuadrant n)
    (mem_extChartAt_source (I := modelWithCornersEuclideanQuadrant n) p)
  exact ⟨e, he⟩

/-- Example: at the corner `0` of the quadrant `ℝ²₊` the tangent space is the whole plane; it
holds the vector `(-1, -1)`, which points out of the quadrant. -/
theorem exists_outward_vector_corner :
    ∃ v : CornerTangentSpace 2 (0 : EuclideanQuadrant 2),
      v = (!₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) :=
  ⟨_, rfl⟩

/-- At a boundary point the tangent space is strictly larger than the cone of the inward pointing
vectors: at the end point `0` of the half line `ℝ¹₊` the tangent vector `-e₁` is not inward. -/
theorem exists_not_mem_inwardTangentCone :
    ∃ v : CornerTangentSpace 1 (0 : EuclideanQuadrant 1),
      v ∉ inwardTangentCone (modelWithCornersEuclideanQuadrant 1) (0 : EuclideanQuadrant 1) :=
  ⟨-EuclideanSpace.single 0 1,
    CriticalPointSanity.neg_single_not_mem_inwardTangentCone_quadrant⟩

/-- The inward pointing vectors are tangent vectors, and at the end point of the half line some
tangent vector is inward and some is not, so the cone is neither empty nor everything. -/
theorem inwardTangentCone_ne_univ_and_nonempty :
    inwardTangentCone (modelWithCornersEuclideanQuadrant 1) (0 : EuclideanQuadrant 1) ≠
        (univ : Set (CornerTangentSpace 1 (0 : EuclideanQuadrant 1))) ∧
      (inwardTangentCone (modelWithCornersEuclideanQuadrant 1) (0 : EuclideanQuadrant 1) :
        Set (CornerTangentSpace 1 (0 : EuclideanQuadrant 1))).Nonempty :=
  ⟨fun h => CriticalPointSanity.neg_single_not_mem_inwardTangentCone_quadrant (h ▸ mem_univ _),
    ⟨_, CriticalPointSanity.single_mem_inwardTangentCone_quadrant⟩⟩

end

end CornerTangentSpaceSanity
