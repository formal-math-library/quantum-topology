/-
Reflections, half-turns and the antipodal map of the sphere `S²`.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Canon.Lemmas.CGP.PolarLoop

/-!
# Reflections of the sphere in the coordinate planes

The linear isometries of space restrict to smooth diffeomorphisms of the sphere `S²`, which
preserve its orientation when their determinant is positive and reverse it when it is negative.
This file gives the reflections in the three coordinate planes, their products and the
antipodal map, with their determinants and their values at the points `(±1, 0, 0)` and
`(0, 0, ±1)`.

## Main definitions and results

* `CGP.sphereIsometry A`: the restriction of a linear isometry `A` to the sphere, a smooth
  diffeomorphism; `CGP.reverses_sphereIsometry_iff`, `CGP.preserves_sphereIsometry_iff`.
* `CGP.axisReflection i`: the reflection in the plane orthogonal to the `i`-th axis, of
  determinant `-1` (`CGP.det_axisReflection`).
* `CGP.det_axisReflection_trans`: the product of two of them has determinant `1`;
  `CGP.det_neg_euclidean_three`: the antipodal map has determinant `-1`.
-/

open scoped Manifold ContDiff
open BordismB Module

noncomputable section

namespace CGP

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The restriction to the sphere `S²` of a linear isometry of space, as a smooth
diffeomorphism of the sphere. -/
def sphereIsometry (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 where
  toEquiv := Manifold.sphereEquiv A
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv A).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv A.symm).of_le le_top

/-- As a vector of space, the image of a point `x` of the sphere under `sphereIsometry A` is `A x`.
-/
@[simp]
theorem coe_sphereIsometry (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereIsometry A x : EuclideanSpace ℝ (Fin 3)) = A x :=
  rfl

/-- The restriction of a linear isometry to the sphere `S²` reverses the orientation exactly
when its determinant is negative. -/
theorem reverses_sphereIsometry_iff
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (Manifold.sphereOrientation 2).Reverses (Manifold.sphereOrientation 2) (sphereIsometry A) ↔
      LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0 :=
  Manifold.reverses_sphereEquiv_iff 2 A

/-- The restriction of a linear isometry to the sphere `S²` preserves the orientation exactly
when its determinant is positive. -/
theorem preserves_sphereIsometry_iff
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (sphereIsometry A) ↔
      0 < LinearMap.det (A.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  Manifold.preserves_sphereEquiv_iff 2 A

/-- The reflection of space in the plane orthogonal to the `i`-th coordinate axis: it changes
the sign of the `i`-th coordinate. -/
def axisReflection (i : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ (EuclideanSpace.single i (1 : ℝ)))ᗮ.reflection

/-- The vector of space with the single coordinate `c` at the index `i` is `c` times the `i`-th
coordinate vector. -/
theorem single_eq_smul_single_one (i : Fin 3) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin 3)) =
      c • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- The reflection `axisReflection i` takes the vector with the single coordinate `c` at the index
`i` to the one with the coordinate `-c` there. -/
theorem axisReflection_single_self (i : Fin 3) (c : ℝ) :
    axisReflection i (EuclideanSpace.single i c) = EuclideanSpace.single i (-c) := by
  rw [single_eq_smul_single_one i (-c), single_eq_smul_single_one i c, axisReflection, map_smul,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, neg_smul]

/-- The reflection `axisReflection i` fixes the vectors with a single coordinate at an index `j ≠
i`. -/
theorem axisReflection_single_of_ne {i j : Fin 3} (h : j ≠ i) (c : ℝ) :
    axisReflection i (EuclideanSpace.single j c) = EuclideanSpace.single j c := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_single_left, h.symm]

/-- A reflection in a coordinate plane has determinant `-1`. -/
theorem det_axisReflection (i : Fin 3) :
    LinearMap.det ((axisReflection i).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have h := Submodule.det_reflection (ℝ ∙ (EuclideanSpace.single i (1 : ℝ)))ᗮ
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp), pow_one] at h
  exact h

/-- The product of two reflections in coordinate planes, a half-turn or the identity, has
determinant `1`. -/
theorem det_axisReflection_trans (i j : Fin 3) :
    LinearMap.det (((axisReflection i).trans (axisReflection j)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
  have h : (((axisReflection i).trans (axisReflection j)).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ((axisReflection j).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) ∘ₗ
        ((axisReflection i).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := rfl
  rw [h, LinearMap.det_comp, det_axisReflection, det_axisReflection]
  norm_num

/-- The antipodal map of space has determinant `-1`. -/
theorem det_neg_euclidean_three :
    LinearMap.det ((LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
  have h3 : ((LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (-1 : ℝ) • LinearMap.id := by
    ext v
    simp
  rw [h3, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  norm_num

/-! ### Values at the poles -/

/-- The reflection of the sphere in the plane orthogonal to the first axis takes the pole `(-1, 0,
0)` to the pole `(1, 0, 0)`. -/
theorem sphereIsometry_axisReflection_zero_leftPole :
    sphereIsometry (axisReflection 0) leftPole = rightPole :=
  Subtype.ext ((axisReflection_single_self 0 (-1)).trans (by rw [neg_neg]; rfl))

/-- The reflection of the sphere in the plane orthogonal to the first axis takes the pole `(1, 0,
0)` to the pole `(-1, 0, 0)`. -/
theorem sphereIsometry_axisReflection_zero_rightPole :
    sphereIsometry (axisReflection 0) rightPole = leftPole :=
  Subtype.ext (axisReflection_single_self 0 1)

/-- The reflection of the sphere in the plane orthogonal to the first axis fixes the top `(0, 0,
1)`. -/
theorem sphereIsometry_axisReflection_zero_topPole :
    sphereIsometry (axisReflection 0) topPole = topPole :=
  Subtype.ext (axisReflection_single_of_ne (by decide) 1)

/-- The reflection of the sphere in the plane orthogonal to the second axis fixes the pole `(-1, 0,
0)`. -/
theorem sphereIsometry_axisReflection_one_leftPole :
    sphereIsometry (axisReflection 1) leftPole = leftPole :=
  Subtype.ext (axisReflection_single_of_ne (by decide) (-1))

/-- The reflection of the sphere in the plane orthogonal to the second axis fixes the pole `(1, 0,
0)`. -/
theorem sphereIsometry_axisReflection_one_rightPole :
    sphereIsometry (axisReflection 1) rightPole = rightPole :=
  Subtype.ext (axisReflection_single_of_ne (by decide) 1)

/-- The reflection of the sphere in the plane orthogonal to the second axis fixes the top `(0, 0,
1)`. -/
theorem sphereIsometry_axisReflection_one_topPole :
    sphereIsometry (axisReflection 1) topPole = topPole :=
  Subtype.ext (axisReflection_single_of_ne (by decide) 1)

/-- The negative of the vector of space with the single coordinate `c` at the index `i` is the
vector with the single coordinate `-c` there. -/
theorem neg_single (i : Fin 3) (c : ℝ) :
    -(EuclideanSpace.single i c : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single i (-c) := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- The antipodal map of the sphere takes the pole `(-1, 0, 0)` to the pole `(1, 0, 0)`. -/
theorem sphereIsometry_neg_leftPole :
    sphereIsometry (LinearIsometryEquiv.neg ℝ) leftPole = rightPole :=
  Subtype.ext ((neg_single 0 (-1)).trans (by rw [neg_neg]; rfl))

/-- The antipodal map of the sphere takes the pole `(1, 0, 0)` to the pole `(-1, 0, 0)`. -/
theorem sphereIsometry_neg_rightPole :
    sphereIsometry (LinearIsometryEquiv.neg ℝ) rightPole = leftPole :=
  Subtype.ext (neg_single 0 1)

/-- The antipodal map of the sphere takes the top `(0, 0, 1)` to the bottom `(0, 0, -1)`. -/
theorem sphereIsometry_neg_topPole :
    sphereIsometry (LinearIsometryEquiv.neg ℝ) topPole = bottomPole :=
  Subtype.ext (neg_single 2 1)

end CGP
