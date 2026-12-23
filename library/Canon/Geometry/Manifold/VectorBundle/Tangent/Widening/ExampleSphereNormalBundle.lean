import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Sphere

open Bundle Manifold Metric Module
open scoped ContDiff Manifold

namespace TangentNormalExamples

/-- The inclusion of the unit sphere `Sⁿ` into `ℝⁿ⁺¹` is a smooth immersion: it is smooth, and
its differential at every point is injective.
Catalogue: ht-def-immersion. -/
theorem isSmoothImmersion_coe_sphere (n : ℕ) :
    IsSmoothImmersion (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ⟨contMDiff_coe_sphere, injective_mvfderiv_subtypeVal_sphere⟩

/-- The fibre of the normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` at a point `v` is the line `ℝ v` spanned by
`v`: the vectors orthogonal to the tangent space `v^⊥` of the sphere at `v`.
Catalogue: ht-con-normal-bundle. -/
theorem normalSpace_coe_sphere (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v =
      (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1))) :
        Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := range_mvfderiv_subtypeVal (n := n) v
  unfold normalSpace Bundle.orthogonalComplement
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ (v : EuclideanSpace ℝ (Fin (n + 1)))), ← h]
  rfl

/-- Every fibre of the normal bundle of `Sⁿ ⊂ ℝⁿ⁺¹` has rank `1`.
Catalogue: ht-con-normal-bundle. -/
theorem finrank_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    finrank ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v) =
      1 := by
  change finrank ℝ ↥(normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v) = 1
  rw [normalSpace_coe_sphere]
  exact finrank_span_singleton (ne_zero_of_mem_unit_sphere v)

/-- For `Sⁿ ⊂ ℝⁿ⁺¹` the ranks of the tangent space and of the normal fibre at a point add up to
the dimension `n + 1` of the ambient space (`n` tangent and `1` normal), the rank form of
`ι*τ(ℝⁿ⁺¹) ≅ τ(Sⁿ) ⊕ ν`.
Catalogue: ht-con-normal-bundle. -/
theorem finrank_tangent_add_finrank_euclideanNormalBundle_sphere (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    finrank ℝ (TangentSpace (𝓡 n) v) + finrank ℝ (EuclideanNormalBundle (𝓡 n) (n + 1)
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v) =
      n + 1 := by
  rw [finrank_euclideanNormalBundle_sphere]
  change finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = n + 1
  rw [finrank_euclideanSpace_fin]

/-- A point `v` of `Sⁿ` lies in its own normal fibre: the position vector is normal to the
sphere.
Catalogue: ht-con-normal-bundle. -/
theorem coe_mem_normalSpace_sphere (n : ℕ) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (v : EuclideanSpace ℝ (Fin (n + 1))) ∈ normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v := by
  rw [normalSpace_coe_sphere]
  exact Submodule.mem_span_singleton_self _

/-- A nonzero vector orthogonal to a point `v` of `Sⁿ` (a tangent vector of the sphere at `v`)
is not in the normal fibre at `v`.
Catalogue: ht-con-normal-bundle. -/
theorem not_mem_normalSpace_sphere_of_inner_eq_zero (n : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (w : EuclideanSpace ℝ (Fin (n + 1)))
    (hw : w ≠ 0) (hvw : inner ℝ (v : EuclideanSpace ℝ (Fin (n + 1))) w = 0) :
    w ∉ normalSpace (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) v := by
  rw [normalSpace_coe_sphere]
  rintro hmem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hmem
  have hv : inner ℝ (v : EuclideanSpace ℝ (Fin (n + 1))) (v : EuclideanSpace ℝ (Fin (n + 1))) =
      1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v]
    norm_num
  rw [real_inner_smul_right, hv, mul_one] at hvw
  exact hw (by rw [hvw, zero_smul])

/-- The first standard basis vector `e₀ = (1, 0, 0)` of `ℝ³`, a point of the unit sphere `S²`. -/
noncomputable def poleZero : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The second standard basis vector `e₁ = (0, 1, 0)` of `ℝ³`, a point of the unit sphere `S²`. -/
noncomputable def poleOne : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- On `S² ⊂ ℝ³` the normal fibres at `e₀` and at `e₁` are different lines: `e₀` lies in the
fibre at `e₀` and not in the fibre at `e₁`.
Catalogue: ht-con-normal-bundle. -/
theorem normalSpace_poleZero_ne_poleOne :
    normalSpace (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) poleZero ≠
      normalSpace (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) poleOne := by
  intro h
  have h0 := coe_mem_normalSpace_sphere 2 poleZero
  rw [h] at h0
  refine not_mem_normalSpace_sphere_of_inner_eq_zero 2 poleOne _ ?_ ?_ h0
  · simp [poleZero]
  · simp [poleZero, poleOne, EuclideanSpace.inner_single_left]

end TangentNormalExamples
