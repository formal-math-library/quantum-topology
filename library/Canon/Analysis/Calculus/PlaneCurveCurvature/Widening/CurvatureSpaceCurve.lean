import Canon.Analysis.Calculus.PlaneCurveCurvature
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


noncomputable section

open scoped RealInnerProductSpace

open Module ParametrizedCurve

namespace CurvatureSpaceCurveWidening

def helix (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos s • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    Real.sin s • EuclideanSpace.basisFun (Fin 3) ℝ 1 + s • EuclideanSpace.basisFun (Fin 3) ℝ 2

theorem hasDerivAt_helix (t : ℝ) :
    HasDerivAt helix
      ((-Real.sin t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        Real.cos t • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
          EuclideanSpace.basisFun (Fin 3) ℝ 2) t := by
  have h := (((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 0)).fun_add
    ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 1))).fun_add
    ((hasDerivAt_id' t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 2))
  rw [one_smul] at h
  exact h

theorem deriv_helix_zero :
    deriv helix 0 = EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
      deriv (deriv helix) 0 = -EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  have hd : deriv helix = fun t ↦ (-Real.sin t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      Real.cos t • EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2 :=
    funext fun t ↦ (hasDerivAt_helix t).deriv
  have h2 := ((((Real.hasDerivAt_sin 0).neg).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ 0)).fun_add
    ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 1))).fun_add
    (hasDerivAt_const (0 : ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ 2))
  refine ⟨?_, ?_⟩
  · rw [hd]
    simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add]
  · rw [hd]
    refine h2.deriv.trans ?_
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero, neg_smul, one_smul]

theorem curvature_helix_zero : curvature helix 0 = 1 / 2 := by
  have b := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have n₁ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 1‖ = 1 := b.1 1
  have n₂ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 2‖ = 1 := b.1 2
  have n₀ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 := b.1 0
  have i₁₂ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫ = 0 :=
    b.2 (by decide)
  have i₁₀ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ = 0 :=
    b.2 (by decide)
  have i₂₀ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ = 0 :=
    b.2 (by decide)
  have hv2 :
      ‖EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, n₁, n₂, i₁₂]
    norm_num
  have hv : ‖EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2‖ = √2 := by
    rw [← hv2, Real.sqrt_sq (norm_nonneg _)]
  have hi : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2,
      -EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ = 0 := by
    rw [inner_neg_right, inner_add_left, i₁₀, i₂₀]
    norm_num
  unfold curvature
  rw [deriv_helix_zero.1, deriv_helix_zero.2, hi, norm_neg, n₀, hv]
  have hs : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (√2 : ℝ) ^ 3 = 2 * √2 := by rw [pow_succ, hs]
  have hp : (0 : ℝ) < √2 := by positivity
  rw [hs3, hs]
  field_simp
  norm_num

theorem helix_not_mem_affine_plane :
    ¬ ∃ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 ∧ ∃ c : ℝ, ∀ s : ℝ, ⟪a, helix s⟫ = c := by
  rintro ⟨a, ha, c, h⟩
  have key : ∀ s : ℝ, Real.cos s * a 0 + Real.sin s * a 1 + s * a 2 = c := fun s ↦ by
    have hs := h s
    simp only [helix, inner_add_right, real_inner_smul_right, EuclideanSpace.inner_basisFun_real]
      at hs
    exact hs
  have k0 := key 0
  have kπ := key Real.pi
  have k2π := key (2 * Real.pi)
  have kπ2 := key (Real.pi / 2)
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at k0
  simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, add_zero] at kπ
  simp only [Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero] at k2π
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add] at kπ2
  have h2 : a 2 = 0 := by
    have hm : Real.pi * a 2 = 0 := by linarith
    exact (mul_eq_zero.mp hm).resolve_left Real.pi_ne_zero
  rw [h2, mul_zero, add_zero] at kπ kπ2
  have h0 : a 0 = 0 := by linarith
  have h1 : a 1 = 0 := by linarith
  apply ha
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

theorem finrank_helix_space_ne_two : finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 2 := by
  rw [finrank_euclideanSpace_fin]
  norm_num

def planeCircle (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos s • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    Real.sin s • EuclideanSpace.basisFun (Fin 3) ℝ 1

theorem planeCircle_plane_and_curvature_zero :
    (∀ s : ℝ, ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, planeCircle s⟫ = 0) ∧
      curvature planeCircle 0 = 1 / 1 := by
  have b := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have n₀ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 := b.1 0
  have n₁ : ‖EuclideanSpace.basisFun (Fin 3) ℝ 1‖ = 1 := b.1 1
  have i₁₀ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ = 0 :=
    b.2 (by decide)
  have i₂₀ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 0⟫ = 0 :=
    b.2 (by decide)
  have i₂₁ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 1⟫ = 0 :=
    b.2 (by decide)
  have hd : deriv planeCircle = fun t ↦ (-Real.sin t) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      Real.cos t • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    funext t
    exact (((Real.hasDerivAt_cos t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 0)).fun_add
      ((Real.hasDerivAt_sin t).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 1))).deriv
  have h2 := (((Real.hasDerivAt_sin 0).neg).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ 0)).fun_add
    ((Real.hasDerivAt_cos 0).smul_const (EuclideanSpace.basisFun (Fin 3) ℝ 1))
  have d1 : deriv planeCircle 0 = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [hd]
    simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add]
  have d2 : deriv (deriv planeCircle) 0 = -EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
    rw [hd]
    refine h2.deriv.trans ?_
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, zero_smul, add_zero, neg_smul, one_smul]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simp only [planeCircle, inner_add_right, real_inner_smul_right, i₂₀, i₂₁, mul_zero, add_zero]
  · unfold curvature
    rw [d1, d2, inner_neg_right, i₁₀, norm_neg, n₀, n₁]
    norm_num

end CurvatureSpaceCurveWidening

end
