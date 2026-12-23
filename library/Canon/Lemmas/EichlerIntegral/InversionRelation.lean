import Canon.Lemmas.EichlerIntegral.GaussianIdentity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Real.Sign

/-!
# Behaviour of the series under `τ ↦ -1/τ`

For parity `(-1) ^ j` the series transforms as a theta series. For the opposite parity the defect
of the transformation continues holomorphically across each half of the real axis, which is the
source of quantum modularity.

## Main results

* `EichlerIntegral.series_eq_weight_mul`
* `EichlerIntegral.exists_analyticAt_inversion`
-/

noncomputable section

open Complex Filter Topology Set

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} (ψ : ZMod M → ℂ)

/-- The factor `(-iτ) ^ (-1/2) / τ ^ j`. -/
def weight (j : ℕ) (τ : ℂ) : ℂ := (-I * τ) ^ (-(1 / 2 : ℂ)) / τ ^ j

/-- The Gaussian parameter `M i / (4 π τ)`. -/
def gaussParam (M : ℕ) (τ : ℂ) : ℂ := (M : ℂ) * I / (4 * Real.pi * τ)

/-- The factor in front of the ray integrals. -/
def amplitude (M j : ℕ) (τ : ℂ) : ℂ :=
  (Real.sqrt M : ℂ) / (2 * Real.pi) * (-I * τ) ^ (-(1 / 2 : ℂ)) *
    ((M : ℂ) / (2 * Real.pi * τ)) ^ j

/-- The branch of the inverse square root on the imaginary axis is real. -/
theorem sqrt_branch_imag_axis {t : ℝ} (ht : 0 < t) :
    (-I * ((t : ℂ) * I)) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt t)⁻¹ : ℝ) := by
  rw [show -I * ((t : ℂ) * I) = (t : ℂ) by linear_combination (-(t : ℂ)) * I_sq,
    Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ofReal_cpow ht.le]
  push_cast
  rfl

omit [NeZero M] in
/-- The Gaussian parameter on the imaginary axis. -/
theorem gaussParam_imag_axis {t : ℝ} (ht : 0 < t) :
    gaussParam M ((t : ℂ) * I) = ((M / (4 * Real.pi * t) : ℝ) : ℂ) := by
  have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [gaussParam]
  push_cast
  field_simp

omit [NeZero M] in
/-- The amplitude on the imaginary axis. -/
theorem amplitude_imag_axis {t : ℝ} (ht : 0 < t) :
    amplitude M j ((t : ℂ) * I) = (Real.sqrt (M / (4 * Real.pi * t) / Real.pi) : ℂ) *
      (-2 * I * (M / (4 * Real.pi * t) : ℝ)) ^ j := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [amplitude, sqrt_branch_imag_axis ht,
    show (M : ℝ) / (4 * Real.pi * t) / Real.pi = M / ((2 * Real.pi) ^ 2 * t) by
      field_simp
      norm_num,
    Real.sqrt_div (Nat.cast_nonneg M), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  have hst : (Real.sqrt t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  congr 1
  · push_cast
    field_simp
  · congr 1
    push_cast
    field_simp
    linear_combination 4 * (M : ℂ) * I_sq

/-- The amplitude times a normalisation is the weight. -/
theorem amplitude_mul_eq_weight (τ : ℂ) :
    amplitude M j τ * (2 * Real.pi / Real.sqrt M * (2 * Real.pi / M) ^ j) = weight j τ := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hS : (Real.sqrt M : ℂ) ≠ 0 := by simp [NeZero.ne M]
  rw [amplitude, weight, div_pow, div_pow, mul_pow]
  field_simp

/-- The inversion keeps the upper half plane. -/
theorem im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg]
  exact div_pos hτ (normSq_pos.2 fun h => by simp [h] at hτ)

/-- The branch of the inverse square root is holomorphic off the closed negative imaginary axis. -/
theorem differentiableOn_sqrt_branch :
    DifferentiableOn ℂ (fun τ : ℂ => (-I * τ) ^ (-(1 / 2 : ℂ))) {τ | τ.re ≠ 0 ∨ 0 < τ.im} := by
  intro τ hτ
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.cpow_const (by fun_prop) ?_)
  rw [mem_slitPlane_iff]
  rcases hτ with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

/-- The transformed series is holomorphic on the upper half plane. -/
theorem differentiableOn_weight_series (φ : ZMod M → ℂ) :
    DifferentiableOn ℂ (fun τ => weight j τ * series j φ (-1 / τ)) {τ | 0 < τ.im} := by
  intro τ hτ
  have h0 : τ ≠ 0 := fun h => by simp [h] at hτ
  refine DifferentiableWithinAt.mul (DifferentiableWithinAt.fun_mul
    ((differentiableOn_sqrt_branch τ (Or.inr hτ)).mono fun z hz => Or.inr hz)
    ((differentiableWithinAt_id.pow j).fun_inv (pow_ne_zero j h0))) ?_
  exact ((differentiableOn_series j φ _ (im_neg_one_div_pos hτ)).comp τ
    (((differentiableAt_const _).div differentiableAt_id h0).differentiableWithinAt)
      fun z hz => im_neg_one_div_pos hz)

/-- A property on the imaginary axis holds frequently near `i`. -/
theorem frequently_imag_axis (P : ℂ → Prop) (h : ∀ t : ℝ, 0 < t → P ((t : ℂ) * I)) :
    ∃ᶠ z in 𝓝[≠] I, P z := by
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 1) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : (1 : ℝ) < t) he => ?_⟩
    have := congr_arg Complex.im (show (t : ℂ) * I = I from he)
    simp at this
    linarith
  exact hlim.frequently (Eventually.frequently
    (eventually_nhdsWithin_of_forall fun t (ht : (1 : ℝ) < t) => h t (one_pos.trans ht)))

/-- **Transformation of a theta series.** -/
theorem series_eq_weight_mul (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) (h0 : ψ 0 = 0)
    (hp : ∀ r, ψ (-r) = (-1) ^ j * ψ r) {τ : ℂ} (hτ : 0 < τ.im) :
    series j ψ τ = weight j τ * series j (finFourier ψ) (-1 / τ) := by
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  refine ((differentiableOn_series j ψ).analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_weight_series _).analyticOnNhd hUo)
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp) ?_ hτ
  refine frequently_imag_axis _ fun t ht => ?_
  have hπ := Real.pi_pos
  have h1 := series_ofReal_mul_I ψ hj hm hp h0 (β := Real.pi / 8) (by positivity) (by linarith) ht
  have h2 := rayIntegral_sub_eq_series ψ hj hm hp h0 (β := Real.pi / 8) (by positivity)
    (by linarith) ht
  rw [← amplitude_imag_axis ht] at h1
  rw [show -1 / ((t : ℂ) * I) = I / t by
    rw [div_mul_eq_div_div, div_I]
    ring, ← amplitude_mul_eq_weight (M := M), h1]
  have hsq : ((-1 : ℂ) ^ (j + 1)) * (-1) ^ j = -1 := by
    rw [← pow_add, show j + 1 + j = 2 * j + 1 by ring, pow_succ, pow_mul]
    norm_num
  rw [hsq]
  linear_combination (-amplitude M j ((t : ℂ) * I)) * h2

/-- The half plane on the side of sign `s`. -/
def sidePlane (s : ℝ) : Set ℂ := {τ | 0 < s * τ.re + τ.im}

/-- On a side plane the rotated Gaussian parameter has positive real part. -/
theorem re_gaussParam_mul_pos {s : ℝ} (hs : s = 1 ∨ s = -1) {τ : ℂ} (hτ : τ ∈ sidePlane s) :
    0 < (gaussParam M τ * cexp (2 * ((-s * (Real.pi / 8) : ℝ) : ℂ) * I)).re := by
  have h0 : τ ≠ 0 := fun h => by simp [sidePlane, h] at hτ
  have hτ' : 0 < s * τ.re + τ.im := hτ
  have hθ : 2 * ((-s * (Real.pi / 8) : ℝ) : ℂ) * I = ((-s * (Real.pi / 4) : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hg : gaussParam M τ = ((M / (4 * Real.pi * normSq τ) : ℝ) : ℂ) *
      (I * (starRingEnd ℂ) τ) := by
    rw [gaussParam, ← div_div, div_eq_mul_inv _ τ, inv_def]
    push_cast
    ring
  rw [hθ, hg, mul_assoc, re_ofReal_mul]
  refine mul_pos (div_pos natCast_pos' (mul_pos (by positivity) (normSq_pos.2 h0))) ?_
  simp only [mul_re, mul_im, I_re, I_im, conj_re, conj_im, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  rcases hs with rfl | rfl
  · simp only [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  · simp only [neg_neg, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four]
    nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]

/-- The holomorphic continuation of the defect on the side of sign `s`. -/
def defect (ψ : ZMod M → ℂ) (j : ℕ) (s : ℝ) (τ : ℂ) : ℂ :=
  2 * amplitude M j τ * rayIntegral ψ j (-s * (Real.pi / 8)) (gaussParam M τ)

/-- The defect is holomorphic on each side plane. -/
theorem differentiableOn_defect (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) (h0 : ψ 0 = 0) {p : ℂ}
    (hp : ∀ r, ψ (-r) = p * ψ r) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    DifferentiableOn ℂ (defect ψ j s) (sidePlane s) := by
  intro τ hτ
  have hne : τ ≠ 0 := fun h => by simp [sidePlane, h] at hτ
  have hre : τ.re ≠ 0 ∨ 0 < τ.im := by
    by_cases h : τ.re = 0
    · exact Or.inr (by simpa [sidePlane, h] using hτ)
    · exact Or.inl h
  have hπ := Real.pi_pos
  have hsin : Real.sin (-s * (Real.pi / 8)) ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 8) (by positivity) (by linarith)
    rcases hs with rfl | rfl
    · rw [neg_mul, one_mul, Real.sin_neg, neg_ne_zero]
      exact this.ne'
    · rw [neg_neg, one_mul]
      exact this.ne'
  have hA : DifferentiableAt ℂ (amplitude M j) τ :=
    (((differentiableOn_sqrt_branch τ hre).differentiableAt
      (((isOpen_ne_fun continuous_re continuous_const).union
        (isOpen_lt continuous_const continuous_im)).mem_nhds hre)).const_mul _).mul
      (((differentiableAt_const _).div (differentiableAt_id.const_mul _)
        (by simp [hne, Real.pi_ne_zero])).pow j)
  have hG : DifferentiableAt ℂ (gaussParam M) τ :=
    (differentiableAt_const _).div (differentiableAt_id.const_mul _)
      (by simp [hne, Real.pi_ne_zero])
  have hJ := (differentiableOn_rayIntegral ψ hj hm hp h0 hsin).differentiableAt
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (re_gaussParam_mul_pos (M := M) hs hτ))
  exact ((hA.const_mul 2).mul (hJ.comp τ hG)).differentiableWithinAt

/-- The series minus its transform is the defect on the upper part of a side plane. -/
theorem series_sub_eq_defect (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) (h0 : ψ 0 = 0)
    (hp : ∀ r, ψ (-r) = (-1) ^ (j + 1) * ψ r) {s : ℝ} (hs : s = 1 ∨ s = -1) {τ : ℂ}
    (hτ : 0 < τ.im) (hτs : τ ∈ sidePlane s) :
    series j ψ τ - s * (weight j τ * series j (finFourier ψ) (-1 / τ)) = defect ψ j s τ := by
  have hUo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hSo : IsOpen (sidePlane s) :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_re).add continuous_im)
  have hSc : Convex ℝ (sidePlane s) := convex_halfSpace_gt
    ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ 0
  refine ((((differentiableOn_series j ψ).sub
      ((differentiableOn_weight_series _).const_mul (s : ℂ))).mono inter_subset_left).analyticOnNhd
      (hUo.inter hSo)).eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_defect ψ hj hm h0 hp hs).mono inter_subset_right).analyticOnNhd
      (hUo.inter hSo)) ((convex_halfSpace_im_gt 0).inter hSc).isPreconnected (z₀ := I)
    ⟨by simp, by simp [sidePlane]⟩ ?_ ⟨hτ, hτs⟩
  refine frequently_imag_axis _ fun t ht => ?_
  have hπ := Real.pi_pos
  have h1 := series_ofReal_mul_I ψ hj hm hp h0 (β := Real.pi / 8) (by positivity) (by linarith) ht
  have h2 := rayIntegral_sub_eq_series ψ hj hm hp h0 (β := Real.pi / 8) (by positivity)
    (by linarith) ht
  rw [← amplitude_imag_axis ht] at h1
  simp only [Pi.sub_apply]
  rw [show -1 / ((t : ℂ) * I) = I / t by
    rw [div_mul_eq_div_div, div_I]
    ring, ← amplitude_mul_eq_weight (M := M), h1, defect, gaussParam_imag_axis ht]
  have hsq : ((-1 : ℂ) ^ (j + 1)) * (-1) ^ (j + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsq]
  rcases hs with rfl | rfl <;> simp only [neg_neg, one_mul, neg_one_mul, ofReal_one, ofReal_neg]
  · linear_combination (-amplitude M j ((t : ℂ) * I)) * h2
  · linear_combination amplitude M j ((t : ℂ) * I) * h2

/-- **Regularity of the defect.** Near a nonzero real point the defect of the transformation is
the restriction of a function analytic at that point. -/
theorem exists_analyticAt_inversion (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) (h0 : ψ 0 = 0)
    (hp : ∀ r, ψ (-r) = (-1) ^ (j + 1) * ψ r) {x : ℝ} (hx : x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ τ in 𝓝 (x : ℂ), 0 < τ.im →
      series j ψ τ - (Real.sign x : ℂ) * (weight j τ * series j (finFourier ψ) (-1 / τ)) =
        g τ := by
  have hs : Real.sign x = 1 ∨ Real.sign x = -1 := (Real.sign_apply_eq_of_ne_zero x hx).symm
  have hmem : (x : ℂ) ∈ sidePlane (Real.sign x) := by
    simpa [sidePlane] using Real.sign_mul_pos_of_ne_zero x hx
  have hSo : IsOpen (sidePlane (Real.sign x)) :=
    isOpen_lt continuous_const ((continuous_const.mul continuous_re).add continuous_im)
  refine ⟨_, (differentiableOn_defect ψ hj hm h0 hp hs).analyticAt (hSo.mem_nhds hmem), ?_⟩
  filter_upwards [hSo.mem_nhds hmem] with τ hτ him
  exact series_sub_eq_defect ψ hj hm h0 hp hs him hτ

end EichlerIntegral
