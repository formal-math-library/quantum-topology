/-
Complex structures of the plane and their Beltrami coefficients.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Beltrami coefficients of complex structures

A complex structure of the plane that gives the usual orientation has a Beltrami coefficient `μ`:
the map that sends `v` to `v + μ * conj v` carries it to the standard one.

## Main definitions

* `EmbeddedContact.beltramiMap`: the multiples of this map.
* `EmbeddedContact.beltramiInverse`: their inverses.

## Main results

* `EmbeddedContact.exists_beltramiCoefficient`: measurable families of complex structures.
-/

open Complex
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {K : ℝ}

private theorem beltramiCoefficient {A : ℂ →L[ℝ] ℂ} (h1 : ∀ v, A (A v) = -v)
    (h2 : ∀ v, v ≠ 0 → 0 < (conj v * A v).im) (hK : ‖A‖ ≤ K) {μ : ℂ}
    (hμ : μ = (A I - I * A 1) / (2 - A I - I * A 1)) :
    ‖μ‖ ≤ K / (K + 1) ∧ ∀ v, A v + μ * conj (A v) = I * (v + μ * conj v) := by
  have e1 := h1 1
  rw [apply_eq_re_im A (A 1)] at e1
  have hy : 0 < (A 1).im := by simpa using h2 1 one_ne_zero
  have n1 := A.le_opNorm 1
  have n2 := A.le_opNorm I
  rw [norm_one, mul_one] at n1
  rw [norm_I, mul_one] at n2
  have hy1 := (abs_im_le_norm (A 1)).trans (n1.trans hK)
  have hu1 := (abs_re_le_norm (A I)).trans (n2.trans hK)
  set x := (A 1).re
  set y := (A 1).im
  set u := (A I).re
  have f1 : x ^ 2 + y * u = -1 := by
    have := congrArg re e1
    simpa [x, y, u, sq] using this
  have f2 : (A I).im = -x := by
    have h := congrArg im e1
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, neg_im, one_im,
      neg_zero] at h
    have : y * ((A I).im + x) = 0 := by linear_combination h
    linarith [(mul_eq_zero.1 this).resolve_left hy.ne']
  have hD : 0 < 2 + y - u := by nlinarith
  have hn : A I - I * A 1 = ⟨u + y, -(2 * x)⟩ := by
    apply Complex.ext <;> simp [f2, x, y, u]
    ring
  have hd : 2 - A I - I * A 1 = (2 + y - u : ℝ) := by
    apply Complex.ext <;> simp [f2, x, y, u]
    exact sub_add_eq_add_sub _ _ _
  replace hμ : μ * (2 + y - u : ℝ) = ⟨u + y, -(2 * x)⟩ := by
    rw [hμ, hn, hd, div_mul_cancel₀ _ (ofReal_ne_zero.2 hD.ne')]
  refine ⟨?_, fun v => mul_right_cancel₀ (ofReal_ne_zero.2 hD.ne') ?_⟩
  · have h3 : ‖μ‖ * (2 + y - u) ≤ y - u := by
      rw [← Real.norm_of_nonneg hD.le, ← norm_real, ← norm_mul, hμ]
      refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
      rw [← normSq_eq_norm_sq, normSq_mk]
      nlinarith
    have h4 : ‖μ‖ ≤ 1 := by
      by_contra! h
      nlinarith
    rw [le_div_iff₀ (add_pos_of_nonneg_of_pos ((norm_nonneg A).trans hK) zero_lt_one)]
    nlinarith [le_abs_self y, neg_abs_le u]
  · have e2 : A 1 = ⟨x, y⟩ := rfl
    have e3 : A I = ⟨u, -x⟩ := Complex.ext rfl f2
    rw [add_mul, mul_assoc I, add_mul, mul_right_comm, mul_right_comm _ (conj v), hμ,
      apply_eq_re_im A v, e2, e3]
    apply Complex.ext
    · simp
      linear_combination (2 * v.im) * f1
    · simp
      linear_combination (-2 * v.re) * f1

/-- **Beltrami coefficients** of a measurable family of complex structures. -/
theorem exists_beltramiCoefficient {A : ℂ → ℂ →L[ℝ] ℂ} (hA : ∀ v, Measurable fun w => A w v)
    (h1 : ∀ w v, A w (A w v) = -v) (h2 : ∀ w v, v ≠ 0 → 0 < (conj v * A w v).im)
    (hK : ∀ w, ‖A w‖ ≤ K) : ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ w, ‖μ w‖ ≤ K / (K + 1)) ∧
      ∀ w v, A w v + μ w * conj (A w v) = I * (v + μ w * conj v) := by
  have hm : Measurable fun w => (A w I - I * A w 1) / (2 - A w I - I * A w 1) :=
    ((hA I).sub ((hA 1).const_mul I)).div (((hA I).const_sub 2).sub ((hA 1).const_mul I))
  exact ⟨_, hm, fun w => (beltramiCoefficient (h1 w) (h2 w) (hK w) rfl).1,
    fun w => (beltramiCoefficient (h1 w) (h2 w) (hK w) rfl).2⟩

variable {k : ℝ} {μ p : ℂ}

/-- The linear map that sends `v` to `p * (v + μ * conj v)`. -/
def beltramiMap (μ p : ℂ) : ℂ →L[ℝ] ℂ :=
  p • .id ℝ ℂ + (μ * p) • (conjCLE : ℂ →L[ℝ] ℂ)

/-- The inverse of `beltramiMap`. -/
def beltramiInverse (μ p : ℂ) : ℂ →L[ℝ] ℂ :=
  (1 - μ * conj μ)⁻¹ • (p⁻¹ • .id ℝ ℂ - (μ * conj p⁻¹) • (conjCLE : ℂ →L[ℝ] ℂ))

/-- The values of the linear map. -/
theorem beltramiMap_apply (v : ℂ) : beltramiMap μ p v = p * v + μ * p * conj v := by
  simp [beltramiMap]

/-- The values of the inverse. -/
theorem beltramiInverse_apply (v : ℂ) : beltramiInverse μ p v =
    (1 - μ * conj μ)⁻¹ * (p⁻¹ * v - μ * conj p⁻¹ * conj v) := by
  simp [beltramiInverse]

private theorem one_sub_ne_zero (hk : ‖μ‖ ≤ k) (hk1 : k < 1) : 1 - μ * conj μ ≠ 0 := by
  rw [mul_conj, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero, normSq_eq_norm_sq]
  nlinarith [norm_nonneg μ]

/-- The linear map after the inverse. -/
theorem beltramiMap_beltramiInverse (hk : ‖μ‖ ≤ k) (hk1 : k < 1) (hp : p ≠ 0) (v : ℂ) :
    beltramiMap μ p (beltramiInverse μ p v) = v := by
  have h1 := one_sub_ne_zero hk hk1
  have h2 : conj p ≠ 0 := (map_ne_zero _).2 hp
  simp only [beltramiMap_apply, beltramiInverse_apply, map_sub, map_mul, map_inv₀, conj_conj,
    map_one, mul_comm (conj μ) μ]
  field_simp
  ring

/-- The inverse after the linear map. -/
theorem beltramiInverse_beltramiMap (hk : ‖μ‖ ≤ k) (hk1 : k < 1) (hp : p ≠ 0) (v : ℂ) :
    beltramiInverse μ p (beltramiMap μ p v) = v := by
  have h1 := one_sub_ne_zero hk hk1
  have h2 : conj p ≠ 0 := (map_ne_zero _).2 hp
  rw [beltramiMap_apply, beltramiInverse_apply, map_add, map_mul, map_mul, map_mul, conj_conj,
    map_inv₀]
  field_simp
  ring

/-- The norm of the linear map. -/
theorem norm_beltramiMap_le (hk : ‖μ‖ ≤ k) : ‖beltramiMap μ p‖ ≤ (1 + k) * ‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (add_nonneg zero_le_one ((norm_nonneg μ).trans hk))
    (norm_nonneg p)) fun v => ?_
  rw [beltramiMap_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_conj]
  nlinarith [mul_nonneg (norm_nonneg p) (norm_nonneg v)]

/-- The norm of the inverse. -/
theorem norm_beltramiInverse_le (hk : ‖μ‖ ≤ k) (hk1 : k < 1) (hp : p ≠ 0) :
    ‖beltramiInverse μ p‖ ≤ ((1 - k) * ‖p‖)⁻¹ := by
  have hp' := norm_pos_iff.2 hp
  have h0 : 0 < (1 - k) * ‖p‖ := mul_pos (sub_pos.2 hk1) hp'
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 h0.le) fun v => ?_
  set u := beltramiInverse μ p v
  have h1 : beltramiMap μ p u = v := beltramiMap_beltramiInverse hk hk1 hp v
  rw [inv_mul_eq_div, le_div_iff₀ h0, ← h1, beltramiMap_apply]
  have h2 := norm_sub_le_norm_add (p * u) (μ * p * conj u)
  rw [norm_mul, norm_mul, norm_mul, norm_conj] at h2
  nlinarith [mul_nonneg hp'.le (norm_nonneg u)]

/-- The linear map multiplies areas by its determinant. -/
theorem im_beltramiMap (u t : ℂ) : (conj (beltramiMap μ p u) * beltramiMap μ p t).im =
    (1 - ‖μ‖ ^ 2) * ‖p‖ ^ 2 * (conj u * t).im := by
  rw [beltramiMap_apply, beltramiMap_apply, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp [normSq_apply]
  ring

/-- The adjugate of the linear map. -/
theorem adjugate_beltramiMap (hk : ‖μ‖ ≤ k) (hk1 : k < 1) (hp : p ≠ 0) (v : ℂ) :
    adjugate (beltramiMap μ p) v =
      ((1 - ‖μ‖ ^ 2) * ‖p‖ ^ 2 : ℝ) * beltramiInverse μ p v := by
  have h1 : (beltramiMap μ p).det = (1 - ‖μ‖ ^ 2) * ‖p‖ ^ 2 := by
    have h := im_beltramiMap (μ := μ) (p := p) 1 I
    rw [det_eq_re_im]
    simp at h
    linarith
  rw [← beltramiInverse_beltramiMap hk hk1 hp (adjugate (beltramiMap μ p) v), apply_adjugate, h1,
    ← real_smul, map_smul, real_smul]

end EmbeddedContact
