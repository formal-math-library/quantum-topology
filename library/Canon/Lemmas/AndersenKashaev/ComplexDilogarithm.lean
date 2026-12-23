import Canon.StateIntegral.ComplexDilogarithm
import Canon.Lemmas.AndersenKashaev.Weight
import Canon.Lemmas.StateIntegral.PhiMeromorphic

/-!
# The quantum dilogarithm for real `ℏ` as the exponential of a line integral

For a parameter `b` with `b + b⁻¹` real and positive, so `b > 0` or `|b| = 1`, the quantum
dilogarithm is the exponential of the line integral of the kernel on the whole strip
`|Im z| < Re (b + b⁻¹) / 2`, at every admissible positive height.
-/

open MeasureTheory
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- If `b + b⁻¹` is real and positive, then `b` has positive real part and is real or of modulus
`1`, and the width of the strip is `b + b⁻¹`. -/
theorem parameter_cases {b : ℂ} {Q : ℝ} (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) :
    0 < b.re ∧ width b = Q ∧ (b.im = 0 ∨ Complex.normSq b = 1) := by
  have h0 : b ≠ 0 := fun h => by simp [h, eq_comm, hQ.ne'] at hb
  have hn : 0 < Complex.normSq b := Complex.normSq_pos.2 h0
  have hre : b.re + b.re / Complex.normSq b = Q := by simpa using congrArg Complex.re hb
  have him : b.im + -b.im / Complex.normSq b = 0 := by simpa using congrArg Complex.im hb
  refine ⟨?_, by rw [width, Complex.inv_re, hre], ?_⟩
  · have h : b.re * (1 + (Complex.normSq b)⁻¹) = Q := by rw [← hre]; ring
    exact pos_of_mul_pos_left (h.symm ▸ hQ) (by positivity)
  · have h : b.im * (Complex.normSq b - 1) = 0 := by
      field_simp at him
      linarith
    exact (mul_eq_zero.1 h).imp id sub_eq_zero.1

/-- The default height is admissible. -/
theorem isHeight_default {b : ℂ} (hb : 0 < b.re) :
    0 < (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ ∧ IsHeight b (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ := by
  have hb' := inv_re_pos hb
  have h0 : 0 < (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ := by positivity
  have h1 : (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ ≤ b.re :=
    inv_le_of_inv_le₀ hb (le_add_of_nonneg_right (by positivity))
  have h2 : (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹ ≤ b⁻¹.re :=
    inv_le_of_inv_le₀ hb' (le_add_of_nonneg_left (by positivity))
  refine ⟨h0, h0.ne', ?_, ?_⟩ <;> rw [abs_of_pos h0]
  · nlinarith [Real.two_le_pi]
  · nlinarith [Real.two_le_pi]

/-- For `b > 0` the quantum dilogarithm of a complex parameter is that of a real parameter. -/
theorem faddeevPhiC_ofReal {b : ℝ} (hb : 0 < b) (z : ℂ) :
    Complex.faddeevPhiC b z = Complex.faddeevPhi b z := by
  have hp : Complex.faddeevPeriod (b : ℂ) = ((StateIntegral.phiStep b : ℝ) : ℂ) := by
    simp only [Complex.faddeevPeriod, ← Complex.ofReal_inv, Complex.ofReal_re,
      StateIntegral.phiStep]
    split_ifs with h
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
  obtain ⟨c0, hc⟩ := isHeight_default (b := (b : ℂ)) (by simpa using hb)
  have hl : ∀ u : ℂ, |u.im| < (b + b⁻¹) / 2 →
      Complex.exp (Complex.faddeevPhiLog b u) = Complex.exp (StateIntegral.phiLog b u) :=
    fun u hu => by
      have h : StateIntegral.IsPhiHeight b ((b : ℂ).re⁻¹ + (b : ℂ)⁻¹.re⁻¹)⁻¹ := by
        obtain ⟨h0, h1, h2⟩ := hc
        simp only [← Complex.ofReal_inv, Complex.ofReal_re] at h0 h1 h2 ⊢
        exact ⟨h0, by rwa [← lt_div_iff₀ hb, div_eq_mul_inv], by rwa [div_lt_iff₀ hb]⟩
      exact (StateIntegral.faddeevPhi_eq_of_height hb h c0 hu).symm.trans
        (StateIntegral.faddeevPhi_eq hb hu)
  have hk := StateIntegral.abs_sub_floor_mul_lt hb z.im
  set n : ℕ := ⌊|z.im| / StateIntegral.phiStep b⌋₊ with hn
  rw [Complex.faddeevPhiC]
  simp only [Complex.ofReal_re, if_neg hb.le.not_gt, hp, ← hn, if_neg hb.not_ge]
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h] at hk
    rw [if_pos h, StateIntegral.faddeevPhi_eq_phiUpper hb hk, StateIntegral.phiUpper,
      hl _ (by simpa using hk)]
  · rw [abs_of_neg h, ← abs_neg, neg_sub, sub_neg_eq_add, add_comm] at hk
    rw [if_neg h.not_ge, StateIntegral.faddeevPhi_eq_phiLower hb hk, StateIntegral.phiLower,
      hl _ (by simpa using hk)]

/-- On the strip the quantum dilogarithm is the exponential of the line integral. -/
theorem faddeevPhiC_eq_exp_logPhi {b : ℂ} (hb : 0 < b.re)
    (hr : b.im = 0 ∨ Complex.normSq b = 1) {c : ℝ} (hc : IsHeight b c) (h0 : 0 < c) {z : ℂ}
    (hz : |z.im| < width b / 2) : Complex.faddeevPhiC b z = Complex.exp (logPhi b c z) := by
  obtain ⟨c0, hc'⟩ := isHeight_default hb
  have hlog : Complex.faddeevPhiLog b z = logPhi b c z :=
    integral_kernel_height_eq hb hc' c0 hc h0 hz
  rcases hr with him | hns
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : ℂ) = b := ⟨b.re, Complex.ext rfl (by simp [him])⟩
    have hr0 : 0 < r := by simpa using hb
    rw [width, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at hz
    have h : StateIntegral.IsPhiHeight r c := by
      obtain ⟨hne, h1, h2⟩ := hc
      rw [← Complex.ofReal_inv, Complex.ofReal_re] at h2
      rw [Complex.ofReal_re] at h1
      exact ⟨hne, by rwa [← lt_div_iff₀ hr0, div_eq_mul_inv], by rwa [div_lt_iff₀ hr0]⟩
    rw [faddeevPhiC_ofReal hr0, StateIntegral.faddeevPhi_eq_of_height hr0 h h0 hz]
    rfl
  · have hre : b⁻¹.re = b.re := by rw [Complex.inv_re, hns, div_one]
    have hn : ⌊|z.im| / (Complex.faddeevPeriod b).re⌋₊ = 0 := by
      rw [Complex.faddeevPeriod, if_pos hre.ge, Nat.floor_eq_zero, div_lt_one hb]
      rw [width, hre] at hz
      linarith
    simp [Complex.faddeevPhiC, hn, hb.not_ge, hb.le.not_gt, hlog]

/-- Inverting the parameter does not change the quantum dilogarithm on the strip. -/
theorem faddeevPhiC_inv {b : ℂ} (hb : 0 < b.re) (hr : b.im = 0 ∨ Complex.normSq b = 1) {z : ℂ}
    (hz : |z.im| < width b / 2) : Complex.faddeevPhiC b⁻¹ z = Complex.faddeevPhiC b z := by
  have hb' := inv_re_pos hb
  have hr' : b⁻¹.im = 0 ∨ Complex.normSq b⁻¹ = 1 :=
    hr.imp (fun h => by simp [Complex.inv_im, h]) fun h => by simp [h]
  obtain ⟨c, h0, hc⟩ := exists_isHeight hb
  have hc' : IsHeight b⁻¹ c := ⟨hc.1, hc.2.2, by rw [inv_inv]; exact hc.2.1⟩
  rw [faddeevPhiC_eq_exp_logPhi hb hr hc h0 hz,
    faddeevPhiC_eq_exp_logPhi hb' hr' hc' h0 (by rwa [width, inv_inv, add_comm])]
  refine congrArg Complex.exp (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  simp only [kernel, div_inv_eq_mul]
  rw [mul_comm b⁻¹, mul_comm _ b, ← div_eq_mul_inv]
  ring

end AndersenKashaev
