import Mathlib.Analysis.Complex.Basic

/-!
# Values of the Möbius transformations of the unit disc at `1`, `-1`, `I`, `-I`

For `‖a‖ < 1` and `‖c‖ = 1` the Möbius transformation `z ↦ (c z + a) / (1 + ā c z)` of the unit
disc has no pole on the closed disc.  None of them maps `1, I, -1` to `1, -I, -1` (they preserve
the cyclic order of the circle), and the only one fixing `1`, `-1` and `-I` is the identity.
-/

open scoped ComplexConjugate

namespace Complex

/-- For `‖a‖ < 1` and `‖w‖ ≤ 1` the number `1 - ā w` is not zero. -/
theorem one_sub_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - conj a * w ≠ 0 := by
  intro h
  have h1 : conj a * w = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_mul, RCLike.norm_conj, norm_one] at h2
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- For `‖a‖ < 1` and `‖w‖ ≤ 1` the number `1 + ā w` is not zero. -/
theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by
  have h := one_sub_conj_mul_ne_zero (a := -a) (by simpa using ha) hw
  simpa using h

/-- The denominator of a Möbius transformation of the disc does not vanish on the unit circle. -/
theorem one_add_conj_mul_mul_ne_zero {a c z : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hz : ‖z‖ = 1) :
    1 + conj a * c * z ≠ 0 := by
  have h := one_add_conj_mul_ne_zero (w := c * z) ha (by rw [norm_mul, hc, hz, one_mul])
  rwa [← mul_assoc] at h

/-- No Möbius transformation of the unit disc maps `1`, `I`, `-1` to `1`, `-I`, `-1`. -/
theorem not_moebius_one_I_neg_one {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (h1 : (1 : ℂ) = (c * 1 + a) / (1 + conj a * c * 1))
    (hI : -I = (c * I + a) / (1 + conj a * c * I))
    (hm : (-1 : ℂ) = (c * (-1) + a) / (1 + conj a * c * (-1))) : False := by
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc norm_one)] at h1
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc norm_I)] at hI
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc (by simp))] at hm
  have hc1 : c = 1 := by linear_combination (-(1 : ℂ) / 2) * h1 + (1 / 2) * hm
  subst hc1
  have ha1 : conj a = a := by linear_combination h1
  have hI2 : I * I = -1 := I_mul_I
  have h2 : (2 : ℂ) * I = 0 := by linear_combination (-1 : ℂ) * hI - conj a * hI2 + ha1
  simp at h2

/-- A Möbius transformation of the unit disc fixing `1`, `-1` and `-I` is the identity. -/
theorem moebius_eq_id_of_fixed {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (h1 : (1 : ℂ) = (c * 1 + a) / (1 + conj a * c * 1))
    (hm : (-1 : ℂ) = (c * (-1) + a) / (1 + conj a * c * (-1)))
    (hI : -I = (c * (-I) + a) / (1 + conj a * c * (-I))) : a = 0 ∧ c = 1 := by
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc norm_one)] at h1
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc (by simp))] at hm
  rw [eq_div_iff (one_add_conj_mul_mul_ne_zero ha hc (by simp))] at hI
  have hc1 : c = 1 := by linear_combination (-(1 : ℂ) / 2) * h1 + (1 / 2) * hm
  subst hc1
  have ha1 : conj a = a := by linear_combination h1
  have hI2 : I * I = -1 := I_mul_I
  have h2 : (2 : ℂ) * a = 0 := by linear_combination (-1 : ℂ) * hI + conj a * hI2 - ha1
  exact ⟨by simpa using h2, rfl⟩

end Complex
