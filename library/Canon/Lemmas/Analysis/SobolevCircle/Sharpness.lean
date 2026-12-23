/-
The Sobolev orders on the circle are distinct.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Space
import Mathlib.Analysis.PSeries

/-!
# The orders of the Sobolev spaces are distinct

For `t < s` some distribution of class `H^t` has infinite energy of order `s`: the one with
coefficient `(1 + n^2)^(-(s + 1/2)/2)` in degree `n`.

## Main results

* `SobolevCircle.Space.exists_tsum_weight_eq_top`: it exists.
* `SobolevCircle.Space.exists_energy_toFun_eq_top`: for `t > 1/2` it is a function.
-/

open scoped ENNReal ComplexConjugate

noncomputable section

namespace SobolevCircle

/-- The weights of order `-1/2` are not summable. -/
theorem tsum_weight_neg_half_eq_top :
    ∑' n : ℤ, ENNReal.ofReal (weight (-(1 / 2)) n) = ⊤ := by
  refine top_le_iff.1 ?_
  have hN : ∑' k : ℕ, ENNReal.ofReal (1 / (k + 1 : ℝ)) = ⊤ := by
    by_contra h
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 ?_)
    refine (ENNReal.summable_toReal h).congr fun k => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    push_cast
    rfl
  rw [← hN]
  refine (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective Nat.cast_injective
      fun n : ℤ => ENNReal.ofReal (weight (-(1 / 2)) n))
  have h0 : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
  show _ ≤ (1 + (((k : ℕ) : ℤ) : ℝ) ^ 2) ^ (-(1 / 2) : ℝ)
  rw [Int.cast_natCast, Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ (Real.sqrt_pos.2 h0) ((Real.sqrt_le_left (by positivity)).2
      (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))

namespace Space

/-- For `t < s` some element of order `t` has infinite energy of order `s`. -/
theorem exists_tsum_weight_eq_top {t s : ℝ} (h : t < s) :
    ∃ a : Space t, ∑' n, ENNReal.ofReal (weight s n) * ‖coeff a n‖ₑ ^ 2 = ⊤ := by
  let c : ℤ → ℂ := fun n => (weight (-(s + 1 / 2) / 2) n : ℝ)
  have hc : ∀ r : ℝ, ∀ n, ENNReal.ofReal (weight r n) * ‖c n‖ₑ ^ 2 =
      ENNReal.ofReal (weight (r - (s + 1 / 2)) n) := fun r n => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (weight_pos _ _).le]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ n).le, sq]
    rw [← weight_add, ← weight_add]
    ring_nf
  have hfin : ∑' n, ENNReal.ofReal (weight t n) * ‖c n‖ₑ ^ 2 ≠ ⊤ := by
    rw [tsum_congr (hc t), show t - (s + 1 / 2) = -(s - t + 1 / 2) by ring]
    exact tsum_weight_neg_ne_top (by linarith)
  refine ⟨ofCoeff c (fun n => by simp [c, weight]) hfin, ?_⟩
  simp only [coeff_ofCoeff]
  rw [tsum_congr (hc s), show s - (s + 1 / 2) = -(1 / 2) by ring]
  exact tsum_weight_neg_half_eq_top

/-- For `1/2 < t < s` some continuous function of finite energy of order `t` has infinite energy
of order `s`. -/
theorem exists_energy_toFun_eq_top {T : ℝ} [hT : Fact (0 < T)] {t s : ℝ} (ht : 1 / 2 < t)
    (h : t < s) :
    ∃ a : Space t, energy (T := T) s (fun x => ((toFun ht a x : ℝ) : ℂ)) = ⊤ := by
  obtain ⟨a, ha⟩ := exists_tsum_weight_eq_top h
  refine ⟨a, ?_⟩
  rw [show (fun x : AddCircle T => ((toFun ht a x : ℝ) : ℂ)) = toComplexFun ht a from
    funext (ofReal_toFun ht a), energy]
  simpa only [fourierCoeff_toComplexFun] using ha

end Space

end SobolevCircle
