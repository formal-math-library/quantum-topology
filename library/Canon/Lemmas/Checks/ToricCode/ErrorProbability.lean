/-
The probability of an error chain as a product of powers and as a Boltzmann weight.
-/
import Canon.ToricCode.NoisyMemory
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The probability of an error chain

The library gives an error chain the product of `p` over its links and of `1 - p` over the other
links.  Here this is the product of powers of the source, and the probability of the chains
`e + c`, for fixed `e`, is a constant times the Boltzmann weight of the spins `1 - 2 c` with the
couplings that `e` determines.

## Main results

* `Checks.ErrorProbability.bernoulliWeight_eq_prod_pow`
* `Checks.ErrorProbability.bernoulliWeight_eq_mul_prod_pow`
* `Checks.ErrorProbability.bernoulliWeight_add_eq`
-/

open ToricCode

namespace Checks.ErrorProbability

variable {ι : Type*} [Fintype ι]

/-- A number modulo two is zero or one. -/
theorem eq_zero_or_eq_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

/-- A link has the weight `p` or `1 - p` according to its occupation number, `0` or `1`. -/
theorem bernoulliWeight_eq_prod_pow (p : ℝ) (e : ι → ZMod 2) :
    bernoulliWeight p e = ∏ l, (1 - p) ^ (1 - (e l).val) * p ^ (e l).val := by
  refine Finset.prod_congr rfl fun l _ => ?_
  rcases eq_zero_or_eq_one (e l) with h | h <;> simp [h, ZMod.val_one]

/-- Each link of a chain brings the factor `p / (1 - p)`. -/
theorem bernoulliWeight_eq_mul_prod_pow {p : ℝ} (hp : p ≠ 1) (e : ι → ZMod 2) :
    bernoulliWeight p e = (∏ _l : ι, (1 - p)) * ∏ l, (p / (1 - p)) ^ (e l).val := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hp' : 1 - p ≠ 0 := sub_ne_zero.2 hp.symm
  rcases eq_zero_or_eq_one (e l) with h | h <;> simp [h, ZMod.val_one, mul_div_cancel₀ _ hp']

/-- The chains `e + c` have the probabilities of the spins `1 - 2 c` at inverse temperature one,
for the couplings `J` with `exp (-2 J)` equal to `p / (1 - p)` off the chain `e` and to
`(1 - p) / p` on it. -/
theorem bernoulliWeight_add_eq {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (e : ι → ZMod 2) {J : ι → ℝ}
    (hJ : ∀ l, Real.exp (-2 * J l) = if e l = 0 then p / (1 - p) else (1 - p) / p)
    (c : ι → ZMod 2) :
    bernoulliWeight p (e + c) =
      √(p * (1 - p)) ^ Fintype.card ι * ∏ l, Real.exp (J l * (1 - 2 * (c l).val)) := by
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hp : p ≠ 0 := h₀.ne'
  have hp' : 1 - p ≠ 0 := (sub_pos.2 h₁).ne'
  have hJ' : Real.exp (2 * J l) = if e l = 0 then (1 - p) / p else p / (1 - p) := by
    rw [← neg_neg (2 * J l), Real.exp_neg, ← neg_mul, hJ]
    split_ifs <;> rw [inv_div]
  have key : ∀ x q : ℝ, 0 ≤ q → p * (1 - p) * Real.exp (2 * x) = q ^ 2 →
      √(p * (1 - p)) * Real.exp x = q := fun x q hq h => by
    rw [← mul_div_cancel_left₀ x (two_ne_zero' ℝ), Real.exp_half,
      ← Real.sqrt_mul (mul_pos h₀ (sub_pos.2 h₁)).le, h, Real.sqrt_sq hq]
  refine (key _ _ (by split_ifs <;> linarith) ?_).symm
  rcases eq_zero_or_eq_one (c l) with h | h
  · rw [show 2 * (J l * (1 - 2 * ((c l).val : ℝ))) = 2 * J l by simp [h], hJ']
    rcases eq_zero_or_eq_one (e l) with h' | h' <;> simp [h, h'] <;> field_simp
  · rw [show 2 * (J l * (1 - 2 * ((c l).val : ℝ))) = -2 * J l by
      simp only [h, ZMod.val_one, Nat.cast_one]; ring, hJ]
    rcases eq_zero_or_eq_one (e l) with h' | h' <;> simp [h, h', CharTwo.add_self_eq_zero] <;>
      field_simp

end Checks.ErrorProbability
