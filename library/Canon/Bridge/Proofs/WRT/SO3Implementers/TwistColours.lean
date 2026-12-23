/-
The values of the odd twist polynomial at the colours counted from the middle.
-/
import Canon.Bridge.Proofs.WRT.SO3Implementers.OddTwistPolynomial
import Canon.Lemmas.WRT.LarsenWang.Colours
import Canon.Lemmas.WRT.LarsenWang.CurvePair

/-!
# The twists of the colours counted from the middle

At a primitive `2r`-th root of unity, `r = 2m + 1`, a loop round `j` strands has the value of the
colour `m - 1 - j` counted from the middle, and the twist of the colour `k` is a constant multiple
of a primitive `r`-th root to the power `(2k+1)²`.

## Main results

* `Canon.Skein.exists_eval_oddTwistPolynomial_colourValue`
-/

noncomputable section

open Polynomial Finset

namespace Canon.Skein

open Encircling (loopEigen)
open Slide (twistValue)
open WRT.LarsenWang (colourValue)

variable {A : ℂˣ} {m : ℕ} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
include hA

/-- A colour counted from the middle has the value of a loop round `m - 1 - k` strands. -/
theorem colourValue_eq_loopEigen {k : ℕ} (hk : k < m) :
    colourValue A k = loopEigen A (m - 1 - k) := by
  have h := WRT.LarsenWang.zpow_half hA
  rw [zpow_natCast, show 2 * m + 1 = (2 * k + 1) + (2 * (m - 1 - k) + 2) by omega, pow_add] at h
  rw [loopEigen_eq, colourValue, WRT.LarsenWang.powerValue,
    show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    show (A : ℂ) ^ (2 * k + 1) = -((A : ℂ) ^ (2 * (m - 1 - k) + 2))⁻¹ from by
      rw [neg_eq_neg_one_mul, ← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ A.ne_zero), mul_one],
    inv_neg, inv_inv]
  ring

/-- **The twists of the colours** are a constant times the powers `(2k+1)²` of a primitive
`r`-th root of unity. -/
theorem exists_eval_oddTwistPolynomial_colourValue :
    ∃ ζ c : ℂ, IsPrimitiveRoot ζ (2 * m + 1) ∧ c ≠ 0 ∧ ∀ k < m,
      (oddTwistPolynomial A m).eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2 := by
  have hcop : Nat.Coprime (m + 1) (2 * m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one, show 2 * m + 1 = m + (m + 1) by ring, Nat.gcd_add_self_right,
      Nat.gcd_comm, Nat.gcd_self_add_right, Nat.gcd_one_right]
  have hneg : IsPrimitiveRoot (-(A : ℂ)) (2 * m + 1) := by
    have h := WRT.LarsenWang.zpow_half hA
    rw [zpow_natCast] at h
    rw [show -(A : ℂ) = ((A : ℂ) ^ 2) ^ (m + 1) by
      rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, h, neg_one_mul]]
    exact (hA.pow (by omega) rfl).pow_of_coprime _ hcop
  refine ⟨(-(A : ℂ)) ^ (m + 1) ^ 2, (-(A : ℂ))⁻¹, hneg.pow_of_coprime _ (hcop.pow_left 2),
    inv_ne_zero (neg_ne_zero.2 A.ne_zero), fun k hk => ?_⟩
  rw [colourValue_eq_loopEigen hA hk,
    eval_oddTwistPolynomial (IsPrimitiveRoot.coe_units_iff.1 hA) (by omega), ← pow_mul]
  have he : (-(A : ℂ)) ^ (m - 1 - k + 1) ^ 2 = (-(A : ℂ)) ^ ((m + 1) ^ 2 * (2 * k + 1) ^ 2) := by
    rw [WRT.LarsenWang.pow_eq_pow_iff_natCast hneg (by omega), show m - 1 - k + 1 = m - k by omega]
    have h0 : (2 * (m : ZMod (2 * m + 1)) + 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 * m + 1)
    push_cast [Nat.cast_sub hk.le]
    linear_combination (((m : ZMod (2 * m + 1)) - k - (m + 1) * (2 * k + 1)) * (k + 1)) * h0
  rw [← he, show (m - 1 - k + 1) ^ 2 = (m - 1 - k) ^ 2 + 2 * (m - 1 - k) + 1 by ring, pow_succ',
    ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 A.ne_zero), one_mul, twistValue, neg_pow (A : ℂ),
    pow_add (-1 : ℂ), Even.neg_one_pow (even_two_mul _), mul_one, pow_two (m - 1 - k), pow_mul]
  rcases Nat.even_or_odd (m - 1 - k) with h | h <;> simp [h.neg_one_pow]

end Canon.Skein

end
