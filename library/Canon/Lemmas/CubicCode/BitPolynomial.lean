import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Bitwise

/-!
# Polynomials over `ZMod 2` as natural numbers

A natural number stands for the polynomial over `ZMod 2` whose coefficients are its binary
digits. Then exclusive or is addition and the carryless product is multiplication, so identities
between such polynomials can be checked by evaluation.

## Main results

* `CubicCode.bitPoly_xor`, `CubicCode.bitPoly_clmul`: the two operations.
-/

namespace CubicCode

open Polynomial

/-- The polynomial over `ZMod 2` whose coefficients are the binary digits of `a`. -/
noncomputable def bitPoly (a : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range a, if a.testBit i then X ^ i else 0

/-- The coefficients of `bitPoly a` are the binary digits of `a`. -/
theorem coeff_bitPoly (a i : ℕ) : (bitPoly a).coeff i = if a.testBit i then 1 else 0 := by
  rw [bitPoly, finsetSum_coeff, Finset.sum_eq_single i]
  · split <;> simp
  · intro j _ hj
    split <;> simp [coeff_X_pow, Ne.symm hj]
  · intro hi
    have : a < 2 ^ i := (Nat.le_of_not_lt (Finset.mem_range.not.1 hi)).trans_lt Nat.lt_two_pow_self
    simp [Nat.testBit_lt_two_pow this]

/-- No digits give the zero polynomial. -/
theorem bitPoly_zero : bitPoly 0 = 0 := by simp [bitPoly]

/-- Exclusive or is addition. -/
theorem bitPoly_xor (a b : ℕ) : bitPoly (a ^^^ b) = bitPoly a + bitPoly b := by
  ext i
  rw [coeff_add, coeff_bitPoly, coeff_bitPoly, coeff_bitPoly, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp +decide

/-- Doubling is multiplication by the variable. -/
theorem bitPoly_two_mul (a : ℕ) : bitPoly (2 * a) = X * bitPoly a := by
  ext i
  cases i with
  | zero => simp [coeff_bitPoly]
  | succ i =>
    rw [coeff_X_mul, coeff_bitPoly, coeff_bitPoly, Nat.testBit_succ,
      Nat.mul_div_cancel_left _ two_pos]

/-- The lowest digit and the other digits. -/
theorem bitPoly_div_two (b : ℕ) :
    bitPoly b = (if b % 2 = 1 then 1 else 0) + X * bitPoly (b / 2) := by
  ext i
  cases i with
  | zero =>
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [coeff_bitPoly, h]
  | succ i =>
    rw [coeff_add, coeff_X_mul, coeff_bitPoly, coeff_bitPoly, Nat.testBit_succ]
    by_cases h : b % 2 = 1 <;> simp [h, coeff_one]

/-- The carryless product of two natural numbers. -/
def clmul (a b : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ f b a => bif b == 0 then 0 else (bif b % 2 == 1 then a else 0) ^^^ f (b / 2) (2 * a))
    (Nat.log2 b + 1) b a

/-- The carryless product is multiplication. -/
theorem bitPoly_clmul (a b : ℕ) : bitPoly (clmul a b) = bitPoly a * bitPoly b := by
  have key : ∀ n b a : ℕ, b < 2 ^ n →
      bitPoly (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
        (fun _ f b a => bif b == 0 then 0 else (bif b % 2 == 1 then a else 0) ^^^ f (b / 2) (2 * a))
        n b a) = bitPoly a * bitPoly b := by
    intro n
    induction n with
    | zero =>
      intro b a hb
      obtain rfl : b = 0 := by omega
      simp [bitPoly_zero]
    | succ n ih =>
      intro b a hb
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · simp [bitPoly_zero]
      · have hb' : b / 2 < 2 ^ n := by rw [pow_succ] at hb; omega
        have h0 : (b == 0) = false := beq_false_of_ne (by omega)
        simp only [h0, cond_false]
        rw [bitPoly_xor, ih _ _ hb', bitPoly_two_mul, bitPoly_div_two b]
        rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h, bitPoly_zero] <;> ring
  exact key _ _ _ Nat.lt_log2_self

/-- A power of two is a power of the variable. -/
theorem bitPoly_two_pow (n : ℕ) : bitPoly (2 ^ n) = X ^ n := by
  induction n with
  | zero => simp [bitPoly]
  | succ n ih => rw [pow_succ', bitPoly_two_mul, ih, pow_succ']

end CubicCode
