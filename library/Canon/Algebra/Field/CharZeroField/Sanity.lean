/-
Tests for base fields of characteristic zero.
-/
import Canon.Algebra.Field.CharZeroField
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Tests for `CharZeroField`

Examples: the rational, real and complex numbers. Non-examples: no base field is isomorphic to a
ring `ℤ/n` with `n ≥ 1` (in particular to a prime field `𝔽_p`), nor to the ring of integers.
Properties: a base field has characteristic zero in the sense of `CharP` and of `ringChar`, is
infinite, contains the rational numbers (the unique ring map from `ℚ` is injective), and every
nonzero integer is invertible in it.
-/

namespace CharZeroField

namespace Sanity

/-! ### Examples -/

/-- The field of rational numbers is a base field. -/
def rat : CharZeroField :=
  ⟨ℚ⟩

/-- The field of real numbers is a base field. -/
noncomputable def real : CharZeroField :=
  ⟨ℝ⟩

/-- The field of complex numbers is a base field. -/
noncomputable def complex : CharZeroField :=
  ⟨ℂ⟩

theorem rat_carrier : rat.carrier = ℚ :=
  rfl

theorem real_carrier : real.carrier = ℝ :=
  rfl

theorem complex_carrier : complex.carrier = ℂ :=
  rfl

/-! ### Non-examples -/

/-- No base field is isomorphic to `ℤ/n` for `n ≥ 1`: there `n = 0`. -/
theorem isEmpty_ringEquiv_zmod (K : CharZeroField) (n : ℕ) (hn : n ≠ 0) :
    IsEmpty (K.carrier ≃+* ZMod n) := by
  refine ⟨fun e => hn ?_⟩
  have h : ((n : ℕ) : K.carrier) = 0 := by
    apply e.injective
    rw [map_natCast, map_zero, ZMod.natCast_self]
  exact_mod_cast h

/-- No base field is isomorphic to the prime field `𝔽₂`. -/
theorem isEmpty_ringEquiv_zmod_two (K : CharZeroField) : IsEmpty (K.carrier ≃+* ZMod 2) :=
  isEmpty_ringEquiv_zmod K 2 two_ne_zero

/-- No base field is isomorphic to the ring of integers, where `2` has no inverse. -/
theorem isEmpty_ringEquiv_int (K : CharZeroField) : IsEmpty (K.carrier ≃+* ℤ) := by
  refine ⟨fun e => ?_⟩
  have h2 : (2 : K.carrier) ≠ 0 := two_ne_zero
  have h : e (2 * 2⁻¹) = 1 := by rw [mul_inv_cancel₀ h2, map_one]
  rw [map_mul, map_ofNat] at h
  omega

/-! ### Properties -/

/-- A base field has characteristic zero in the sense of `CharP`. -/
theorem charP_zero (K : CharZeroField) : CharP K.carrier 0 :=
  CharP.ofCharZero K.carrier

/-- The characteristic of a base field, as a number, is zero. -/
theorem ringChar_eq_zero (K : CharZeroField) : ringChar K.carrier = 0 :=
  haveI := charP_zero K
  ringChar.eq K.carrier 0

/-- In a base field a natural number vanishes only if it is zero. -/
theorem natCast_eq_zero_iff (K : CharZeroField) (n : ℕ) : (n : K.carrier) = 0 ↔ n = 0 :=
  Nat.cast_eq_zero

/-- Every nonzero integer is invertible in a base field. -/
theorem intCast_mul_inv_cancel (K : CharZeroField) {n : ℤ} (hn : n ≠ 0) :
    (n : K.carrier) * (n : K.carrier)⁻¹ = 1 :=
  mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn)

/-- A base field contains the rational numbers: the ring map from `ℚ` is injective. -/
theorem algebraMap_rat_injective (K : CharZeroField) :
    Function.Injective (algebraMap ℚ K.carrier) :=
  (algebraMap ℚ K.carrier).injective

/-- A base field is infinite. -/
theorem infinite_carrier (K : CharZeroField) : Infinite K.carrier :=
  Infinite.of_injective (Nat.cast : ℕ → K.carrier) Nat.cast_injective

end Sanity

end CharZeroField
