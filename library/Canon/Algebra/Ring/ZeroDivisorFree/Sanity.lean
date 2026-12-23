import Canon.Algebra.Ring.ZeroDivisorFree
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Tests for rings with no zero divisors

The notion agrees with Mathlib's `NoZeroDivisors`; division rings (the real quaternions, a
non-commutative one) and the integers have no zero divisors; `ZMod 6`, `ZMod 4`, `ℤ × ℤ` and
the `2 × 2` integer matrices have some.
-/

namespace Ring

/-- Agreement with Mathlib's class. -/
theorem hasNoZeroDivisors_iff_noZeroDivisors (R : Type*) [Ring R] :
    HasNoZeroDivisors R ↔ NoZeroDivisors R :=
  ⟨fun h => ⟨fun {_ _} hab => h _ _ hab⟩, fun h _ _ hab => h.eq_zero_or_eq_zero_of_mul_eq_zero hab⟩

/-- The contrapositive form: two non-zero elements have a non-zero product. -/
theorem hasNoZeroDivisors_iff_mul_ne_zero (R : Type*) [Ring R] :
    HasNoZeroDivisors R ↔ ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
  constructor
  · intro h a b ha hb hab
    rcases h a b hab with h0 | h0
    · exact ha h0
    · exact hb h0
  · intro h a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · exact absurd hab (h a b ha hb)

/-- Cancellation of a non-zero left factor characterises the absence of zero divisors. -/
theorem hasNoZeroDivisors_iff_left_cancel (R : Type*) [Ring R] :
    HasNoZeroDivisors R ↔ ∀ a b c : R, a ≠ 0 → a * b = a * c → b = c := by
  constructor
  · intro h a b c ha hbc
    have h0 : a * (b - c) = 0 := by rw [mul_sub, hbc, sub_self]
    rcases h a (b - c) h0 with h1 | h1
    · exact absurd h1 ha
    · exact sub_eq_zero.mp h1
  · intro h a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (h a b 0 ha (by rw [hab, mul_zero]))

/-- The integers have no zero divisors. -/
theorem hasNoZeroDivisors_int : HasNoZeroDivisors ℤ :=
  fun _ _ hab => mul_eq_zero.mp hab

/-- A division ring has no zero divisors. -/
theorem hasNoZeroDivisors_of_divisionRing (K : Type*) [DivisionRing K] : HasNoZeroDivisors K :=
  fun _ _ hab => mul_eq_zero.mp hab

/-- The real quaternions have no zero divisors. -/
theorem hasNoZeroDivisors_quaternion : HasNoZeroDivisors (Quaternion ℝ) :=
  hasNoZeroDivisors_of_divisionRing (Quaternion ℝ)

/-- The real quaternions are not commutative, so the notion reaches beyond commutative rings. -/
theorem quaternion_not_commutative : ∃ a b : Quaternion ℝ, a * b ≠ b * a := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h => ?_⟩
  have e1 := Quaternion.imK_mul (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ⟨0, 0, 1, 0⟩
  have e2 := Quaternion.imK_mul (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ⟨0, 1, 0, 0⟩
  rw [h, e2] at e1
  norm_num at e1

/-- The ring with one element has no zero divisors. -/
theorem hasNoZeroDivisors_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] :
    HasNoZeroDivisors R :=
  fun a _ _ => Or.inl (Subsingleton.elim a 0)

/-- In `ZMod 6` the product `2 * 3` is zero. -/
theorem not_hasNoZeroDivisors_zmod_six : ¬ HasNoZeroDivisors (ZMod 6) := by
  intro h
  rcases h 2 3 (by decide) with h2 | h3
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

/-- In `ZMod 4` the square of `2` is zero. -/
theorem not_hasNoZeroDivisors_zmod_four : ¬ HasNoZeroDivisors (ZMod 4) := by
  intro h
  rcases h 2 2 (by decide) with h2 | h2 <;> exact absurd h2 (by decide)

/-- `ZMod p` has no zero divisors for a prime `p`. -/
theorem hasNoZeroDivisors_zmod_of_prime (p : ℕ) [Fact p.Prime] : HasNoZeroDivisors (ZMod p) :=
  fun _ _ hab => mul_eq_zero.mp hab

/-- In `ℤ × ℤ` the product `(1, 0) * (0, 1)` is zero. -/
theorem not_hasNoZeroDivisors_int_prod : ¬ HasNoZeroDivisors (ℤ × ℤ) := by
  intro h
  rcases h (1, 0) (0, 1) (by simp) with h1 | h1
  · exact absurd (congrArg Prod.fst h1) (by simp)
  · exact absurd (congrArg Prod.snd h1) (by simp)

/-- The `2 × 2` integer matrices have zero divisors: a non-zero matrix of square zero. -/
theorem not_hasNoZeroDivisors_matrix : ¬ HasNoZeroDivisors (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro h
  have hsq : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; 0, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hne : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 1
    simp at this
  rcases h _ _ hsq with h1 | h1 <;> exact hne h1

/-- A ring with no zero divisors is prime in the sense of non-commutative ring theory:
if `a * r * b = 0` for every `r`, then `a = 0` or `b = 0`. -/
theorem HasNoZeroDivisors.prime {R : Type*} [Ring R] (h : HasNoZeroDivisors R) (a b : R)
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  have h1 : a * b = 0 := by simpa using hab 1
  exact h a b h1

/-- A ring with no zero divisors has no non-zero nilpotent element. -/
theorem HasNoZeroDivisors.eq_zero_of_pow_eq_zero {R : Type*} [Ring R] (h : HasNoZeroDivisors R)
    (a : R) (n : ℕ) (hn : a ^ n = 0) (h1 : (1 : R) ≠ 0) : a = 0 := by
  induction n with
  | zero => exact absurd (by simpa using hn) h1
  | succ k ih =>
    rw [pow_succ] at hn
    rcases h _ _ hn with h0 | h0
    · exact ih h0
    · exact h0

/-- For a commutative ring: no zero divisors and `1 ≠ 0` together say that it is a domain. -/
theorem hasNoZeroDivisors_and_one_ne_zero_iff_isDomain (R : Type*) [CommRing R] :
    HasNoZeroDivisors R ∧ (1 : R) ≠ 0 ↔ IsDomain R := by
  constructor
  · rintro ⟨h, h1⟩
    have : NoZeroDivisors R := (hasNoZeroDivisors_iff_noZeroDivisors R).mp h
    have : Nontrivial R := ⟨⟨1, 0, h1⟩⟩
    exact NoZeroDivisors.to_isDomain R
  · intro h
    exact ⟨fun a b hab => mul_eq_zero.mp hab, one_ne_zero⟩

/-- Polynomials over the integers have no zero divisors. -/
theorem hasNoZeroDivisors_polynomial_int : HasNoZeroDivisors (Polynomial ℤ) :=
  fun _ _ hab => mul_eq_zero.mp hab

/-- A subring of a ring with no zero divisors has none. -/
theorem HasNoZeroDivisors.subring {R : Type*} [Ring R] (h : HasNoZeroDivisors R)
    (S : Subring R) : HasNoZeroDivisors S := by
  intro a b hab
  rcases h a b (by simpa using congrArg Subtype.val hab) with h1 | h1
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h1)

/-- A ring with more than one element, commutative or not, has no zero divisors exactly when
it is a domain. -/
theorem hasNoZeroDivisors_iff_isDomain (R : Type*) [Ring R] [Nontrivial R] :
    HasNoZeroDivisors R ↔ IsDomain R := by
  rw [hasNoZeroDivisors_iff_noZeroDivisors]
  exact ⟨fun _ => NoZeroDivisors.to_isDomain R, fun _ => inferInstance⟩

end Ring
