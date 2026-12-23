/-
The iterates of a map that moves an element as a Dehn twist moves a curve crossing once.
-/
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The orbit of a curve under a twist

Let `Θ` be an endomorphism of an algebra, `x` a fixed element and `y` an element whose image is
given by the two relations that hold for the classes `x`, `y` of two curves crossing once and the
twist `Θ` about the first.  Up to powers of `A` the elements `Θ ^ k y` satisfy the recursion of the
Chebyshev polynomials in `x`, so the orbit of `y` is finite when `S_{r-1}` vanishes at `x` and
`A ^ (4 r) = 1`.

## Main results

* `Checks.TwistOrder.add_two_mul_eq`: solutions of the recursion are periodic.
* `Checks.TwistOrder.map_iterate_eq`: the orbit of `y`.
-/

open Polynomial

namespace Checks.TwistOrder

section Recursion

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {x : B} {Y : ℕ → B}

/-- A solution of the recursion of the Chebyshev polynomials, in terms of two of its values. -/
theorem add_eq_of_recursion (h : ∀ k, Y (k + 2) = x * Y (k + 1) - Y k) (k n : ℕ) :
    Y (k + n) = aeval x (Chebyshev.S R (n - 1)) * Y (k + 1) -
      aeval x (Chebyshev.S R (n - 2)) * Y k := by
  have hS : ∀ m : ℤ, aeval x (Chebyshev.S R (m + 1)) =
      x * aeval x (Chebyshev.S R m) - aeval x (Chebyshev.S R (m - 1)) := fun m => by
    rw [Chebyshev.S_add_one, map_sub, map_mul, aeval_X]
  induction n using Nat.twoStepInduction with
  | zero => simp [Chebyshev.S_neg_two]
  | one => simp
  | more n h₀ h₁ =>
    rw [← add_assoc, h, add_assoc, h₁, h₀,
      show ((n + 2 : ℕ) : ℤ) - 1 = n - 1 + 1 + 1 by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) - 2 = n - 1 + 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 1 = n - 1 + 1 by push_cast; ring,
      show ((n + 1 : ℕ) : ℤ) - 2 = n - 1 by push_cast; ring, hS (n - 1 + 1), hS (n - 1)]
    rw [show (n : ℤ) - 1 + 1 - 1 = n - 1 by ring, show (n : ℤ) - 1 - 1 = n - 2 by ring]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel

/-- When `S_{r-1}` vanishes at `x` the solutions have the period `2 r`. -/
theorem add_two_mul_eq (h : ∀ k, Y (k + 2) = x * Y (k + 1) - Y k) {r : ℕ}
    (hx : aeval x (Chebyshev.S R (r - 1)) = 0) (k : ℕ) : Y (k + 2 * r) = Y k := by
  have hr : ∀ k, Y (k + r) = -(aeval x (Chebyshev.S R (r - 2)) * Y k) := fun k => by
    rw [add_eq_of_recursion (R := R) h, hx, zero_mul, zero_sub]
  have hsq : aeval x (Chebyshev.S R (r - 2)) * aeval x (Chebyshev.S R (r - 2)) = 1 := by
    have e := congrArg (aeval x) (Chebyshev.S_sq_add_S_sq R (r - 2))
    rw [show (r : ℤ) - 2 + 1 = r - 1 by ring, map_sub, map_add, map_pow, map_pow, map_mul, hx,
      mul_zero, sub_zero, zero_pow two_ne_zero, add_zero, map_one, sq] at e
    exact e
  rw [two_mul, ← add_assoc, hr, hr, mul_neg, neg_neg, ← mul_assoc, hsq, one_mul]

end Recursion

variable {R K B : Type*} [CommRing R] [Ring K] [Algebra R K] [Ring B] [Algebra R B] {A : Rˣ}
  {Θ : K →ₐ[R] K} {x y : K}

/-- The recursion satisfied by the orbit of `y`. -/
theorem mul_iterate_eq (hd : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) (hx : Θ x = x)
    (h₁ : (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • Θ y)
    (h₂ : (A : R) • (Θ y * x) - ((A⁻¹ : Rˣ) : R) • (x * Θ y) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • y) (k : ℕ) :
    x * Θ^[k + 1] y = (A : R) • Θ^[k + 2] y + ((A⁻¹ : Rˣ) : R) • Θ^[k] y := by
  induction k with
  | zero =>
    have h₃ := congrArg Θ h₁
    simp only [map_sub, map_smul, map_mul, hx] at h₃
    refine hd.smul_left_cancel.1 ?_
    change _ • (x * Θ y) = _ • ((A : R) • Θ (Θ y) + ((A⁻¹ : Rˣ) : R) • y)
    rw [smul_add, smul_comm _ (A : R), smul_comm _ ((A⁻¹ : Rˣ) : R), ← h₂, ← h₃]
    simp only [smul_sub, smul_smul, Units.mul_inv, Units.inv_mul, one_smul, sq, sub_smul]
    abel
  | succ k ih =>
    have h₃ := congrArg Θ ih
    simp only [map_add, map_smul, map_mul, hx, ← Function.iterate_succ_apply'] at h₃
    exact h₃

/-- **The orbit is finite** where `S_{r-1}` vanishes at `x`, if `A ^ (4 r) = 1`. -/
theorem map_iterate_eq (π : K →ₐ[R] B) (hd : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2))
    (hx : Θ x = x)
    (h₁ : (A : R) • (x * y) - ((A⁻¹ : Rˣ) : R) • (y * x) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • Θ y)
    (h₂ : (A : R) • (Θ y * x) - ((A⁻¹ : Rˣ) : R) • (x * Θ y) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • y) {r : ℕ}
    (hr : aeval (π x) (Chebyshev.S R (r - 1)) = 0) (hA : A ^ (4 * r) = 1) :
    π (Θ^[4 * r] y) = π y := by
  have hrec : ∀ k, (A : R) ^ (k + 2) • π (Θ^[k + 2] y) =
      π x * ((A : R) ^ (k + 1) • π (Θ^[k + 1] y)) - (A : R) ^ k • π (Θ^[k] y) := fun k => by
    rw [mul_smul_comm, ← map_mul, mul_iterate_eq hd hx h₁ h₂, map_add, map_smul, map_smul, smul_add,
      smul_smul, smul_smul, ← pow_succ, pow_succ (A : R) k, mul_assoc, Units.mul_inv, mul_one,
      add_sub_cancel_right]
  have hper := add_two_mul_eq (R := R) (Y := fun k => (A : R) ^ k • π (Θ^[k] y)) hrec hr
  have h4 := (hper (0 + 2 * r)).trans (hper 0)
  have hA' : (A : R) ^ (4 * r) = 1 := by rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  simpa only [show 0 + 2 * r + 2 * r = 4 * r by ring, hA', one_smul, pow_zero,
    Function.iterate_zero, id] using h4

end Checks.TwistOrder
