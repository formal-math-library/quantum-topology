/-
Maps between the values of two one-parameter matrix factorisations, by interpolation.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Interpolation between matrix factorisations

Let `D + e K` and `D' + e K'` be one-parameter families of endomorphisms whose squares are affine
in `e`, with slopes `k` and `k'`, and let `g` intertwine their values at `e = 0`.  Then
`g + κ K g K'` intertwines the value of the first at `e = κ k'` with that of the second at
`e = κ k` (`Dowlin.interpolation`).  Here `K` may depend on `e`: for matrices over polynomials it
is the divided difference `Dowlin.divDiff`.

## Main declarations

* `Dowlin.interpolation`.
* `Dowlin.substVar`, `Dowlin.divDiff`, `Dowlin.X_mul_divDiff`.
-/

namespace Dowlin

/-- **Interpolation.**  If `D + ε • K` and `D' + ε' • K'` satisfy the linear part of squaring to
affine functions of slopes `k`, `k'`, and `g` intertwines `D` and `D'`, then `g + κ • K g K'`
intertwines them for `ε = κ k'` and `ε' = κ k`. -/
theorem interpolation {P A : Type*} [CommRing P] [Ring A] [Algebra P A] {D K D' K' g : A}
    {k k' κ : P} (hK : D * K + K * D + (κ * k') • (K * K) = k • 1)
    (hK' : D' * K' + K' * D' + (κ * k) • (K' * K') = k' • 1) (hg : g * D' = D * g) :
    (D + (κ * k') • K) * (g + κ • (K * g * K')) =
      (g + κ • (K * g * K')) * (D' + (κ * k) • K') := by
  have h2 : D' * K' = k' • 1 - K' * D' - (κ * k) • (K' * K') := by rw [← hK']; abel
  have hDK : D * K = k • 1 - K * D - (κ * k') • (K * K) := by rw [← hK]; abel
  have h1 : D * (K * g * K') = k • (g * K') - k' • (K * g) + K * g * K' * D' +
      (κ * k) • (K * g * K' * K') - (κ * k') • (K * K * g * K') := by
    rw [← mul_assoc, ← mul_assoc, hDK, sub_mul, sub_mul, sub_mul, sub_mul, smul_mul_assoc,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, mul_assoc K D g, ← hg,
      mul_assoc K (g * D') K', mul_assoc g D' K', h2]
    simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    module
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, hg, smul_smul, smul_add]
  simp only [mul_assoc]
  module

section DivDiff

variable {σ R : Type*} [CommRing R] [DecidableEq σ]

open MvPolynomial

/-- The substitution of `x` for the variable `j`. -/
noncomputable def substVar (j : σ) (x : MvPolynomial σ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval (Function.update X j x)

/-- The substitution sends the variable to its value. -/
@[simp]
theorem substVar_X_self (j : σ) (x : MvPolynomial σ R) : substVar j x (X j) = x := by
  simp [substVar]

/-- The substitution fixes the other variables. -/
@[simp]
theorem substVar_X_of_ne {i j : σ} (h : i ≠ j) (x : MvPolynomial σ R) :
    substVar j x (X i) = X i := by
  simp [substVar, Function.update_of_ne h]

/-- The substitution fixes the constants. -/
@[simp]
theorem substVar_C (j : σ) (x : MvPolynomial σ R) (a : R) : substVar j x (C a) = C a :=
  AlgHom.commutes _ a

/-- Substitutions of constants for different variables commute. -/
theorem substVar_comm {i j : σ} (h : i ≠ j) (a b : R) (p : MvPolynomial σ R) :
    substVar i (C a) (substVar j (C b) p) = substVar j (C b) (substVar i (C a) p) := by
  have : (substVar i (C a)).comp (substVar j (C b)) =
      (substVar j (C b)).comp (substVar i (C a : MvPolynomial σ R)) := by
    refine algHom_ext fun l => ?_
    simp only [AlgHom.comp_apply]
    rcases eq_or_ne l i with rfl | hi
    · simp [h]
    rcases eq_or_ne l j with rfl | hj
    · simp [h.symm]
    simp [hi, hj]
  exact AlgHom.congr_fun this p

/-- A second substitution for the same variable by a constant does nothing. -/
theorem substVar_substVar_self (j : σ) (x : MvPolynomial σ R) (b : R) (p : MvPolynomial σ R) :
    substVar j x (substVar j (C b) p) = substVar j (C b) p := by
  have : (substVar j x).comp (substVar j (C b)) = substVar j (C b : MvPolynomial σ R) := by
    refine algHom_ext fun l => ?_
    simp only [AlgHom.comp_apply]
    rcases eq_or_ne l j with rfl | hl
    · simp
    · simp [hl]
  exact AlgHom.congr_fun this p

/-- The divided difference in the variable `j` at `0`. -/
noncomputable def divDiff (j : σ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  (p - substVar j 0 p).divMonomial (Finsupp.single j 1)

/-- The variable times the divided difference is the difference. -/
theorem X_mul_divDiff (j : σ) (p : MvPolynomial σ R) :
    X j * divDiff j p = p - substVar j 0 p := by
  obtain ⟨q, hq⟩ : X j ∣ p - substVar j 0 p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rcases eq_or_ne i j with rfl | hi
      · simp
      · rw [map_mul, substVar_X_of_ne hi, ← sub_mul]
        exact hp.mul_right _
  rw [divDiff, hq, X_mul_divMonomial]

omit [DecidableEq σ] in
/-- A multiple of the variable determines the factor. -/
theorem eq_of_X_mul_eq {j : σ} {p q : MvPolynomial σ R} (h : X j * p = X j * q) : p = q := by
  rw [← X_mul_divMonomial j p, h, X_mul_divMonomial]

/-- A polynomial without the variable `j` has divided difference zero. -/
theorem divDiff_of_substVar_eq {j : σ} {p : MvPolynomial σ R} (h : substVar j 0 p = p) :
    divDiff j p = 0 :=
  eq_of_X_mul_eq (j := j) (by rw [X_mul_divDiff, h, sub_self, mul_zero])

/-- Divided differences commute with the substitution of zero for another variable. -/
theorem substVar_divDiff {i j : σ} (h : i ≠ j) (p : MvPolynomial σ R) :
    substVar i 0 (divDiff j p) = divDiff j (substVar i 0 p) := by
  refine eq_of_X_mul_eq (j := j) ?_
  have := substVar_comm h 0 0 p
  simp only [map_zero] at this
  rw [X_mul_divDiff, ← substVar_X_of_ne h.symm (0 : MvPolynomial σ R), ← map_mul, X_mul_divDiff,
    map_sub, this]

/-- Divided differences commute with constant factors. -/
theorem divDiff_C_mul (j : σ) (a : R) (p : MvPolynomial σ R) :
    divDiff j (C a * p) = C a * divDiff j p := by
  refine eq_of_X_mul_eq (j := j) ?_
  rw [X_mul_divDiff, mul_left_comm, X_mul_divDiff, map_mul, substVar_C, mul_sub]

end DivDiff

end Dowlin
