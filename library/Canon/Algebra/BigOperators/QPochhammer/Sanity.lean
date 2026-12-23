import Canon.Algebra.BigOperators.QPochhammer
import Canon.NumberTheory.HabiroRing.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace qPochhammerSelf.Sanity

open Finset

section General

variable {R : Type*} [CommRing R]

/-- Value: `(x)_0 = 1`, the empty product. -/
theorem zero_eq_one (x : R) : qPochhammerSelf x 0 = 1 := by
  simp [qPochhammerSelf]

/-- Property: the recursion `(x)_{n+1} = (x)_n (1 - x^{n+1})`; with `(x)_0 = 1` it determines
the symbol. -/
theorem succ_eq_mul (x : R) (n : ℕ) :
    qPochhammerSelf x (n + 1) = qPochhammerSelf x n * (1 - x ^ (n + 1)) :=
  Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) _

/-- Value: `(x)_1 = 1 - x`. -/
theorem one_eq_sub (x : R) : qPochhammerSelf x 1 = 1 - x := by
  simp [qPochhammerSelf]

/-- Value: `(x)_2 = (1 - x)(1 - x^2)`. -/
theorem two_eq_mul (x : R) : qPochhammerSelf x 2 = (1 - x) * (1 - x ^ 2) := by
  rw [succ_eq_mul, one_eq_sub]

/-- Property: the same product indexed from `0`: `(x)_n = ∏_{j < n} (1 - x^{j+1})`. -/
theorem eq_prod_range (x : R) (n : ℕ) :
    qPochhammerSelf x n = ∏ j ∈ range n, (1 - x ^ (j + 1)) := by
  induction n with
  | zero => simp [qPochhammerSelf]
  | succ n ih => rw [succ_eq_mul, ih, prod_range_succ]

/-- Property: ring homomorphisms commute with the symbol, `f ((x)_n) = (f x)_n`. -/
theorem map_eq {S : Type*} [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (qPochhammerSelf x n) = qPochhammerSelf (f x) n := by
  simp [qPochhammerSelf, map_prod]

/-- Property: `(x)_n` vanishes as soon as `x ^ i = 1` for some `1 ≤ i ≤ n`. -/
theorem eq_zero_of_pow_eq_one {x : R} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (h : x ^ i = 1) :
    qPochhammerSelf x n = 0 :=
  Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨hi, hin⟩) (by rw [h, sub_self])

/-- Value: `(0)_n = 1` for every `n`. -/
theorem at_zero (n : ℕ) : qPochhammerSelf (0 : R) n = 1 :=
  Finset.prod_eq_one fun i hi => by
    rw [zero_pow (Nat.pos_iff_ne_zero.1 (Finset.mem_Icc.1 hi).1), sub_zero]

/-- Value: for a primitive `(n+1)`-th root of unity `μ` of a domain, `(μ)_n = n + 1`. -/
theorem primitiveRoot_eq_order [IsDomain R] {n : ℕ} {μ : R} (hμ : IsPrimitiveRoot μ (n + 1)) :
    qPochhammerSelf μ n = n + 1 := by
  rw [eq_prod_range, hμ.prod_one_sub_pow_eq_order]

end General

/-- Value: over `ℤ`, `(2)_3 = (1 - 2)(1 - 4)(1 - 8) = -21`. -/
theorem int_two_three : qPochhammerSelf (2 : ℤ) 3 = -21 := by
  decide

/-- Value: over `ℤ`, `(3)_2 = (1 - 3)(1 - 9) = 16`. -/
theorem int_three_two : qPochhammerSelf (3 : ℤ) 2 = 16 := by
  decide

/-- Value: over `ℤ`, `(-1)_1 = 2`, while `(-1)_2 = 0` since `(-1)^2 = 1`. -/
theorem int_neg_one : qPochhammerSelf (-1 : ℤ) 1 = 2 ∧ qPochhammerSelf (-1 : ℤ) 2 = 0 := by
  decide

/-- Non-example: `(2)_3` is not the product `(1 + 2)(1 + 4)(1 + 8) = 135` of the factors with
the other sign, nor the three-fold power `(1 - 2)^3 = -1`. -/
theorem int_two_three_ne : qPochhammerSelf (2 : ℤ) 3 ≠ 135 ∧ qPochhammerSelf (2 : ℤ) 3 ≠ -1 := by
  decide

/-- Example (a complex number): `(i)_2 = (1 - i)(1 - i^2) = 2 - 2i`. -/
theorem complex_I_two : qPochhammerSelf Complex.I 2 = 2 - 2 * Complex.I := by
  rw [two_eq_mul, Complex.I_sq]
  ring

/-- Example (a formal variable): in `ℤ[X]`, `(X)_2 = 1 - X - X^2 + X^3`. -/
theorem polynomial_X_two :
    qPochhammerSelf (Polynomial.X : Polynomial ℤ) 2 =
      1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [two_eq_mul]
  ring

/-- Link: the symbol of the formal variable `X` of `R[X]` is `Polynomial.qPochhammer R n`. -/
theorem polynomial_qPochhammer_eq (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.qPochhammer R n = qPochhammerSelf (Polynomial.X : Polynomial R) n :=
  (eq_prod_range _ _).symm

end qPochhammerSelf.Sanity
