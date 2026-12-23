import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.Algebra.BigOperators.QPochhammer
import Canon.HabiroRing.QPochhammer
import Canon.NumberTheory.HabiroRing.Basic
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Ring

open Finset

section General

variable {R : Type*} [CommRing R]

/-- Value: `(x; q)_0 = 1`, the empty product. -/
theorem qPochhammer_zero (x q : R) : qPochhammer x q 0 = 1 :=
  prod_range_zero _

/-- Property: the recursion `(x; q)_{n+1} = (x; q)_n (1 - x q^n)`; with `(x; q)_0 = 1` it
determines the symbol. -/
theorem qPochhammer_succ (x q : R) (n : ℕ) :
    qPochhammer x q (n + 1) = qPochhammer x q n * (1 - x * q ^ n) :=
  prod_range_succ _ n

/-- Value: `(x; q)_1 = 1 - x`, whatever `q` is. -/
theorem qPochhammer_one (x q : R) : qPochhammer x q 1 = 1 - x := by
  rw [qPochhammer_succ, qPochhammer_zero, pow_zero, mul_one, one_mul]

/-- Value: `(x; q)_2 = (1 - x)(1 - xq)`. -/
theorem qPochhammer_two (x q : R) : qPochhammer x q 2 = (1 - x) * (1 - x * q) := by
  rw [qPochhammer_succ, qPochhammer_one, pow_one]

/-- Value: `(x; q)_3 = (1 - x)(1 - xq)(1 - xq^2)`. -/
theorem qPochhammer_three (x q : R) :
    qPochhammer x q 3 = (1 - x) * (1 - x * q) * (1 - x * q ^ 2) := by
  rw [qPochhammer_succ, qPochhammer_two]

/-- Property: the product as the source indexes it, `(x; q)_n = ∏_{j=1}^{n} (1 - x q^{j-1})`. -/
theorem qPochhammer_eq_prod_Icc (x q : R) (n : ℕ) :
    qPochhammer x q n = ∏ j ∈ Icc 1 n, (1 - x * q ^ (j - 1)) := by
  induction n with
  | zero => rw [qPochhammer_zero, Icc_eq_empty (by decide), prod_empty]
  | succ n ih =>
    rw [qPochhammer_succ, ih, prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
      Nat.add_sub_cancel]

/-- Property: splitting off the first factor, `(x; q)_{n+1} = (1 - x) (xq; q)_n`. -/
theorem qPochhammer_succ_eq_mul_shift (x q : R) (n : ℕ) :
    qPochhammer x q (n + 1) = (1 - x) * qPochhammer (x * q) q n := by
  rw [qPochhammer, prod_range_succ', pow_zero, mul_one, mul_comm]
  exact congrArg ((1 - x) * ·) (prod_congr rfl fun j _ => by rw [pow_succ', mul_assoc])

/-- Property: `(x; q)_{m+n} = (x; q)_m (x q^m; q)_n`. -/
theorem qPochhammer_add (x q : R) (m n : ℕ) :
    qPochhammer x q (m + n) = qPochhammer x q m * qPochhammer (x * q ^ m) q n := by
  induction n with
  | zero => rw [Nat.add_zero, qPochhammer_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, qPochhammer_succ, ih, qPochhammer_succ, mul_assoc,
      mul_assoc x, ← pow_add]

/-- Property: the functional equation `(x; q)_n (1 - x q^n) = (1 - x) (xq; q)_n`. -/
theorem qPochhammer_mul_one_sub (x q : R) (n : ℕ) :
    qPochhammer x q n * (1 - x * q ^ n) = (1 - x) * qPochhammer (x * q) q n := by
  rw [← qPochhammer_succ, qPochhammer_succ_eq_mul_shift]

/-- Property: `(x; q)_n (-x; q)_n = (x^2; q^2)_n`. -/
theorem qPochhammer_mul_neg (x q : R) (n : ℕ) :
    qPochhammer x q n * qPochhammer (-x) q n = qPochhammer (x ^ 2) (q ^ 2) n := by
  rw [qPochhammer, qPochhammer, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

/-- Property: ring homomorphisms commute with the symbol, `f ((x; q)_n) = (f x; f q)_n`. -/
theorem map_qPochhammer {S : Type*} [CommRing S] (f : R →+* S) (x q : R) (n : ℕ) :
    f (qPochhammer x q n) = qPochhammer (f x) (f q) n := by
  simp [qPochhammer, map_prod]

/-- Value: `(0; q)_n = 1` for every `n`. -/
theorem qPochhammer_zero_left (q : R) (n : ℕ) : qPochhammer 0 q n = 1 :=
  prod_eq_one fun j _ => by rw [zero_mul, sub_zero]

/-- Value: for `q = 1` all factors agree, `(x; 1)_n = (1 - x)^n`. -/
theorem qPochhammer_one_right (x : R) (n : ℕ) : qPochhammer x 1 n = (1 - x) ^ n := by
  simp [qPochhammer]

/-- Value: for `q = 0` only the first factor is not `1`, `(x; 0)_{n+1} = 1 - x`. -/
theorem qPochhammer_zero_right (x : R) (n : ℕ) : qPochhammer x 0 (n + 1) = 1 - x := by
  rw [qPochhammer_succ_eq_mul_shift, mul_zero, qPochhammer_zero_left, mul_one]

/-- Property: `(x; q)_n` vanishes as soon as `x q^j = 1` for some `j < n`. -/
theorem qPochhammer_eq_zero_of_mul_pow_eq_one {x q : R} {j n : ℕ} (hj : j < n)
    (h : x * q ^ j = 1) : qPochhammer x q n = 0 :=
  prod_eq_zero (mem_range.2 hj) (by rw [h, sub_self])

/-- Property: over a domain, `(x; q)_n = 0` exactly when `x q^j = 1` for some `j < n`. -/
theorem qPochhammer_eq_zero_iff [IsDomain R] {x q : R} {n : ℕ} :
    qPochhammer x q n = 0 ↔ ∃ j < n, x * q ^ j = 1 := by
  rw [qPochhammer, prod_eq_zero_iff]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, mem_range.1 hj, (sub_eq_zero.1 h).symm⟩,
    fun ⟨j, hj, h⟩ => ⟨j, mem_range.2 hj, sub_eq_zero.2 h.symm⟩⟩

end General

/-- Value: over `ℤ`, `(2; 3)_3 = (1 - 2)(1 - 6)(1 - 18) = -85`. -/
theorem qPochhammer_int_two_three_three : qPochhammer (2 : ℤ) 3 3 = -85 := by
  decide

/-- Value: over `ℤ`, `(-1; 2)_3 = (1 + 1)(1 + 2)(1 + 4) = 30`. -/
theorem qPochhammer_int_neg_one_two_three : qPochhammer (-1 : ℤ) 2 3 = 30 := by
  decide

/-- Non-example: `(2; 3)_3` is not the product `(1 + 2)(1 + 6)(1 + 18) = 399` with the other
sign, nor `(1 - 3)(1 - 6)(1 - 12) = -110` with `x` and `q` exchanged, nor the product
`(1 - 2)(1 - 8)(1 - 512) = -3577` of the factors `1 - x^{q^j}`. -/
theorem qPochhammer_int_two_three_three_ne :
    qPochhammer (2 : ℤ) 3 3 ≠ 399 ∧ qPochhammer (2 : ℤ) 3 3 ≠ -110 ∧
      qPochhammer (2 : ℤ) 3 3 ≠ -3577 := by
  decide

/-- Example (complex numbers): `(-1; i)_2 = (1 + 1)(1 + i) = 2 + 2i`. -/
theorem qPochhammer_complex_neg_one_I_two :
    qPochhammer (-1 : ℂ) Complex.I 2 = 2 + 2 * Complex.I := by
  rw [qPochhammer_two]
  ring

section Indeterminates

open MvPolynomial

/-- Example (indeterminates): in `ℤ[x, q]`, `(x; q)_2 = 1 - x - xq + x^2 q`. -/
theorem qPochhammer_indeterminates_two :
    qPochhammer (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) 2 = 1 - X 0 - X 0 * X 1 + X 0 ^ 2 * X 1 := by
  rw [qPochhammer_two]
  ring

/-- Property: the symbol of the indeterminates of `ℤ[x, q]` specialises to every q-Pochhammer
symbol of every commutative ring. -/
theorem aeval_qPochhammer_indeterminates {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    aeval ![x, q] (qPochhammer (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) n) = qPochhammer x q n := by
  rw [← AlgHom.coe_toRingHom, map_qPochhammer]
  simp

/-- The symbol of the indeterminates of `ℤ[x, q]` is not zero, for any `n`. -/
theorem qPochhammer_indeterminates_ne_zero (n : ℕ) :
    qPochhammer (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) n ≠ 0 := fun h => by
  have e := aeval_qPochhammer_indeterminates (0 : ℤ) 0 n
  rw [h, map_zero, qPochhammer_zero_left] at e
  exact zero_ne_one e

end Indeterminates

section Links

variable {R : Type*} [CommRing R]

/-- Link: the one-variable symbol `(x)_n = (1 - x) ⋯ (1 - x^n)` is `(x; x)_n`. -/
theorem qPochhammerSelf_eq (x : R) (n : ℕ) : qPochhammerSelf x n = qPochhammer x x n := by
  induction n with
  | zero => simp [qPochhammerSelf, qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ, ← ih, qPochhammerSelf,
      prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ← qPochhammerSelf, pow_succ']

/-- Link: the symbol `(x; q)_n` written `qPochhammerSymbol x q n` elsewhere in the library is
the same element. -/
theorem qPochhammerSymbol_eq (x q : R) (n : ℕ) : qPochhammerSymbol x q n = qPochhammer x q n := by
  induction n with
  | zero => simp [qPochhammerSymbol, qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ, ← ih]
    simp [qPochhammerSymbol, List.range_succ, mul_comm x]

/-- Link: `Polynomial.qPochhammer R n` is the symbol `(X; X)_n` of the variable of `R[X]`. -/
theorem polynomial_qPochhammer_eq (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial.qPochhammer R n = qPochhammer (Polynomial.X : Polynomial R) Polynomial.X n :=
  prod_congr rfl fun j _ => by rw [pow_succ']

/-- Link: the polynomial `(q)_n` of the Habiro ring is the symbol `(X; X)_n` of `ℤ[X]`. -/
theorem habiroRingB_qPochhammer_eq (n : ℕ) :
    HabiroRingB.qPochhammer n = qPochhammer (Polynomial.X : Polynomial ℤ) Polynomial.X n :=
  prod_congr rfl fun j _ => by rw [pow_succ']

end Links

end Ring
