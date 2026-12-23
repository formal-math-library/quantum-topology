import Canon.Algebra.Polynomial.LaurentDegree.WithBot
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

noncomputable section

open scoped LaurentPolynomial

namespace LaurentPolynomial.SpanDegreeSanity

variable {R : Type*} [Semiring R]

/-- The support of a binomial `C a * T m + C b * T n` with `m ≠ n`, `a ≠ 0` and `b ≠ 0`. -/
theorem support_C_mul_T_add_C_mul_T {a b : R} {m n : ℤ} (h : m ≠ n) (ha : a ≠ 0)
    (hb : b ≠ 0) : (C a * T m + C b * T n : R[T;T⁻¹]).coeff.support = {m, n} := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single_add_single h ha hb

/-- A Laurent polynomial with support `{m, n}`, `m ≤ n`, has span `n - m`. -/
theorem exponentSpan_of_support_eq_pair {f : R[T;T⁻¹]} {m n : ℤ} (hmn : m ≤ n)
    (h : f.coeff.support = {m, n}) : exponentSpan f = (n - m).toNat := by
  rw [exponentSpan, h]
  apply le_antisymm
  · refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => Int.toNat_le_toNat ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hi hj
    omega
  · exact Finset.le_sup_of_le (Finset.mem_insert_of_mem (Finset.mem_singleton_self n))
      (Finset.le_sup_of_le (Finset.mem_insert_self m {n}) le_rfl)

/-- A Laurent polynomial with non-empty support is non-zero. -/
theorem ne_zero_of_support_eq_pair {f : R[T;T⁻¹]} {m n : ℤ}
    (h : f.coeff.support = {m, n}) : f ≠ 0 := by
  rintro rfl
  have hm := Finset.mem_insert_self m {n}
  rw [← h, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero] at hm
  exact Finset.notMem_empty m hm

/-- At support `{m, n}`, `m ≤ n`, the degree is `n - m`. -/
theorem spanDegree_of_support_eq_pair {f : R[T;T⁻¹]} {m n : ℤ} (hmn : m ≤ n)
    (h : f.coeff.support = {m, n}) : spanDegree f = ((n - m).toNat : WithBot ℕ) := by
  unfold spanDegree
  rw [if_neg (ne_zero_of_support_eq_pair h), exponentSpan_of_support_eq_pair hmn h]

end LaurentPolynomial.SpanDegreeSanity

namespace LaurentPolynomial

open SpanDegreeSanity

section General

variable {R : Type*} [Semiring R]

/-- As printed (pdf p. 11), over every semiring the degree of the zero polynomial is `⊥`, the
print's `−∞`. Catches: no case at `0` (the coerced span alone gives `0`); the branches exchanged.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_zero : spanDegree (0 : R[T;T⁻¹]) = ⊥ := by
  unfold spanDegree
  exact if_pos rfl

/-- Over every semiring, off `0` the degree is the written span
`exponentSpan`, coerced to `WithBot ℕ`.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_of_ne_zero {f : R[T;T⁻¹]} (hf : f ≠ 0) :
    spanDegree f = (exponentSpan f : WithBot ℕ) := by
  unfold spanDegree
  exact if_neg hf

/-- Over every semiring, the degree is `⊥` exactly at the zero polynomial. Catches: `⊥` also
at monomials; no case at `0`.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_eq_bot_iff {f : R[T;T⁻¹]} : spanDegree f = ⊥ ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    rw [spanDegree_of_ne_zero hf] at h
    exact WithBot.coe_ne_bot h
  · rintro rfl
    exact spanDegree_zero

end General

/-- Example: `deg(2t⁻¹ + t³) = 4` over `ℤ` (`r = −1`, `s = 3`). Catches: the highest
exponent (`3`); `absDegree` (`3`); `s − r + 1` (`5`); only exponents `≥ 0` counted (`0`).
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_C_two_mul_T_neg_one_add_T_three :
    spanDegree (C 2 * T (-1) + T 3 : ℤ[T;T⁻¹]) = 4 := by
  have h0 : (C 2 * T (-1) + T 3 : ℤ[T;T⁻¹]) = C 2 * T (-1) + C 1 * T 3 := by
    rw [map_one, one_mul]
  rw [h0, spanDegree_of_support_eq_pair (by norm_num)
    (support_C_mul_T_add_C_mul_T (by norm_num) (by norm_num) (by norm_num))]
  rfl

/-- `deg(1 − t^d) = d` over `ℤ`, for every natural number `d ≥ 1` (the
polynomial of Lemma 2.8(1), pdf p. 12). Catches: `s − r + 1` (`d + 1`).
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_one_sub_T (d : ℕ) (hd : 1 ≤ d) :
    spanDegree (1 - T (d : ℤ) : ℤ[T;T⁻¹]) = d := by
  have h0 : (1 - T (d : ℤ) : ℤ[T;T⁻¹]) = C 1 * T 0 + C (-1) * T (d : ℤ) := by
    rw [map_one, one_mul, T_zero, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  rw [h0, spanDegree_of_support_eq_pair (by omega)
    (support_C_mul_T_add_C_mul_T (by omega) one_ne_zero (by norm_num)), sub_zero,
    Int.toNat_natCast]

/-- `deg(t⁵) = 0` over `ℤ`, not `5` and not `⊥`. Catches: the highest
exponent and `absDegree` (`5`); `s − r + 1` (`1`); `⊥` also at monomials.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_T_five : spanDegree (T 5 : ℤ[T;T⁻¹]) = 0 := by
  have h : (T 5 : ℤ[T;T⁻¹]).coeff.support = {5, 5} := by
    show (Finsupp.single (5 : ℤ) (1 : ℤ)).support = {5, 5}
    rw [Finsupp.support_single _ one_ne_zero]
    decide
  rw [spanDegree_of_support_eq_pair le_rfl h]
  rfl

/-- Unit invariance at a model (the print's well-definedness up to `r t^i`, pdf p. 11):
multiplying `2t⁻¹ + t³` by the unit `−t²` leaves the degree `4`; the product is `−2t − t⁵`.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_neg_T_two_mul_C_two_mul_T_neg_one_add_T_three :
    spanDegree (-(T 2) * (C 2 * T (-1) + T 3) : ℤ[T;T⁻¹]) = 4 := by
  have h1 : (T 1 : ℤ[T;T⁻¹]) = T 2 * T (-1) := by
    rw [← T_add]
    norm_num
  have h5 : (T 5 : ℤ[T;T⁻¹]) = T 2 * T 3 := by
    rw [← T_add]
    norm_num
  have h0 : (-(T 2) * (C 2 * T (-1) + T 3) : ℤ[T;T⁻¹]) = C (-2) * T 1 + C (-1) * T 5 := by
    rw [h1, h5, map_neg, map_neg, map_one]
    ring
  rw [h0, spanDegree_of_support_eq_pair (by norm_num)
    (support_C_mul_T_add_C_mul_T (by norm_num) (by norm_num) (by norm_num))]
  rfl

/-- Over `ℤ/4`, outside the print's regime, `deg(2 + 2t) = 1`; both coefficients are the
zero divisor `2`. Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_C_two_add_C_two_mul_T_one_zmod_four :
    spanDegree (C 2 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) = 1 := by
  have h0 : (C 2 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) = C 2 * T 0 + C 2 * T 1 := by
    rw [T_zero, mul_one]
  rw [h0, spanDegree_of_support_eq_pair (by norm_num)
    (support_C_mul_T_add_C_mul_T (by norm_num) (by decide) (by decide))]
  rfl

/-- Over `ℤ/4`, `(2 + 2t)² = 4 (1 + t)² = 0`, so its degree is `⊥`.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_C_two_add_C_two_mul_T_one_sq_zmod_four :
    spanDegree ((C 2 + C 2 * T 1) * (C 2 + C 2 * T 1) : (ZMod 4)[T;T⁻¹]) = ⊥ := by
  have h22 : (C 2 * C 2 : (ZMod 4)[T;T⁻¹]) = 0 := by
    rw [← map_mul, show (2 * 2 : ZMod 4) = 0 by decide, map_zero]
  have h0 : ((C 2 + C 2 * T 1) * (C 2 + C 2 * T 1) : (ZMod 4)[T;T⁻¹]) =
      C 2 * C 2 * ((1 + T 1) * (1 + T 1)) := by
    ring
  rw [h0, h22, zero_mul]
  exact spanDegree_zero

/-- Over `ℤ/4` the degree of a product is not the sum of the degrees
(`⊥ ≠ 1 + 1`); statements that use the degree carry the print's ring.
Catalogue: qt-def-span-degree-of-a-laurent-polynomial. -/
theorem spanDegree_mul_ne_add_zmod_four :
    spanDegree ((C 2 + C 2 * T 1) * (C 2 + C 2 * T 1) : (ZMod 4)[T;T⁻¹]) ≠
      spanDegree (C 2 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) +
        spanDegree (C 2 + C 2 * T 1 : (ZMod 4)[T;T⁻¹]) := by
  rw [spanDegree_C_two_add_C_two_mul_T_one_sq_zmod_four,
    spanDegree_C_two_add_C_two_mul_T_one_zmod_four]
  decide

end LaurentPolynomial
