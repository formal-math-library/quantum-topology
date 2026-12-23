import Canon.Algebra.Polynomial.LaurentDegree
import Mathlib.Tactic.NormNum

noncomputable section

namespace LaurentPolynomial

open scoped LaurentPolynomial

lemma LaurentDegreeSanity.support_T_add_T {m n : ℤ} (h : m ≠ n) :
    (T m + T n : ℤ[T;T⁻¹]).coeff.support = {m, n} := by
  classical
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.support_single_add_single h one_ne_zero one_ne_zero

/-- `deg(A² + A⁻²) = 2`. -/
theorem absDegree_T_two_add_T_neg_two : absDegree (T 2 + T (-2) : ℤ[T;T⁻¹]) = 2 := by
  rw [absDegree, LaurentPolynomial.LaurentDegreeSanity.support_T_add_T (by decide)]
  decide

/-- `deg 1 = 0`. -/
theorem absDegree_one : absDegree (1 : ℤ[T;T⁻¹]) = 0 := by
  rw [absDegree, ← T_zero]
  show (Finsupp.single (0 : ℤ) (1 : ℤ)).support.sup Int.natAbs = 0
  rw [Finsupp.support_single _ one_ne_zero]
  rfl

/-- `deg(A⁻³ + A) = 3`: the degree sees the bottom exponent, not only the top one. -/
theorem absDegree_T_neg_three_add_T_one : absDegree (T (-3) + T 1 : ℤ[T;T⁻¹]) = 3 := by
  rw [absDegree, LaurentPolynomial.LaurentDegreeSanity.support_T_add_T (by decide)]
  decide

/-- The value `span(t² + t⁻²) = 4`. -/
theorem exponentSpan_T_two_add_T_neg_two : exponentSpan (T 2 + T (-2) : ℤ[T;T⁻¹]) = 4 := by
  rw [exponentSpan, LaurentPolynomial.LaurentDegreeSanity.support_T_add_T (by decide)]
  decide

/-- A monomial `t⁵` has span `0`. -/
theorem exponentSpan_T_five : exponentSpan (T 5 : ℤ[T;T⁻¹]) = 0 := by
  show (Finsupp.single (5 : ℤ) (1 : ℤ)).support.sup
    (fun i => (Finsupp.single (5 : ℤ) (1 : ℤ)).support.sup fun j => (i - j).toNat) = 0
  rw [Finsupp.support_single _ one_ne_zero]
  rfl

/-- A nonzero Laurent polynomial has a nonempty support. -/
theorem LaurentDegreeSanity.coeff_support_nonempty {R : Type*} [Semiring R] {P : R[T;T⁻¹]}
    (hP : P ≠ 0) : P.coeff.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hP)

/-- For `P ≠ 0` the span is the top exponent minus the bottom one, the printed formula
`max {d | c_d ≠ 0} - min {d | c_d ≠ 0}`. -/
theorem exponentSpan_eq_max'_sub_min' {R : Type*} [Semiring R] (P : R[T;T⁻¹]) (hP : P ≠ 0) :
    (exponentSpan P : ℤ) =
      P.coeff.support.max' (LaurentPolynomial.LaurentDegreeSanity.coeff_support_nonempty hP) -
        P.coeff.support.min' (LaurentPolynomial.LaurentDegreeSanity.coeff_support_nonempty hP) := by
  have hne := LaurentPolynomial.LaurentDegreeSanity.coeff_support_nonempty hP
  have key : exponentSpan P =
      (P.coeff.support.max' hne - P.coeff.support.min' hne).toNat := by
    apply le_antisymm
    · refine Finset.sup_le fun i hi => Finset.sup_le fun j hj => Int.toNat_le_toNat ?_
      have h1 : i ≤ P.coeff.support.max' hne := Finset.le_max' _ i hi
      have h2 : P.coeff.support.min' hne ≤ j := Finset.min'_le _ j hj
      omega
    · exact Finset.le_sup_of_le (Finset.max'_mem _ hne)
        (Finset.le_sup_of_le (Finset.min'_mem _ hne) le_rfl)
  have h3 : P.coeff.support.min' hne ≤ P.coeff.support.max' hne :=
    Finset.min'_le _ _ (Finset.max'_mem _ hne)
  rw [key, Int.toNat_of_nonneg (sub_nonneg.mpr h3)]

/-- `span(t⁻³ + t) = 4`, inside the printed domain: top `1` minus bottom `-3`. -/
theorem exponentSpan_T_neg_three_add_T_one : exponentSpan (T (-3) + T 1 : ℤ[T;T⁻¹]) = 4 := by
  rw [exponentSpan, LaurentPolynomial.LaurentDegreeSanity.support_T_add_T (by decide)]
  decide

/-- At the edge of the printed domain: the zero polynomial has span `0`. -/
theorem exponentSpan_zero : exponentSpan (0 : ℤ[T;T⁻¹]) = 0 := by
  rw [exponentSpan, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.sup_empty]
  rfl

/-- The value at `0` collides with the span of a monomial: `span 0 = span t⁵`. -/
theorem exponentSpan_zero_eq_exponentSpan_T_five :
    exponentSpan (0 : ℤ[T;T⁻¹]) = exponentSpan (T 5 : ℤ[T;T⁻¹]) := by
  rw [exponentSpan_zero, exponentSpan_T_five]

/-- Additivity under products needs `P ≠ 0`: with `P = 0` and `Q = t² + t⁻²` the span of the
product is strictly smaller than the sum of the spans (`0 < 4`). -/
theorem exponentSpan_zero_mul_lt :
    exponentSpan ((0 : ℤ[T;T⁻¹]) * (T 2 + T (-2))) <
      exponentSpan (0 : ℤ[T;T⁻¹]) + exponentSpan (T 2 + T (-2) : ℤ[T;T⁻¹]) := by
  rw [zero_mul, exponentSpan_zero, exponentSpan_T_two_add_T_neg_two]
  decide

end LaurentPolynomial
