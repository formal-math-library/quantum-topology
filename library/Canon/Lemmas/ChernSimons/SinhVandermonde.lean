/-
The Weyl denominator of the unitary group as a product of hyperbolic sines.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Weyl denominator of the unitary group

For the centred exponents `a k = k - (N - 1) / 2`, the half sum of the positive roots of `U(N)`,
the alternant `det (exp (a k * u i))` is the product of `2 sinh ((u j - u i) / 2)` over `i < j`.

* `SinhGaussian.det_exp_centred_eq_prod`: this identity.
* `SinhGaussian.sum_centred_sq`: the squared length `N (N ^ 2 - 1) / 12` of the half sum.
-/

open Complex Finset Matrix

namespace SinhGaussian

variable {N : ℕ}

/-- The centred exponent `k - (N - 1) / 2`: a coordinate of the half sum of the positive roots
of `U(N)`, in increasing order. -/
noncomputable def centred (k : Fin N) : ℂ :=
  (k : ℂ) - ((N : ℂ) - 1) / 2

/-- Each index lies in `N - 1` ordered pairs, so the sum of `f i + f j` over the pairs `i < j` is
`N - 1` times the sum of `f`. -/
theorem sum_pairs_add (f : Fin N → ℂ) :
    ∑ i, ∑ j ∈ Ioi i, (f i + f j) = ((N : ℂ) - 1) * ∑ i, f i := by
  have h : ∑ i, ∑ j ∈ Ioi i, f j = ∑ j : Fin N, ((j : ℕ) : ℂ) * f j := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun j => Iio j) (by simp)]
    simp [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, h]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.isLt
  rw [Fin.card_Ioi, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Twice the hyperbolic sine of half a difference, through exponentials. -/
theorem exp_sub_exp_eq (x y : ℂ) :
    exp y - exp x = exp ((x + y) / 2) * (2 * sinh ((y - x) / 2)) := by
  rw [two_sinh, mul_sub, ← exp_add, ← exp_add]
  congr 2 <;> ring

/-- **The Weyl denominator of `U(N)`.** The alternant of the centred exponents is the product of
`2 sinh ((u j - u i) / 2)` over `i < j`. -/
theorem det_exp_centred_eq_prod (u : Fin N → ℂ) :
    (Matrix.of fun i k => exp (centred k * u i)).det =
      ∏ i, ∏ j ∈ Ioi i, 2 * sinh ((u j - u i) / 2) := by
  have h : (Matrix.of fun i k => exp (centred k * u i)) =
      Matrix.of fun i k => exp (-((N : ℂ) - 1) / 2 * u i) *
        vandermonde (fun i => exp (u i)) i k := by
    ext i k
    simp only [of_apply, vandermonde_apply, centred, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [h, det_mul_column, det_vandermonde, ← exp_sum, ← Finset.mul_sum]
  simp only [exp_sub_exp_eq, Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_div]
  rw [sum_pairs_add, ← mul_assoc, ← exp_add, show -((N : ℂ) - 1) / 2 * ∑ i, u i +
    ((N : ℂ) - 1) * (∑ i, u i) / 2 = 0 by ring, exp_zero, one_mul]

/-- The sum of the first `n` natural numbers, and of their squares. -/
theorem sum_range_pow (n : ℕ) :
    ∑ k ∈ range n, (k : ℂ) = (n : ℂ) * ((n : ℂ) - 1) / 2 ∧
      ∑ k ∈ range n, (k : ℂ) ^ 2 = (n : ℂ) * ((n : ℂ) - 1) * (2 * (n : ℂ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
    constructor <;> push_cast <;> ring

/-- The centred exponents add up to `0`. -/
theorem sum_centred : ∑ k : Fin N, centred k = 0 := by
  simp only [centred, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => (k : ℂ)),
    (sum_range_pow N).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The squared length of the half sum of the positive roots of `U(N)`. -/
theorem sum_centred_sq :
    ∑ k : Fin N, centred k ^ 2 = (N : ℂ) * ((N : ℂ) ^ 2 - 1) / 12 := by
  simp only [centred, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (k : ℂ)),
    Fin.sum_univ_eq_sum_range (fun k => (k : ℂ) ^ 2), (sum_range_pow N).1, (sum_range_pow N).2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SinhGaussian
