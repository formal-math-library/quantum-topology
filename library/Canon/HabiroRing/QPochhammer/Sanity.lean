/-
Tests for the polynomials `(q)_n`.
-/
import Canon.HabiroRing.QPochhammer
import Canon.Lemmas.HabiroRing.QPochhammer
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for `HabiroRingB.qPochhammer`

Values for small `n`, the recursion, degree and extreme coefficients, the zeros at roots of
unity, divisibility by `(q)_m` and by powers of `q - ζ`, and the factorisation into cyclotomic
polynomials.
-/

namespace HabiroRingB

open Polynomial

/-- `(q)_0 = 1`. -/
theorem qPochhammer_zero_eq_one : qPochhammer 0 = 1 := by
  unfold qPochhammer
  simp

/-- `(q)_1 = 1 - q`. -/
theorem qPochhammer_one_eq : qPochhammer 1 = 1 - X := by
  unfold qPochhammer
  simp

/-- `(q)_2 = (1 - q)(1 - q²)`. -/
theorem qPochhammer_two_eq : qPochhammer 2 = (1 - X) * (1 - X ^ 2) := by
  unfold qPochhammer
  simp [Finset.prod_range_succ]

/-- `(q)_3 = 1 - q - q² + q⁴ + q⁵ - q⁶`. -/
theorem qPochhammer_three_eq :
    qPochhammer 3 = 1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by
  unfold qPochhammer
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  ring

/-- The recursion `(q)_{n+1} = (q)_n (1 - q^{n+1})`. -/
theorem qPochhammer_succ_eq (n : ℕ) :
    qPochhammer (n + 1) = qPochhammer n * (1 - X ^ (n + 1)) := by
  unfold qPochhammer
  simp [Finset.prod_range_succ]

/-- `(q)_n = (-1)^n (q - 1)(q² - 1)⋯(qⁿ - 1)`, the product being Habiro's `{n}_q!`. -/
theorem qPochhammer_eq_neg_one_pow_mul (n : ℕ) :
    qPochhammer n = (-1) ^ n * ∏ i ∈ Finset.range n, ((X : ℤ[X]) ^ (i + 1) - 1) := by
  induction n with
  | zero => unfold qPochhammer; simp
  | succ n ih =>
    rw [qPochhammer_succ_eq, ih, Finset.prod_range_succ]
    ring

/-- The value of `(q)_n` at `q = 0` is `1`. -/
theorem eval_zero_qPochhammer (n : ℕ) : (qPochhammer n).eval 0 = 1 := by
  unfold qPochhammer
  simp [eval_prod]

/-- The constant coefficient of `(q)_n` is `1`. -/
theorem coeff_zero_qPochhammer (n : ℕ) : (qPochhammer n).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_qPochhammer]

/-- `(q)_n` is not the zero polynomial. -/
theorem qPochhammer_ne_zero (n : ℕ) : qPochhammer n ≠ 0 := by
  intro h
  have := coeff_zero_qPochhammer n
  rw [h] at this
  simp at this

/-- The value of `(q)_2` at `q = 2` is `3`. -/
theorem eval_two_qPochhammer_two : (qPochhammer 2).eval 2 = 3 := by
  unfold qPochhammer
  simp [Finset.prod_range_succ]

/-- The value of `(q)_1` at `q = -1` is `2`: a root of unity of order `2` is no zero of `(q)_1`. -/
theorem eval_neg_one_qPochhammer_one : (qPochhammer 1).eval (-1) = 2 := by
  unfold qPochhammer
  simp

/-- `(q)_2` vanishes at `q = -1`. -/
theorem eval_neg_one_qPochhammer_two : (qPochhammer 2).eval (-1) = 0 := by
  unfold qPochhammer
  simp [Finset.prod_range_succ]

/-- `(q)_n` vanishes at every `ζ` with `ζ ^ r = 1` for some `1 ≤ r ≤ n`, in any commutative
ring: the evaluation at a root of unity of order at most `n` kills `(q)_n`. -/
theorem aeval_qPochhammer_of_pow_eq_one {A : Type*} [CommRing A] {ζ : A} {r n : ℕ} (hr : 0 < r)
    (hrn : r ≤ n) (hζ : ζ ^ r = 1) : aeval ζ (qPochhammer n) = 0 := by
  unfold qPochhammer
  rw [map_prod]
  refine Finset.prod_eq_zero (i := r - 1) (Finset.mem_range.mpr (by omega)) ?_
  have : r - 1 + 1 = r := by omega
  simp [this, hζ]

/-- `(q)_m` divides `(q)_n` for `m ≤ n`. -/
theorem qPochhammer_dvd_of_le {m n : ℕ} (h : m ≤ n) : qPochhammer m ∣ qPochhammer n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr h)

/-- `(q - 1)^n` divides `(q)_n`. -/
theorem X_sub_one_pow_dvd_qPochhammer_self (n : ℕ) : ((X : ℤ[X]) - 1) ^ n ∣ qPochhammer n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ_eq, pow_succ]
    refine mul_dvd_mul ih ?_
    have h : ((X : ℤ[X]) - 1) ∣ X ^ (n + 1) - 1 := by
      simpa using sub_dvd_pow_sub_pow (X : ℤ[X]) 1 (n + 1)
    simpa using (dvd_neg.mpr h)

/-- The degree of `(q)_n` is `n(n+1)/2`. -/
theorem natDegree_qPochhammer (n : ℕ) : (qPochhammer n).natDegree = n * (n + 1) / 2 := by
  have key : ∀ i : ℕ, ((1 : ℤ[X]) - X ^ (i + 1)).natDegree = i + 1 := fun i => by
    rw [← natDegree_neg, neg_sub]
    exact natDegree_X_pow_sub_C (R := ℤ) (n := i + 1) (r := 1)
  have hne : ∀ i ∈ Finset.range n, (1 : ℤ[X]) - X ^ (i + 1) ≠ 0 := fun i _ h => by
    have := key i
    rw [h] at this
    simp at this
  unfold qPochhammer
  rw [natDegree_prod _ _ hne]
  simp only [key]
  have h2 : (∑ x ∈ Finset.range n, (x + 1)) * 2 = n * (n + 1) := by
    have := Finset.sum_range_id_mul_two (n + 1)
    rw [Finset.sum_range_succ'] at this
    simpa [mul_comm] using this
  omega

/-- Over a commutative ring `A`, `(q)_n` is divisible by `(q - ζ)^i` for an element `ζ` of
finite multiplicative order, as soon as `n ≥ i * ord(ζ)`. -/
theorem X_sub_C_pow_dvd_map_qPochhammer_of_le {A : Type*} [CommRing A] {ζ : A}
    (hζ : IsOfFinOrder ζ) {i n : ℕ} (h : i * orderOf ζ ≤ n) :
    (X - C ζ) ^ i ∣ (qPochhammer n).map (Int.castRingHom A) :=
  X_sub_C_pow_dvd_map_qPochhammer (orderOf_pos_iff.mpr hζ) (pow_orderOf_eq_one ζ) h

/-- `(q - 1)^2` does not divide `(q)_1 = 1 - q`. -/
theorem not_X_sub_one_sq_dvd_qPochhammer_one : ¬ ((X : ℤ[X]) - 1) ^ 2 ∣ qPochhammer 1 := by
  intro h
  have h1 := natDegree_le_of_dvd h (qPochhammer_ne_zero 1)
  rw [natDegree_qPochhammer] at h1
  have h2 : (((X : ℤ[X]) - 1) ^ 2).natDegree = 2 := by
    rw [natDegree_pow, show ((X : ℤ[X]) - 1) = X - C 1 by simp, natDegree_X_sub_C]
  omega

/-- The leading coefficient of `(q)_n` is `(-1)^n`. -/
theorem leadingCoeff_qPochhammer (n : ℕ) : (qPochhammer n).leadingCoeff = (-1) ^ n := by
  rw [qPochhammer_eq_neg_one_pow_mul, leadingCoeff_mul, leadingCoeff_prod]
  have : ∀ i : ℕ, ((X : ℤ[X]) ^ (i + 1) - 1).leadingCoeff = 1 := fun i =>
    (monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero i)).leadingCoeff
  simp [this]

/-- `(q)_n` is, up to the sign `(-1)^n`, the product over `1 ≤ i ≤ n` and over the divisors
`d` of `i` of the cyclotomic polynomials `Φ_d`. -/
theorem qPochhammer_eq_prod_cyclotomic (n : ℕ) :
    qPochhammer n =
      (-1) ^ n * ∏ i ∈ Finset.range n, ∏ d ∈ (i + 1).divisors, cyclotomic d ℤ := by
  rw [qPochhammer_eq_neg_one_pow_mul]
  congr 1
  exact Finset.prod_congr rfl fun i _ =>
    (prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos i) ℤ).symm

end HabiroRingB
