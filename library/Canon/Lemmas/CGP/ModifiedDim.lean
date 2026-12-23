/-
The product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` at `q = e^{iπ/r}`.
-/
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.CGP.Scalars
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The product formula of the modified dimension

With `q = e^{iπ/r}` and `{x} = q ^ x - q ^ (-x)`, this file evaluates the product

`(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}`,

which is the modified dimension `d(α)` of the module `V_α` of the unrolled quantum group of
`sl(2)`: it equals `(-1) ^ (r - 1) r {α} / {r α}` when `α` is not an integer, it is a sign at the
multiples of `r`, and it is even and periodic up to sign in `α`.  The lemmas are stated for the
product itself, so that they serve both the tests of the definition and the proofs that use it.

The evaluation rests on the factorisation `1 - z ^ r = ∏_{m < r} (1 - q ^ (2 m) z)`, as `q ^ 2` is
a primitive `r`-th root of unity.
-/

namespace CGP

open Complex Polynomial

/-- A product over `1 ≤ j ≤ n` is a product over `k < n` of the values at `k + 1`. -/
theorem prod_Icc_one_eq_prod_range (n : ℕ) (f : ℕ → ℂ) :
    ∏ j ∈ Finset.Icc 1 n, f j = ∏ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]

/-- `q ^ 2` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_qPow_two {r : ℕ} (hr : r ≠ 0) : IsPrimitiveRoot (qPow r 2) r := by
  have h := Complex.isPrimitiveRoot_exp r hr
  have e : qPow r 2 = Complex.exp (2 * Real.pi * I / r) := by
    unfold qPow
    congr 1
    ring
  rw [e]
  exact h

/-- `1 - q ^ (2 x) = -q ^ x {x}`. -/
theorem one_sub_qPow_two_mul (r : ℕ) (x : ℂ) : 1 - qPow r (2 * x) = -(qPow r x * qBrace r x) := by
  unfold qBrace
  rw [mul_sub, QPow.mul_neg, ← QPow.add]
  rw [QPow.congr r (show x + x = 2 * x by ring)]
  ring

/-- `(∏_{k = 1}^{r - 1} -q ^ k) ∏_{k = 1}^{r - 1} {k} = r`. -/
theorem prod_neg_qPow_mul_prod_qBrace_natCast {r : ℕ} (hr : r ≠ 0) :
    (∏ k ∈ Finset.range (r - 1), -qPow r (k + 1 : ℕ)) *
      ∏ k ∈ Finset.range (r - 1), qBrace r (k + 1 : ℕ) = r := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h := (isPrimitiveRoot_qPow_two (r := n + 1) hr).prod_one_sub_pow_eq_order
  rw [← Finset.prod_mul_distrib, Nat.add_sub_cancel]
  rw [show ((n + 1 : ℕ) : ℂ) = n + 1 by push_cast; ring, ← h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← QPow.natCast_mul, neg_mul, ← one_sub_qPow_two_mul]
  congr 2
  push_cast
  ring

/-- `{α} (∏_{k = 1}^{r - 1} -q ^ k) ∏_{k = 1}^{r - 1} {α + k} = {r α}`. -/
theorem qBrace_mul_prod_neg_qPow_mul_prod_qBrace_add {r : ℕ} (hr : r ≠ 0) (α : ℂ) :
    qBrace r α * ((∏ k ∈ Finset.range (r - 1), -qPow r (k + 1 : ℕ)) *
      ∏ k ∈ Finset.range (r - 1), qBrace r (α + (k + 1 : ℕ))) = qBrace r (r * α) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h := X_pow_sub_C_eq_prod (isPrimitiveRoot_qPow_two (r := n + 1) hr) n.succ_pos
    (rfl : qPow (n + 1) (2 * α) ^ (n + 1) = qPow (n + 1) (2 * α) ^ (n + 1))
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [eval_sub, eval_pow, eval_X, eval_C, one_pow, eval_prod] at h1
  rw [Finset.prod_range_succ', pow_zero, one_mul, one_sub_qPow_two_mul, ← QPow.natCast_mul,
    QPow.congr (n + 1) (show ((n + 1 : ℕ) : ℂ) * (2 * α) = 2 * (((n + 1 : ℕ) : ℂ) * α) by ring),
    one_sub_qPow_two_mul] at h1
  have e : ∀ k ∈ Finset.range n, 1 - qPow (n + 1) 2 ^ (k + 1) * qPow (n + 1) (2 * α) =
      qPow (n + 1) α * (-qPow (n + 1) (k + 1 : ℕ) * qBrace (n + 1) (α + (k + 1 : ℕ))) := by
    intro k _
    rw [← QPow.natCast_mul, ← QPow.add,
      QPow.congr (n + 1) (show ((k + 1 : ℕ) : ℂ) * 2 + 2 * α = 2 * (α + (k + 1 : ℕ)) by ring),
      one_sub_qPow_two_mul, QPow.add]
    ring
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib] at h1
  have h2 : qPow (n + 1) (((n + 1 : ℕ) : ℂ) * α) = qPow (n + 1) α ^ n * qPow (n + 1) α := by
    rw [← pow_succ, QPow.natCast_mul]
  rw [h2] at h1
  have hq : qPow (n + 1) α ^ n * qPow (n + 1) α ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (QPow.ne_zero _ _)) (QPow.ne_zero _ _)
  rw [Nat.add_sub_cancel]
  apply mul_left_cancel₀ hq
  linear_combination h1

namespace ModifiedDim

/-- The product with the denominators in increasing order:
`(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j} =
(-1) ^ (r - 1) ∏_{k = 1}^{r - 1} {k} / ∏_{k = 1}^{r - 1} {α + k}`. -/
theorem eq_prod_range_div (r : ℕ) (α : ℂ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j) =
      (-1) ^ (r - 1) * ((∏ k ∈ Finset.range (r - 1), qBrace r (k + 1 : ℕ)) /
        ∏ k ∈ Finset.range (r - 1), qBrace r (α + (k + 1 : ℕ))) := by
  rw [Finset.prod_div_distrib, prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range]
  congr 2
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  have e : r - 1 - 1 - k + 1 = r - (k + 1) := by omega
  rw [e, Nat.cast_sub (by omega)]
  ring

/-- Replacing `α` by `α + r` multiplies the product
`(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` by `(-1) ^ (r - 1)`. -/
theorem add_cast_self {r : ℕ} (hr : r ≠ 0) (α : ℂ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r + r - j) =
      (-1) ^ (r - 1) *
        ((-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j)) := by
  rw [eq_prod_range_div, eq_prod_range_div]
  have e : ∀ k ∈ Finset.range (r - 1), qBrace r (α + r + (k + 1 : ℕ)) =
      -qBrace r (α + (k + 1 : ℕ)) := by
    intro k _
    rw [← qBrace_add_cast_self _ hr]
    congr 1
    ring
  rw [Finset.prod_congr rfl e, Finset.prod_neg, Finset.card_range]
  have h : ((-1 : ℂ) ^ (r - 1)) * (-1) ^ (r - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mul_comm ((-1 : ℂ) ^ (r - 1)) (∏ k ∈ Finset.range (r - 1), qBrace r (α + (k + 1 : ℕ))),
    ← div_div, div_eq_mul_inv _ ((-1 : ℂ) ^ (r - 1)), inv_eq_of_mul_eq_one_right h]
  ring

/-- The product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` is even in `α`. -/
theorem neg (r : ℕ) (α : ℂ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (-α + r - j) =
      (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  rw [eq_prod_range_div r α]
  rw [Finset.prod_div_distrib, prod_Icc_one_eq_prod_range, prod_Icc_one_eq_prod_range]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := qBrace_add_cast_self (-(α + (k + 1 : ℕ))) (Nat.pos_iff_ne_zero.mp hr)
  rw [show -α + (r : ℂ) - (k + 1 : ℕ) = -(α + (k + 1 : ℕ)) + r by ring, h]
  unfold qBrace
  rw [neg_neg]
  ring

/-- At `α = 0` the product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` is the sign
`(-1) ^ (r - 1)`. -/
theorem zero (r : ℕ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (0 + r - j) =
      (-1) ^ (r - 1) := by
  rw [eq_prod_range_div]
  have hne : ∏ k ∈ Finset.range (r - 1), qBrace r (k + 1 : ℕ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact QBrace.natCast_ne_zero (by omega) (by omega)
  simp only [zero_add]
  rw [div_self hne, mul_one]

/-- At `α = k r`, for a natural number `k`, the product
`(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` is the sign `(-1) ^ ((k + 1) (r - 1))`. -/
theorem natCast_mul_self {r : ℕ} (hr : r ≠ 0) (k : ℕ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (k * r + r - j) =
      (-1) ^ ((k + 1) * (r - 1)) := by
  induction k with
  | zero =>
    have h := zero r
    rw [zero_add] at h
    rw [Nat.cast_zero, zero_mul, zero_add, h, zero_add, one_mul]
  | succ k ih =>
    have h := add_cast_self hr (k * r)
    rw [ih, ← pow_add] at h
    rw [show ((k + 1 : ℕ) : ℂ) * r = k * r + r by push_cast; ring, h]
    congr 1
    ring

/-- At `α = k r`, for an integer `k`, the product
`(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}` is the sign `(-1) ^ ((|k| + 1) (r - 1))`. -/
theorem intCast_mul_self {r : ℕ} (hr : r ≠ 0) (k : ℤ) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (k * r + r - j) =
      (-1) ^ ((k.natAbs + 1) * (r - 1)) := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast, natCast_mul_self hr]
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg, Int.natAbs_neg, Int.natAbs_natCast,
      natCast_mul_self hr]

/-- At an integer `α` that is not a multiple of `r` a denominator `{α + r - j}` vanishes, so
that the product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}`, with division by zero
giving zero, is `0`. -/
theorem intCast_of_not_dvd {r : ℕ} (hr : r ≠ 0) (n : ℤ) (h : ¬ (r : ℤ) ∣ n) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (n + r - j) = 0 := by
  have hr' : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hmod : 0 < n % r := lt_of_le_of_ne (Int.emod_nonneg n hr'.ne') fun e =>
    h (Int.dvd_of_emod_eq_zero e.symm)
  have hlt : n % r < r := Int.emod_lt_of_pos n hr'
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hmod.le
  have hjmem : j ∈ Finset.Icc 1 (r - 1) := by
    rw [Finset.mem_Icc]
    omega
  rw [mul_eq_zero]
  right
  refine Finset.prod_eq_zero hjmem ?_
  have hz : qBrace r ((n : ℂ) + r - j) = 0 := by
    rw [QBrace.eq_zero_iff hr]
    refine ⟨n / r + 1, ?_⟩
    have h1 : n = r * (n / r) + j := by rw [← hj]; exact (Int.mul_ediv_add_emod n r).symm
    have h2 : (n : ℂ) = r * ((n / r : ℤ) : ℂ) + j := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1
    rw [h2]
    push_cast
    ring
  rw [hz, div_zero]

/-- For `α` not an integer the product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}`
is `(-1) ^ (r - 1) r {α} / {r α}`. -/
theorem eq_of_not_int {r : ℕ} (hr : r ≠ 0) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j) =
      (-1) ^ (r - 1) * r * qBrace r α / qBrace r (r * α) := by
  rw [eq_prod_range_div, mul_assoc, mul_div_assoc]
  congr 1
  have h1 := prod_neg_qPow_mul_prod_qBrace_natCast hr
  have h2 := qBrace_mul_prod_neg_qPow_mul_prod_qBrace_add hr α
  have hne : qBrace r (r * α) ≠ 0 := by
    rw [Ne, QBrace.eq_zero_iff hr]
    rintro ⟨n, hn⟩
    rw [mul_comm] at hn
    exact hα n (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hr) hn)
  rw [← h2] at hne ⊢
  rw [← h1]
  have hα' : qBrace r α ≠ 0 := left_ne_zero_of_mul hne
  have hP : ∏ k ∈ Finset.range (r - 1), -qPow r (k + 1 : ℕ) ≠ 0 :=
    left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have hD : ∏ k ∈ Finset.range (r - 1), qBrace r (α + (k + 1 : ℕ)) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hne)
  field_simp

/-- For `α` in `(ℂ ∖ ℤ) ∪ r ℤ` the product `(-1) ^ (r - 1) ∏_{j = 1}^{r - 1} {j} / {α + r - j}`
does not vanish. -/
theorem ne_zero {r : ℕ} (hr : r ≠ 0) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ k : ℤ, α = k * r) :
    (-1) ^ (r - 1) * ∏ j ∈ Finset.Icc 1 (r - 1), qBrace r j / qBrace r (α + r - j) ≠ 0 := by
  rcases hα with hα | ⟨k, rfl⟩
  · rw [eq_of_not_int hr hα]
    have h1 : qBrace r α ≠ 0 := by
      rw [Ne, QBrace.eq_zero_iff hr]
      rintro ⟨n, hn⟩
      exact hα (n * r) (by rw [hn]; push_cast; ring)
    have h2 : qBrace r (r * α) ≠ 0 := by
      rw [Ne, QBrace.eq_zero_iff hr]
      rintro ⟨n, hn⟩
      rw [mul_comm] at hn
      exact hα n (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hr) hn)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr hr)) h1) h2
  · rw [intCast_mul_self hr]
    exact pow_ne_zero _ (by norm_num)

end ModifiedDim

end CGP
