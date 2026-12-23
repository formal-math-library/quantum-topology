/-
The tetrahedron index as the coefficients of an infinite product.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Summation

/-!
# The product formula of the tetrahedron index

For a fugacity `ζ` of the electric charge, the series `∑ e, I_Δ(m, e) ζ ^ e` is the product over
`r ≥ 0` of `(1 - q ^ (r + 1 - m / 2) ζ⁻¹) / (1 - q ^ (r - m / 2) ζ)`.  It lives in the Laurent
series in `t = q ^ (1 / 2)` over the Laurent series in `ζ`, and the product converges coefficient
by coefficient; no other series is equal to this product.
-/

noncomputable section

open HahnSeries Finset Filter ThreeDIndex

namespace Checks.TetrahedronProduct

/-- The monomial `t ^ a ζ ^ b`. -/
def monomial (a b : ℤ) : LaurentSeries (LaurentSeries ℤ) :=
  single a (single b 1)

/-- Multiplying by a monomial shifts the coefficients. -/
theorem coeff_monomial_mul (a b d e : ℤ) (x : LaurentSeries (LaurentSeries ℤ)) :
    ((monomial a b * x).coeff d).coeff e = (x.coeff (d - a)).coeff (e - b) := by
  rw [monomial, coeff_single_mul, coeff_single_mul, one_mul]

/-- The coefficient of `t ^ d` in `∑ e, I_Δ(m, e) ζ ^ e`. -/
def degreePart (m d : ℤ) : LaurentSeries ℤ :=
  ofSuppBddBelow (fun e => (tetrahedronIndex m e).coeff d) ⟨-(|d| + degreeBound m), fun e he => by
    by_contra h
    refine he (coeff_tetrahedronIndex_eq_zero (lt_max_of_lt_right ?_))
    have h₁ := le_abs_self d
    have h₂ : 0 ≤ |d| := abs_nonneg d
    have h₃ : 0 ≤ degreeBound m := sq_nonneg _
    omega⟩

/-- The generating function `∑ e, I_Δ(m, e) ζ ^ e`. -/
def fugacityIndex (m : ℤ) : LaurentSeries (LaurentSeries ℤ) :=
  ofSuppBddBelow (degreePart m) ⟨0, fun d hd => by
    by_contra h
    refine hd (HahnSeries.ext (funext fun e => ?_))
    exact coeff_tetrahedronIndex_eq_zero (lt_max_of_lt_left (not_le.mp h))⟩

/-- The coefficient of `t ^ d ζ ^ e` in the generating function is that of `t ^ d` in
`I_Δ(m, e)`. -/
theorem coeff_fugacityIndex (m d e : ℤ) :
    ((fugacityIndex m).coeff d).coeff e = (tetrahedronIndex m e).coeff d :=
  rfl

/-- Lowering the magnetic charge by `2` removes the first factors of the product. -/
theorem fugacityIndex_mul (m : ℤ) :
    fugacityIndex m * (1 - monomial (-m) 1) =
      (1 - monomial (2 - m) (-1)) * fugacityIndex (m - 2) := by
  refine HahnSeries.ext (funext fun d => HahnSeries.ext (funext fun e => ?_))
  have h₁ := congrArg (fun x => x.coeff d) (tetrahedronIndex_recursion' m e)
  have h₂ := congrArg (fun x => x.coeff d) (tetrahedronIndex_recursion (m - 2) e)
  simp only [coeff_add, coeff_varPow_mul, show m - 2 + 1 = m - 1 by ring] at h₁ h₂
  rw [mul_comm, sub_mul, sub_mul, one_mul, one_mul]
  simp only [coeff_sub, coeff_monomial_mul, coeff_fugacityIndex]
  rw [show e - -1 = e + 1 by ring, show d - (2 - m) = d - -(m - 2) by ring]
  linarith

/-- The first `N` factors of the denominator. -/
def denominator (m : ℤ) (N : ℕ) : LaurentSeries (LaurentSeries ℤ) :=
  ∏ r ∈ range N, (1 - monomial (2 * r - m) 1)

/-- The first `N` factors of the numerator. -/
def numerator (m : ℤ) (N : ℕ) : LaurentSeries (LaurentSeries ℤ) :=
  ∏ r ∈ range N, (1 - monomial (2 * r + 2 - m) (-1))

/-- Times the first `N` factors of the denominator, the generating function is that of the charge
`m - 2 N` times the first `N` factors of the numerator. -/
theorem fugacityIndex_mul_denominator (m : ℤ) (N : ℕ) :
    fugacityIndex m * denominator m N = numerator m N * fugacityIndex (m - 2 * N) := by
  induction N with
  | zero => simp [denominator, numerator]
  | succ N ih =>
    have h := fugacityIndex_mul (m - 2 * N)
    rw [denominator, numerator, prod_range_succ, prod_range_succ, ← denominator, ← numerator,
      ← mul_assoc, ih, mul_assoc, mul_assoc]
    rw [show -(m - 2 * (N : ℤ)) = 2 * N - m by ring,
      show 2 - (m - 2 * (N : ℤ)) = 2 * N + 2 - m by ring,
      show m - 2 * (N : ℤ) - 2 = m - 2 * ((N + 1 : ℕ) : ℤ) by push_cast; ring] at h
    rw [h]

/-- A product vanishes below the sum of the bounds of its factors. -/
theorem coeff_mul_of_lt {R : Type*} [Semiring R] {x y : LaurentSeries R} {a b d : ℤ}
    (hx : ∀ k < a, x.coeff k = 0) (hy : ∀ k < b, y.coeff k = 0) (hd : d < a + b) :
    (x * y).coeff d = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun p hp => ?_
  have hp' := (mem_antidiagonal.mp hp).2.2
  rcases lt_or_ge p.1 a with h | h
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

/-- For `m ≤ 0` only the summand `n = 0`, `e = 0` has coefficients below degree `-m`. -/
theorem coeff_term_of_lt {m e d : ℤ} {n : ℕ} (hm : m ≤ 0) (hd : d < -m)
    (h : n ≠ 0 ∨ e ≠ 0) : (term m e n).coeff d = 0 := by
  by_cases hn : 0 ≤ n + e
  · refine coeff_term_eq_zero (hd.trans_le ?_)
    have h₁ : 1 ≤ 2 * (n : ℤ) + e := by omega
    have h₂ : 0 ≤ (n : ℤ) * (n + 1) := by positivity
    rw [exponent]
    nlinarith
  · rw [term, if_neg hn, coeff_zero]

/-- For a very negative magnetic charge the generating function is close to `1`. -/
theorem coeff_fugacityIndex_sub_one {m d : ℤ} (hm : m ≤ 0) (hd : d < -m) :
    (fugacityIndex m - 1).coeff d = 0 := by
  refine HahnSeries.ext (funext fun e => ?_)
  rw [coeff_sub, coeff_sub, coeff_fugacityIndex,
    coeff_tetrahedronIndex_eq_sum (N := (d + m ^ 2 + e * m).toNat + 1) (by omega),
    sum_range_succ', sum_eq_zero fun n _ => coeff_term_of_lt hm hd (.inl n.succ_ne_zero), zero_add]
  rcases eq_or_ne e 0 with rfl | he
  · have h : term m 0 0 = 1 := by
      simp [term, exponent, invPochhammer_zero]
    rw [h, coeff_one, coeff_one]
    split_ifs <;> simp
  · rw [coeff_term_of_lt hm hd (.inr he), coeff_one]
    split_ifs <;> simp [coeff_one, he]

/-- The numerators vanish below one degree. -/
theorem coeff_numerator_of_lt (m : ℤ) (N : ℕ) :
    ∀ d < -(min N m.toNat * m.toNat : ℤ), (numerator m N).coeff d = 0 := by
  induction N with
  | zero =>
    intro d hd
    rw [numerator, range_zero, prod_empty, coeff_one, if_neg]
    simp at hd
    omega
  | succ N ih =>
    intro d hd
    rw [numerator, prod_range_succ, ← numerator]
    rcases lt_or_ge N m.toNat with h | h
    · refine coeff_mul_of_lt (b := -m.toNat) ih (fun k hk => ?_) (hd.trans_le ?_)
      · rw [coeff_sub, coeff_one, if_neg (by omega), monomial, coeff_single_of_ne (by omega),
          sub_zero]
      · rw [min_eq_left (by omega), min_eq_left (by omega)]
        push_cast
        linarith
    · refine coeff_mul_of_lt (b := 0) ih (fun k hk => ?_) (hd.trans_le ?_)
      · rw [coeff_sub, coeff_one, if_neg (by omega), monomial, coeff_single_of_ne (by omega),
          sub_zero]
      · rw [min_eq_right (by omega), min_eq_right (by omega), add_zero]

/-- **The product formula.** -/
theorem eventually_coeff_fugacityIndex_mul (m d : ℤ) :
    ∀ᶠ N in atTop, (fugacityIndex m * denominator m N).coeff d = (numerator m N).coeff d := by
  filter_upwards [eventually_ge_atTop (m.toNat + (d + m.toNat * m.toNat + m).toNat + 1)] with N hN
  have h : fugacityIndex m * denominator m N =
      numerator m N * (fugacityIndex (m - 2 * N) - 1) + numerator m N := by
    rw [fugacityIndex_mul_denominator, mul_sub, mul_one, sub_add_cancel]
  rw [h, coeff_add, add_eq_right]
  refine coeff_mul_of_lt (coeff_numerator_of_lt m N)
    (fun k hk => coeff_fugacityIndex_sub_one (by omega) hk) ?_
  rw [min_eq_right (by omega)]
  omega

/-- The denominators are nonzero. -/
theorem denominator_ne_zero (m : ℤ) (N : ℕ) : denominator m N ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun r _ h => ?_
  have h₀ := congrArg (fun x => (x.coeff 0).coeff 0) h
  simp only [coeff_sub, coeff_one, monomial, coeff_zero] at h₀
  rcases eq_or_ne (2 * (r : ℤ) - m) 0 with hr | hr
  · simp [hr] at h₀
  · simp [coeff_single_of_ne hr.symm] at h₀

/-- The later factors of the denominator do not change the lowest coefficient. -/
theorem coeff_prod_sub_one {m : ℤ} {N₀ : ℕ} (h : m < 2 * N₀) (N : ℕ) :
    ∀ d < 1, (∏ r ∈ Ico N₀ N, (1 - monomial (2 * r - m) 1) - 1).coeff d = 0 := by
  refine prod_induction _ (fun x : LaurentSeries (LaurentSeries ℤ) => ∀ d < 1, (x - 1).coeff d = 0)
    (fun x y hx hy d hd => ?_) (fun d _ => by rw [sub_self, coeff_zero]) fun r hr d hd => ?_
  · rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by ring, coeff_add, coeff_add,
      coeff_mul_of_lt hx hy (by omega), hx d hd, hy d hd, add_zero, add_zero]
  · have := (mem_Ico.mp hr).1
    rw [show ∀ y : LaurentSeries (LaurentSeries ℤ), 1 - y - 1 = -y by intro y; ring, coeff_neg,
      monomial, coeff_single_of_ne (by omega), neg_zero]

/-- The product determines the generating function. -/
theorem eq_fugacityIndex_iff {m : ℤ} {x : LaurentSeries (LaurentSeries ℤ)} :
    x = fugacityIndex m ↔
      ∀ d, ∀ᶠ N in atTop, (x * denominator m N).coeff d = (numerator m N).coeff d := by
  refine ⟨fun h => h ▸ eventually_coeff_fugacityIndex_mul m, fun h => ?_⟩
  by_contra hx
  set z := (x - fugacityIndex m) * denominator m (m.toNat + 1) with hz
  have hz₀ : z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx) (denominator_ne_zero _ _)
  obtain ⟨N, h₁, h₂, h₃⟩ := ((h z.order).and ((eventually_coeff_fugacityIndex_mul m z.order).and
    (eventually_ge_atTop (m.toNat + 1)))).exists
  refine coeff_order_eq_zero.not.mpr hz₀ ?_
  have h₄ : (x - fugacityIndex m) * denominator m N =
      z * (∏ r ∈ Ico (m.toNat + 1) N, (1 - monomial (2 * r - m) 1) - 1) + z := by
    rw [denominator, ← prod_range_mul_prod_Ico _ h₃, ← denominator, ← mul_assoc, ← hz]
    ring
  have h₅ := congrArg (fun y => y.coeff z.order) h₄
  simp only [sub_mul, coeff_sub, h₁, h₂, sub_self, coeff_add] at h₅
  rw [coeff_mul_of_lt (a := z.order) (b := 1) (fun k hk => coeff_eq_zero_of_lt_order hk)
    (coeff_prod_sub_one (by omega) N) (by omega), zero_add] at h₅
  exact h₅.symm

end Checks.TetrahedronProduct

end
