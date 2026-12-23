import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Products of finitely supported Laurent series with power series

Coefficient formulas for the product, in the ring of formal Laurent series, of a finitely
supported series (such as a Laurent polynomial) with a power series, and the inverse
`∑ (n + 1) t ^ n` of `(1 - t) ^ 2`. They compute the expansion of `Δ(t) / (1 - t) ^ 2` for a
Laurent polynomial `Δ`.
-/

open scoped LaurentPolynomial

namespace HahnSeries

/-- The coefficients of a power series read as a Laurent series: zero at negative exponents, and
the coefficients of the power series at the others. -/
theorem coeff_ofPowerSeries_int {R : Type*} [Semiring R] (p : PowerSeries R) (k : ℤ) :
    (ofPowerSeries ℤ R p).coeff k = if 0 ≤ k then PowerSeries.coeff k.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, Int.toNat_natCast]
  · rw [ofPowerSeries_apply]
    refine embDomain_of_notMem_range ?_
    rintro ⟨n, rfl⟩
    exact h (Int.natCast_nonneg n)

/-- A finitely supported Laurent series is the sum of its monomials. -/
theorem ofFinsupp_eq_sum_single {R : Type*} [Semiring R] (f : ℤ →₀ R) :
    (ofFinsupp f : HahnSeries ℤ R) = ∑ j ∈ f.support, single j (f j) := by
  ext k
  rw [coeff_ofFinsupp, coeff_sum]
  by_cases h : k ∈ f.support
  · rw [Finset.sum_eq_single_of_mem k h fun j _ hj => coeff_single_of_ne (Ne.symm hj),
      coeff_single_same]
  · rw [Finset.sum_eq_zero fun j hj => coeff_single_of_ne (by rintro rfl; exact h hj),
      Finsupp.notMem_support_iff.1 h]

/-- The coefficients of the product of a finitely supported Laurent series `f` with a Laurent
series `x`: the coefficient at `k` is the finite sum of the `f j * x_(k - j)`. -/
theorem coeff_ofFinsupp_mul {R : Type*} [Semiring R] (f : ℤ →₀ R) (x : HahnSeries ℤ R) (k : ℤ) :
    (ofFinsupp f * x).coeff k = f.sum fun j a => a * x.coeff (k - j) := by
  rw [ofFinsupp_eq_sum_single, Finset.sum_mul, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [show k = (k - j) + j by ring]
  exact coeff_single_mul_add

/-- The coefficients of the product of a finitely supported Laurent series `f` with a power
series `p`: the coefficient at `k` is the sum of the `f j * p_(k - j)` over the `j ≤ k`. -/
theorem coeff_ofFinsupp_mul_ofPowerSeries {R : Type*} [Semiring R] (f : ℤ →₀ R)
    (p : PowerSeries R) (k : ℤ) :
    (ofFinsupp f * ofPowerSeries ℤ R p).coeff k =
      f.sum fun j a => if j ≤ k then a * PowerSeries.coeff (k - j).toNat p else 0 := by
  rw [coeff_ofFinsupp_mul]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [coeff_ofPowerSeries_int]
  by_cases h : j ≤ k
  · rw [if_pos h, if_pos (sub_nonneg.2 h)]
  · rw [if_neg h, if_neg (by rwa [sub_nonneg]), mul_zero]

end HahnSeries

namespace PowerSeries

/-- The integral power series `∑ (n + 1) X ^ n` is the inverse of `(1 - X) ^ 2`. -/
theorem mk_succ_mul_one_sub_sq :
    (mk fun n => (n : ℤ) + 1) * (1 - X) ^ 2 = 1 := by
  have h := (invOneSubPow ℤ 2).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow] at h
  have h2 : ((invOneSubPow ℤ 2 : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      mk fun n => (n : ℤ) + 1 := by
    ext n
    simp [invOneSubPow, add_comm]
  rw [← h2]
  exact h

end PowerSeries

namespace LaurentSeries

/-- In the ring of integral formal Laurent series, `∑ (n + 1) t ^ n` is the inverse of
`(1 - t) ^ 2`. -/
theorem one_sub_single_sq_mul_mk_succ :
    (1 - HahnSeries.single 1 1 : LaurentSeries ℤ) ^ 2 *
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1) = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℤ) PowerSeries.mk_succ_mul_one_sub_sq
  rw [map_mul, map_pow, map_sub, map_one, HahnSeries.ofPowerSeries_X] at h
  rw [mul_comm]
  exact h

/-- The coefficients of `f(t) / (1 - t) ^ 2` for a finitely supported integral Laurent series
`f`: the coefficient at `k` is the sum of the `f j * (k - j + 1)` over the `j ≤ k`. -/
theorem coeff_ofFinsupp_mul_mk_succ (f : ℤ →₀ ℤ) (k : ℤ) :
    (HahnSeries.ofFinsupp f *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k =
      f.sum fun j a => if j ≤ k then a * (k - j + 1) else 0 := by
  rw [HahnSeries.coeff_ofFinsupp_mul_ofPowerSeries]
  refine Finsupp.sum_congr fun j _ => ?_
  by_cases h : j ≤ k
  · rw [if_pos h, if_pos h, PowerSeries.coeff_mk, Int.toNat_of_nonneg (sub_nonneg.2 h)]
  · rw [if_neg h, if_neg h]

/-- A Laurent series `F` with `(1 - t) ^ 2 * F = D` is the product of `D` with
`∑ (n + 1) t ^ n`. -/
theorem eq_mul_mk_succ_of_one_sub_single_sq_mul_eq {F D : LaurentSeries ℤ}
    (h : (1 - HahnSeries.single 1 1 : LaurentSeries ℤ) ^ 2 * F = D) :
    F = D * HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1) := by
  rw [← h, mul_comm _ F, mul_assoc, one_sub_single_sq_mul_mk_succ, mul_one]


/-- The coefficients of `∑ (n + 1) t ^ n` as a Laurent series: `m + 1` at `m ≥ 0`, and `0` at
negative exponents. -/
theorem coeff_mk_succ (m : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff m =
      if 0 ≤ m then m + 1 else 0 := by
  rw [HahnSeries.coeff_ofPowerSeries_int]
  by_cases h : 0 ≤ m
  · rw [if_pos h, if_pos h, PowerSeries.coeff_mk, Int.toNat_of_nonneg h]
  · rw [if_neg h, if_neg h]

/-- The product of the Laurent polynomial `1` with a Laurent series `x` has the coefficients
of `x`. -/
theorem coeff_ofFinsupp_coeff_one_mul (x : LaurentSeries ℤ) (k : ℤ) :
    (HahnSeries.ofFinsupp (1 : ℤ[T;T⁻¹]).coeff * x).coeff k = x.coeff k := by
  rw [HahnSeries.coeff_ofFinsupp_mul, show (1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 from rfl,
    LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
    one_mul, sub_zero]

/-- The product of the monomial `t ^ j` with a Laurent series `x` has the coefficients
`x_(k - j)`. -/
theorem coeff_ofFinsupp_coeff_T_mul (j : ℤ) (x : LaurentSeries ℤ) (k : ℤ) :
    (HahnSeries.ofFinsupp (LaurentPolynomial.T j : ℤ[T;T⁻¹]).coeff * x).coeff k =
      x.coeff (k - j) := by
  rw [HahnSeries.coeff_ofFinsupp_mul, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (zero_mul _), one_mul]

/-- The product of the Laurent polynomial `t - 1 + t⁻¹` with a Laurent series `x` has the
coefficients `x_(k - 1) - x_k + x_(k + 1)`. -/
theorem coeff_ofFinsupp_coeff_trefoil_mul (x : LaurentSeries ℤ) (k : ℤ) :
    (HahnSeries.ofFinsupp
        (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff * x).coeff k =
      x.coeff (k - 1) - x.coeff k + x.coeff (k + 1) := by
  rw [HahnSeries.coeff_ofFinsupp_mul, show (1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 from rfl]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (fun j => zero_mul _) (fun j a b => add_mul _ _ _),
    Finsupp.sum_sub_index (fun j a b => sub_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul, one_mul, sub_zero, sub_neg_eq_add]

/-- The product of the Laurent polynomial `t² - t + 1 - t⁻¹ + t⁻²` with a Laurent series `x`
has the coefficients `x_(k - 2) - x_(k - 1) + x_k - x_(k + 1) + x_(k + 2)`. -/
theorem coeff_ofFinsupp_coeff_cinquefoil_mul (x : LaurentSeries ℤ) (k : ℤ) :
    (HahnSeries.ofFinsupp (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 -
        LaurentPolynomial.T (-1) + LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]).coeff * x).coeff k =
      x.coeff (k - 2) - x.coeff (k - 1) + x.coeff k - x.coeff (k + 1) + x.coeff (k + 2) := by
  rw [HahnSeries.coeff_ofFinsupp_mul, show (1 : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 from rfl]
  simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_add_index' (fun j => zero_mul _) (fun j a b => add_mul _ _ _),
    Finsupp.sum_sub_index (fun j a b => sub_mul _ _ _),
    Finsupp.sum_add_index' (fun j => zero_mul _) (fun j a b => add_mul _ _ _),
    Finsupp.sum_sub_index (fun j a b => sub_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul, one_mul, sub_zero, sub_neg_eq_add]

/-- The expansion `1 / (1 - t) ^ 2 = 1 + 2 t + 3 t ^ 2 + …`. -/
theorem coeff_ofFinsupp_coeff_one_mul_mk_succ (k : ℤ) :
    (HahnSeries.ofFinsupp (1 : ℤ[T;T⁻¹]).coeff *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k =
      if 0 ≤ k then k + 1 else 0 := by
  rw [coeff_ofFinsupp_coeff_one_mul, coeff_mk_succ]

/-- The expansion `(t - 1 + t⁻¹) / (1 - t) ^ 2 = t⁻¹ + 1 + 2 t + 3 t ^ 2 + …`. -/
theorem coeff_ofFinsupp_coeff_trefoil_mul_mk_succ (k : ℤ) :
    (HahnSeries.ofFinsupp
          (LaurentPolynomial.T 1 - 1 + LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]).coeff *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k =
      if 0 ≤ k then k + 1 else if k = -1 then 1 else 0 := by
  rw [coeff_ofFinsupp_coeff_trefoil_mul]
  simp only [coeff_mk_succ]
  split_ifs <;> omega

/-- The expansion
`(t² - t + 1 - t⁻¹ + t⁻²) / (1 - t) ^ 2 = t⁻² + t⁻¹ + 2 + 2 t + 3 t ^ 2 + 4 t ^ 3 + …`. -/
theorem coeff_ofFinsupp_coeff_cinquefoil_mul_mk_succ (k : ℤ) :
    (HahnSeries.ofFinsupp (LaurentPolynomial.T 2 - LaurentPolynomial.T 1 + 1 -
          LaurentPolynomial.T (-1) + LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]).coeff *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k =
      if 2 ≤ k then k + 1 else if 0 ≤ k then 2 else if -2 ≤ k then 1 else 0 := by
  rw [coeff_ofFinsupp_coeff_cinquefoil_mul]
  simp only [coeff_mk_succ]
  split_ifs <;> omega

/-- The expansion of `f(t) / (1 - t) ^ 2` is not zero when `f` is not. -/
theorem exists_coeff_ofFinsupp_mul_mk_succ_ne_zero {f : ℤ →₀ ℤ} (hf : f ≠ 0) :
    ∃ k : ℤ, (HahnSeries.ofFinsupp f *
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k ≠ 0 := by
  by_contra hcon
  simp only [ne_eq, not_exists, not_not] at hcon
  have h0 : HahnSeries.ofFinsupp f *
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1) = 0 :=
    HahnSeries.ext (funext fun k => by rw [hcon k]; rfl)
  have h1 : (HahnSeries.ofFinsupp f : LaurentSeries ℤ) = 0 := by
    have h2 := congrArg (fun y => (1 - HahnSeries.single 1 1 : LaurentSeries ℤ) ^ 2 * y) h0
    simp only [mul_zero] at h2
    rwa [mul_left_comm, one_sub_single_sq_mul_mk_succ, mul_one] at h2
  refine hf (Finsupp.ext fun j => ?_)
  rw [← HahnSeries.coeff_ofFinsupp, h1]
  rfl

/-- The coefficients of `f(t) / (1 - t) ^ 2` vanish at all small exponents. -/
theorem exists_forall_le_coeff_ofFinsupp_mul_mk_succ_eq_zero (f : ℤ →₀ ℤ) :
    ∃ N : ℤ, ∀ k ≤ N, (HahnSeries.ofFinsupp f *
      HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k = 0 := by
  obtain ⟨N, hN⟩ := f.support.bddBelow
  refine ⟨N - 1, fun k hk => ?_⟩
  rw [coeff_ofFinsupp_mul_mk_succ]
  refine Finset.sum_eq_zero fun j hj => if_neg ?_
  have := hN hj
  omega

/-- The coefficients of `f(t) / (1 - t) ^ 2` at all large exponents `k` are
`(k + 1) f(1) - f'(1)`, with `f(1) = ∑ f j` and `f'(1) = ∑ j * f j`. -/
theorem exists_forall_ge_coeff_ofFinsupp_mul_mk_succ (f : ℤ →₀ ℤ) :
    ∃ N : ℤ, ∀ k ≥ N, (HahnSeries.ofFinsupp f *
        HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.mk fun n => (n : ℤ) + 1)).coeff k =
      (k + 1) * (f.sum fun _ a => a) - f.sum fun j a => j * a := by
  obtain ⟨N, hN⟩ := f.support.bddAbove
  refine ⟨N, fun k hk => ?_⟩
  rw [coeff_ofFinsupp_mul_mk_succ]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := hN hj
  rw [if_pos (by omega)]
  ring

end LaurentSeries

/-- The coefficient of `t ^ k` in `f(t) / (1 - t) ^ 2`, written as a sum over the terms of
`∑ (m + 1) t ^ m`: the finite sum of the `(m + 1) * f (k - m)` over the natural numbers `m` is
the sum of the `f j * (k - j + 1)` over the `j ≤ k`. -/
theorem finsum_nat_succ_mul_eq_finsupp_sum (f : ℤ →₀ ℤ) (k : ℤ) :
    ∑ᶠ m : ℕ, ((m : ℤ) + 1) * f (k - m) =
      f.sum fun j a => if j ≤ k then a * (k - j + 1) else 0 := by
  set g : ℤ → ℤ := fun j => if j ≤ k then f j * (k - j + 1) else 0 with hg
  have h1 : ∑ᶠ m : ℕ, ((m : ℤ) + 1) * f (k - m) = ∑ᶠ m : ℕ, g (k - m) :=
    finsum_congr fun m => by
      rw [hg]
      simp only
      rw [if_pos (by omega)]
      ring
  have h2 : ∑ᶠ m : ℕ, g (k - m) = ∑ᶠ j ∈ Set.range (fun m : ℕ => k - (m : ℤ)), g j :=
    (finsum_mem_range fun a b hab => by simpa using hab).symm
  have h3 : ∑ᶠ j ∈ Set.range (fun m : ℕ => k - (m : ℤ)), g j = ∑ᶠ j ∈ Set.univ, g j := by
    refine finsum_mem_inter_support_eq' _ _ _ fun j hj => ⟨fun _ => trivial, fun _ => ?_⟩
    have hjk : j ≤ k := by
      by_contra hcon
      exact hj (if_neg hcon)
    exact ⟨(k - j).toNat, by simp only; omega⟩
  have h4 : Function.support g ⊆ ↑f.support := fun j hj => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    refine hj ?_
    rw [hg]
    simp only
    rw [h0, zero_mul, ite_self]
  rw [h1, h2, h3, finsum_mem_univ, finsum_eq_sum_of_support_subset g h4]
  rfl
