import Mathlib.Data.PNat.Interval
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-!
# Products of powers of `1 - X ^ d`

The exponents `w d` in a product `∏ (1 - X ^ d) ^ w d = 1 - r X` satisfy
`∑ d * w d = r ^ n`, the sum over the divisors `d` of `n`: compare the logarithmic derivatives.

* `Checks.PowerProducts.sum_divisors_mul`
* `Checks.PowerProducts.hasProd_of_dvd`: the infinite product from its initial parts.
-/

namespace Checks.PowerProducts

open PowerSeries

/-- The powers of `r` are the coefficients of `1 / (1 - r X)`. -/
theorem mk_pow_mul (r : ℤ) : (PowerSeries.mk fun n => r ^ n) * (1 - C r * X) = 1 := by
  have h := congrArg (rescale r) (mk_one_mul_one_sub_eq_one ℤ)
  simpa [rescale_mk, rescale_X] using h

/-- The multiples of `d` are the exponents in `X ^ d / (1 - X ^ d)`. -/
theorem mk_dvd_mul {d : ℕ} (hd : d ≠ 0) :
    (PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (1 : ℤ) else 0) * (1 - X ^ d) = X ^ d := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hd]
    · simp [hm, hd]
  · have h1 : ¬ (d ∣ n ∧ n ≠ 0) := fun h2 => h (Nat.le_of_dvd (Nat.pos_of_ne_zero h2.2) h2.1)
    rw [if_neg h1, if_neg h, if_neg (by omega), sub_zero]

/-- The logarithmic derivative of a power of `1 - X ^ d`. -/
theorem X_mul_derivative_pow {d : ℕ} (hd : d ≠ 0) (w : ℕ) :
    X * derivative ℤ ((1 - X ^ d) ^ w) = -(PowerSeries.mk fun n =>
      if d ∣ n ∧ n ≠ 0 then (w * d : ℤ) else 0) * (1 - X ^ d) ^ w := by
  have h1 : (PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (w * d : ℤ) else 0) =
      (w * d : ℤ⟦X⟧) * PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (1 : ℤ) else 0 := by
    ext n
    rw [← map_natCast (C (R := ℤ)) w, ← map_natCast (C (R := ℤ)) d, ← map_mul, coeff_C_mul,
      coeff_mk, coeff_mk, mul_ite, mul_one, mul_zero]
  have h2 : X * derivative ℤ (1 - X ^ d : ℤ⟦X⟧) = -(d : ℤ⟦X⟧) * X ^ d := by
    rw [map_sub, derivative_one, derivative_pow, derivative_X, mul_one, zero_sub, mul_neg, neg_mul,
      mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
  rw [h1]
  cases w with
  | zero => simp
  | succ w =>
    rw [derivative_pow, mul_left_comm, h2, Nat.add_sub_cancel, pow_succ]
    linear_combination (((w + 1 : ℕ) : ℤ⟦X⟧) * (d : ℤ⟦X⟧) * (1 - X ^ d) ^ w) * mk_dvd_mul hd

/-- The logarithmic derivative of a product of powers of the `1 - X ^ d`. -/
theorem X_mul_derivative_prod (w : ℕ → ℕ) {s : Finset ℕ} (hs : 0 ∉ s) :
    X * derivative ℤ (∏ d ∈ s, (1 - X ^ d) ^ w d) =
      -(∑ d ∈ s, PowerSeries.mk fun n => if d ∣ n ∧ n ≠ 0 then (w d * d : ℤ) else 0) *
        ∏ d ∈ s, (1 - X ^ d) ^ w d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert d s hd ih =>
    have h1 := ih fun h => hs (Finset.mem_insert_of_mem h)
    have h2 := X_mul_derivative_pow (fun h => hs (h ▸ Finset.mem_insert_self d s)) (w d)
    rw [Finset.prod_insert hd, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm, h1, mul_left_comm X, h2, Finset.sum_insert hd]
    ring

/-- **Witt's formula for exponents.** If the product of the powers `(1 - X ^ d) ^ w d` begins like
`1 - r X`, then `r ^ n` is the sum of the `d * w d` over the divisors `d` of `n`. -/
theorem sum_divisors_mul {w : ℕ → ℕ} {r n : ℕ} (hn : n ≠ 0)
    (h : X ^ (n + 1) ∣ ∏ d ∈ Finset.Icc 1 n, (1 - X ^ d) ^ w d - (1 - (r : ℤ⟦X⟧) * X)) :
    ∑ d ∈ n.divisors, d * w d = r ^ n := by
  obtain ⟨Q, hQ⟩ := h
  have h1 := X_mul_derivative_prod w (s := Finset.Icc 1 n) (by simp)
  set P : ℤ⟦X⟧ := ∏ d ∈ Finset.Icc 1 n, (1 - X ^ d) ^ w d
  set T : ℤ⟦X⟧ := ∑ d ∈ Finset.Icc 1 n, PowerSeries.mk fun n =>
    if d ∣ n ∧ n ≠ 0 then (w d * d : ℤ) else 0
  have h2 : derivative ℤ P =
      ((n + 1 : ℕ) : ℤ⟦X⟧) * X ^ n * Q + X ^ (n + 1) * derivative ℤ Q - (r : ℤ⟦X⟧) := by
    rw [eq_add_of_sub_eq hQ, map_add, map_sub, derivative_one, Derivation.leibniz,
      Derivation.leibniz, derivative_pow, derivative_X, Derivation.map_natCast]
    simp only [smul_eq_mul, Nat.add_sub_cancel]
    ring
  have h3 : T = (r : ℤ⟦X⟧) * X * (PowerSeries.mk fun n => (r : ℤ) ^ n) -
      X ^ (n + 1) * ((T * Q + ((n + 1 : ℕ) : ℤ⟦X⟧) * Q + X * derivative ℤ Q) *
        PowerSeries.mk fun n => (r : ℤ) ^ n) := by
    have h4 := mk_pow_mul r
    rw [map_natCast] at h4
    rw [h2] at h1
    have h5 := eq_add_of_sub_eq hQ
    rw [h5] at h1
    linear_combination (PowerSeries.mk fun n => (r : ℤ) ^ n) * h1 - T * h4
  have h4 : coeff n T = r ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [h3, map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero, mul_assoc,
      ← map_natCast (C (R := ℤ)) r, coeff_C_mul, coeff_succ_X_mul, coeff_mk, pow_succ']
  have h5 : coeff n T = ∑ d ∈ n.divisors, (d * w d : ℤ) := by
    simp only [T, map_sum, coeff_mk, hn, ne_eq, not_false_eq_true, and_true, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  exact_mod_cast h5.symm.trans h4

open scoped PowerSeries.WithPiTopology in
/-- The powers of the `1 - X ^ d` have the product `P` if, for each `m`, those with `d ≤ m` have the
same coefficients as `P` up to degree `m`. -/
theorem hasProd_of_dvd {w : ℕ → ℕ} {P : ℤ⟦X⟧}
    (h : ∀ m, X ^ (m + 1) ∣ ∏ d ∈ Finset.Icc 1 m, (1 - X ^ d) ^ w d - P) :
    HasProd (fun d : ℕ+ => (1 - X ^ (d : ℕ) : ℤ⟦X⟧) ^ w d) P := by
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun m => tendsto_nhds_of_eventually_eq ?_
  rw [SummationFilter.unconditional_filter]
  filter_upwards [Filter.eventually_ge_atTop (Finset.Icc 1 m.succPNat)] with s hs
  have h1 : Finset.Icc 1 m ⊆ s.map ⟨PNat.val, PNat.coe_injective⟩ := fun d hd => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
    exact Finset.mem_map.mpr ⟨⟨d, h1⟩, hs (Finset.mem_Icc.mpr ⟨one_le, h2.trans m.le_succ⟩), rfl⟩
  have h2 : X ^ (m + 1) ∣ ∏ d ∈ s.map ⟨PNat.val, PNat.coe_injective⟩ \ Finset.Icc 1 m,
      (1 - X ^ d : ℤ⟦X⟧) ^ w d - 1 := by
    refine Finset.prod_induction _ (fun x : ℤ⟦X⟧ => X ^ (m + 1) ∣ x - 1) (fun a b ha hb => ?_)
      (by simp) fun d hd => ?_
    · have h3 := dvd_add (ha.mul_right b) hb
      rwa [sub_mul, one_mul, sub_add_sub_cancel] at h3
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨e, -, rfl⟩ := Finset.mem_map.mp h3
      have h5 : m + 1 ≤ e := by
        by_contra h5
        exact h4 (Finset.mem_Icc.mpr ⟨e.2, by simpa using h5⟩)
      have h6 := sub_dvd_pow_sub_pow (1 - X ^ (e : ℕ) : ℤ⟦X⟧) 1 (w e)
      rw [one_pow, sub_sub_cancel_left, neg_dvd] at h6
      exact (pow_dvd_pow X h5).trans h6
  have h3 := dvd_add (h2.mul_right (∏ d ∈ Finset.Icc 1 m, (1 - X ^ d : ℤ⟦X⟧) ^ w d)) (h m)
  rw [sub_mul, Finset.prod_sdiff h1, one_mul, sub_add_sub_cancel, Finset.prod_map] at h3
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (X_pow_dvd_iff.mp h3 m m.lt_succ_self))

end Checks.PowerProducts
