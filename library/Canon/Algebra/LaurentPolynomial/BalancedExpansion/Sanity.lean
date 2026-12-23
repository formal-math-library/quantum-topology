import Canon.Algebra.LaurentPolynomial.BalancedExpansion
import Canon.Lemmas.Checks.Plumbing.LaurentExpansion

/-!
# Tests of the balanced expansion of a rational function

The example `1 / (T + T⁻¹)` of Gukov and Manolescu, the geometric series `1 / (1 - T)`, whose two
expansions differ, Laurent polynomials, which are their own expansions, independence of the
fraction chosen for a rational function, linearity and the symmetry under `T ↦ T⁻¹`; the
denominator times the expansion is the numerator, and for polynomials the two expansions are those
of the rational functions of Mathlib.  The coefficients are the averages of those of the series
that converge to the function at the small and at the large complex numbers.
-/

namespace LaurentPolynomial.BalancedExpansionTests

open LaurentPolynomial

/-- The expansion at `0` of `T` to a power is the single coefficient at that exponent. -/
theorem expansionAtOrigin_C_mul_T (r : ℚ) (n : ℤ) :
    expansionAtOrigin (C r * T n) = HahnSeries.single n r := by
  rw [expansionAtOrigin, eval₂_C_mul_T]
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← RatFunc.single_zpow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- A Laurent polynomial is its own expansion at `0`. -/
theorem coeff_expansionAtOrigin (a : LaurentPolynomial ℚ) (k : ℤ) :
    (expansionAtOrigin a).coeff k = a.coeff k := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n r =>
    rw [expansionAtOrigin_C_mul_T, ← single_eq_C_mul_T, HahnSeries.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : k = n
    · simp [h]
    · simp [h, Ne.symm h]

/-- The expansion at `0` loses no Laurent polynomial. -/
theorem expansionAtOrigin_injective : Function.Injective expansionAtOrigin := by
  intro a b h
  ext k
  rw [← coeff_expansionAtOrigin, h, coeff_expansionAtOrigin]

/-- A Laurent polynomial has itself as balanced expansion: both expansions are the polynomial. -/
theorem balancedExpansion_one_right (a : LaurentPolynomial ℚ) (k : ℤ) :
    balancedExpansion a 1 k = a.coeff k := by
  simp [balancedExpansion, coeff_expansionAtOrigin]

/-- The constant `1` has constant coefficient `1`. -/
theorem balancedExpansion_one_one : balancedExpansion 1 1 0 = 1 := by
  simp [balancedExpansion]

/-- The monomial `T` has coefficient `1` at exponent `1`. -/
theorem balancedExpansion_T_one : balancedExpansion (T 1) 1 1 = 1 := by
  rw [balancedExpansion_one_right, T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- The expansion depends on the rational function alone: a common factor of numerator and
denominator does not change it. -/
theorem balancedExpansion_mul_mul (a b c : LaurentPolynomial ℚ) (hc : c ≠ 0) (k : ℤ) :
    balancedExpansion (a * c) (b * c) k = balancedExpansion a b k := by
  have h₁ : expansionAtOrigin c ≠ 0 := by
    rw [Ne, ← map_zero expansionAtOrigin]
    exact fun h => hc (expansionAtOrigin_injective h)
  have h₂ : expansionAtOrigin (invert c) ≠ 0 := by
    rw [Ne, ← map_zero expansionAtOrigin]
    intro h
    exact hc (invert.injective (by rw [map_zero]; exact expansionAtOrigin_injective h))
  simp [balancedExpansion, map_mul, mul_div_mul_right _ _ h₁, mul_div_mul_right _ _ h₂]

/-- The expansion is additive in the numerator. -/
theorem balancedExpansion_add (a a' b : LaurentPolynomial ℚ) (k : ℤ) :
    balancedExpansion (a + a') b k = balancedExpansion a b k + balancedExpansion a' b k := by
  simp only [balancedExpansion, map_add, add_div, HahnSeries.coeff_add]
  ring

/-- Replacing `T` by `T⁻¹` reflects the expansion. -/
theorem balancedExpansion_invert (a b : LaurentPolynomial ℚ) (k : ℤ) :
    balancedExpansion (invert a) (invert b) k = balancedExpansion a b (-k) := by
  simp only [balancedExpansion, involutive_invert _, neg_neg]
  ring

/-- With denominator `0`, which is no rational function, the value is `0`. -/
theorem balancedExpansion_zero_right (a : LaurentPolynomial ℚ) (k : ℤ) :
    balancedExpansion a 0 k = 0 := by
  simp [balancedExpansion]

/-- The series `1 + T + T² + ⋯`. -/
noncomputable def geomSeries : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun _ => 1)

theorem coeff_geomSeries (k : ℤ) : geomSeries.coeff k = if 0 ≤ k then 1 else 0 := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [geomSeries, HahnSeries.ofPowerSeries_apply_coeff]
  · rw [if_neg (not_le.mpr hk), geomSeries, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp at hn
    omega

/-- The alternating series `T - T³ + T⁵ - ⋯`. -/
noncomputable def oddSeries : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ
    (PowerSeries.mk fun n => if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) else 0)

theorem coeff_oddSeries_natCast (n : ℕ) :
    oddSeries.coeff (n : ℤ) = if n % 2 = 1 then (-1 : ℚ) ^ (n / 2) else 0 := by
  simp [oddSeries, HahnSeries.ofPowerSeries_apply_coeff]

theorem coeff_oddSeries_of_neg {k : ℤ} (hk : k < 0) : oddSeries.coeff k = 0 := by
  rw [oddSeries, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp at hn
  omega

theorem mul_geomSeries : expansionAtOrigin (1 - T 1) * geomSeries = 1 := by
  have h : expansionAtOrigin (T 1) = HahnSeries.single (1 : ℤ) (1 : ℚ) := by
    simpa using expansionAtOrigin_C_mul_T 1 1
  ext k
  rw [map_sub, map_one, h, sub_mul, one_mul, HahnSeries.coeff_sub,
    show k = (k - 1) + 1 by ring, HahnSeries.coeff_single_mul_add, coeff_geomSeries,
    coeff_geomSeries, HahnSeries.coeff_one]
  split_ifs <;> first | (simp; done) | omega

theorem mul_oddSeries : expansionAtOrigin (T 1 + T (-1)) * oddSeries = 1 := by
  have h : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  ext k
  rw [map_add, h, h, add_mul, HahnSeries.coeff_add]
  rw [show k = (k - 1) + 1 by ring, HahnSeries.coeff_single_mul_add]
  rw [show (k - 1) + 1 = (k + 1) + (-1) by ring, HahnSeries.coeff_single_mul_add,
    show k + 1 + -1 = k by ring, one_mul, one_mul]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [coeff_oddSeries_of_neg (by omega), zero_add]
    rcases lt_or_eq_of_le (show k + 1 ≤ 0 by omega) with h' | h'
    · rw [coeff_oddSeries_of_neg h', HahnSeries.coeff_one, if_neg (by omega)]
    · rw [h']
      have := coeff_oddSeries_natCast 0
      simp at this
      rw [this, HahnSeries.coeff_one, if_neg (by omega)]
  · rw [coeff_oddSeries_of_neg (by norm_num)]
    have := coeff_oddSeries_natCast 1
    simp at this
    simp [this]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [HahnSeries.coeff_one, if_neg (by omega)]
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      coeff_oddSeries_natCast, coeff_oddSeries_natCast]
    have e : (m + 2) % 2 = m % 2 := by omega
    have e' : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [e, e']
    split_ifs <;> simp [pow_succ]

theorem invert_T_add : invert (T 1 + T (-1) : LaurentPolynomial ℚ) = T 1 + T (-1) := by
  rw [map_add, invert_T, invert_T, add_comm]
  norm_num

/-- The worked example: `1 / (T + T⁻¹)` has the balanced expansion
`((T - T³ + ⋯) + (T⁻¹ - T⁻³ + ⋯)) / 2`. -/
theorem balancedExpansion_one_div_T_add (i : ℕ) :
    balancedExpansion 1 (T 1 + T (-1)) (2 * i + 1 : ℕ) = (-1) ^ i / 2 ∧
      balancedExpansion 1 (T 1 + T (-1)) (-((2 * i + 1 : ℕ) : ℤ)) = (-1) ^ i / 2 ∧
      balancedExpansion 1 (T 1 + T (-1)) (2 * i : ℕ) = 0 := by
  have h : expansionAtOrigin 1 / expansionAtOrigin (T 1 + T (-1)) = oddSeries := by
    rw [map_one, div_eq_iff (fun h0 => by simpa [h0] using mul_oddSeries), mul_comm,
      mul_oddSeries]
  refine ⟨?_, ?_, ?_⟩
  · simp only [balancedExpansion, invert_T_add, map_one]
    rw [← map_one expansionAtOrigin, h, coeff_oddSeries_natCast, coeff_oddSeries_of_neg (by omega),
      if_pos (by omega), show (2 * i + 1) / 2 = i by omega]
    ring
  · simp only [balancedExpansion, invert_T_add, map_one, neg_neg]
    rw [← map_one expansionAtOrigin, h, coeff_oddSeries_natCast, coeff_oddSeries_of_neg (by omega),
      if_pos (by omega), show (2 * i + 1) / 2 = i by omega]
    ring
  · simp only [balancedExpansion, invert_T_add, map_one]
    rw [← map_one expansionAtOrigin, h, coeff_oddSeries_natCast, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := coeff_oddSeries_natCast 0
      simp at this
      simp [this]
    · rw [coeff_oddSeries_of_neg (by omega)]
      simp

/-- `1 / (1 - T)`: half of `1 + T + ⋯` and half of `-(T⁻¹ + T⁻² + ⋯)`, neither one-sided
expansion. -/
theorem balancedExpansion_one_div_one_sub_T (k : ℤ) :
    balancedExpansion 1 (1 - T 1) k = if 0 ≤ k then 1 / 2 else -1 / 2 := by
  have h : expansionAtOrigin 1 / expansionAtOrigin (1 - T 1) = geomSeries := by
    rw [map_one, div_eq_iff (fun h0 => by simpa [h0] using mul_geomSeries), mul_comm,
      mul_geomSeries]
  have e : expansionAtOrigin (invert (1 : LaurentPolynomial ℚ)) /
      expansionAtOrigin (invert (1 - T 1)) = -(HahnSeries.single (1 : ℤ) (1 : ℚ) * geomSeries) := by
    have hm : invert (1 - T 1) = -(T (-1) * (1 - T 1) : LaurentPolynomial ℚ) := by
      rw [map_sub, map_one, invert_T, mul_sub, mul_one, ← T_add]
      norm_num
    have ht : expansionAtOrigin (T (-1)) = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by
      simpa using expansionAtOrigin_C_mul_T 1 (-1)
    have hne : expansionAtOrigin (1 - T 1) ≠ 0 := fun h0 => by simpa [h0] using mul_geomSeries
    rw [map_one, map_one, hm, map_neg, map_mul, ht, div_eq_iff (by simpa using hne)]
    rw [neg_mul_neg, mul_assoc, mul_comm geomSeries, mul_assoc, mul_geomSeries, mul_one,
      HahnSeries.single_mul_single]
    simp
  unfold balancedExpansion
  rw [h, e, HahnSeries.coeff_neg, show -k = (-k - 1) + 1 by ring, HahnSeries.coeff_single_mul_add,
    coeff_geomSeries, coeff_geomSeries]
  split_ifs <;> first | (norm_num; done) | omega

/-- The coefficients of the product of a Laurent polynomial, in `T` or with `T⁻¹` in place of
`T`, and a Laurent series. -/
theorem coeff_expansionAtOrigin_mul (b : LaurentPolynomial ℚ) (L : LaurentSeries ℚ) (k : ℤ) :
    (expansionAtOrigin b * L).coeff k = b.coeff.sum (fun j r => r * L.coeff (k - j)) ∧
      (expansionAtOrigin (invert b) * L).coeff (-k) =
        b.coeff.sum fun j r => r * L.coeff (-(k - j)) := by
  induction b using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_mul, add_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
      hp.1, hp.2, hq.1, hq.2, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
      (by intros; ring), Finsupp.sum_add_index' (by simp) (by intros; ring)]
    exact ⟨rfl, rfl⟩
  | C_mul_T n r =>
    rw [show invert (C r * T n : LaurentPolynomial ℚ) = C r * T (-n) by simp,
      expansionAtOrigin_C_mul_T, expansionAtOrigin_C_mul_T,
      ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    constructor
    · rw [show k = (k - n) + n by ring, HahnSeries.coeff_single_mul_add]
      simp
    · rw [show -k = -(k - n) + -n by ring, HahnSeries.coeff_single_mul_add]

/-- The denominator times the balanced expansion is the numerator: the coefficients of the
expansion of `a / b` satisfy the recursion given by the coefficients of `b`. -/
theorem sum_coeff_mul_balancedExpansion (a b : LaurentPolynomial ℚ) (hb : b ≠ 0) (k : ℤ) :
    (b.coeff.sum fun j r => r * balancedExpansion a b (k - j)) = a.coeff k := by
  have h₀ : expansionAtOrigin b ≠ 0 := by
    rw [Ne, ← map_zero expansionAtOrigin]
    exact fun h => hb (expansionAtOrigin_injective h)
  have h₀' : expansionAtOrigin (invert b) ≠ 0 := by
    rw [Ne, ← map_zero expansionAtOrigin]
    intro h
    exact hb (invert.injective (by rw [map_zero]; exact expansionAtOrigin_injective h))
  have h₁ := (coeff_expansionAtOrigin_mul b (expansionAtOrigin a / expansionAtOrigin b) k).1
  have h₂ := (coeff_expansionAtOrigin_mul b
    (expansionAtOrigin (invert a) / expansionAtOrigin (invert b)) k).2
  rw [mul_div_cancel₀ _ h₀, coeff_expansionAtOrigin] at h₁
  rw [mul_div_cancel₀ _ h₀', coeff_expansionAtOrigin, invert_apply, neg_neg] at h₂
  have h : (b.coeff.sum fun j r => r * balancedExpansion a b (k - j)) =
      (a.coeff k + a.coeff k) / 2 := by
    nth_rewrite 1 [h₁]
    rw [h₂, ← Finsupp.sum_add, Finsupp.sum, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [balancedExpansion]; ring
  rw [h, add_self_div_two]

open Polynomial in
/-- The expansion of a Laurent polynomial that is a polynomial is the one of Mathlib. -/
theorem expansionAtOrigin_toLaurent (p : ℚ[X]) :
    expansionAtOrigin (toLaurent p) = algebraMap ℚ[X] (LaurentSeries ℚ) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, toLaurent_C_mul_X_pow, expansionAtOrigin_C_mul_T]
    calc HahnSeries.single (n : ℤ) r = (r : LaurentSeries ℚ) * HahnSeries.single (n : ℤ) 1 := by
          rw [← eq_ratCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) r, HahnSeries.C_apply,
            HahnSeries.single_mul_single, zero_add, mul_one]
      _ = _ := by simp

open Polynomial in
/-- Link to Mathlib: for polynomials `p` and `q` of degrees `d` and `e`, the balanced expansion of
`p / q` is the average of the Laurent series of Mathlib of the rational function `p / q` and of that
of `p* / q*`, for the reversed polynomials `p* = Tᵈ p(T⁻¹)` and `q* = Tᵉ q(T⁻¹)`. -/
theorem balancedExpansion_toLaurent (p q : ℚ[X]) (k : ℤ) :
    balancedExpansion (toLaurent p) (toLaurent q) k =
      (((algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q : RatFunc ℚ) :
          LaurentSeries ℚ).coeff k +
        ((algebraMap ℚ[X] (RatFunc ℚ) p.reverse / algebraMap ℚ[X] (RatFunc ℚ) q.reverse :
          RatFunc ℚ) : LaurentSeries ℚ).coeff (p.natDegree - q.natDegree - k)) / 2 := by
  have h : ∀ p : ℚ[X], expansionAtOrigin (invert (toLaurent p)) =
      algebraMap ℚ[X] (LaurentSeries ℚ) p.reverse *
        HahnSeries.single (-(p.natDegree : ℤ)) (1 : ℚ) := fun p => by
    have h₁ : invert (toLaurent p) = toLaurent p.reverse * C 1 * T (-(p.natDegree : ℤ)) := by
      rw [toLaurent_reverse, map_one, mul_one, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [h₁, mul_assoc, map_mul, expansionAtOrigin_C_mul_T, expansionAtOrigin_toLaurent]
  rw [balancedExpansion, RatFunc.algebraMap_apply_div, RatFunc.algebraMap_apply_div,
    expansionAtOrigin_toLaurent, expansionAtOrigin_toLaurent, h, h, mul_div_mul_comm,
    HahnSeries.single_div_single, div_one,
    show -k = (p.natDegree - q.natDegree - k) + (-(p.natDegree : ℤ) - -q.natDegree) by ring,
    HahnSeries.coeff_mul_single_add, mul_one]

/-- The two expansions in the sense of analysis: if the series `∑ c k x ^ k` converges to
`a(x) / b(x)` for all small complex numbers `x ≠ 0`, and the series `∑ d k x ^ k` for all large
ones, then the coefficients of the balanced expansion of `a / b` are the averages of `c` and `d`. -/
theorem balancedExpansion_eq_of_hasSum {a b : ℚ[T;T⁻¹]} (hb : b ≠ 0) {c d : ℤ → ℂ} {r R : ℝ}
    (hr : 0 < r)
    (hc : ∀ x : ℂˣ, ‖(x : ℂ)‖ < r → HasSum (fun k : ℤ ↦ c k * (x : ℂ) ^ k)
      (eval₂ (algebraMap ℚ ℂ) x a / eval₂ (algebraMap ℚ ℂ) x b))
    (hd : ∀ x : ℂˣ, R < ‖(x : ℂ)‖ → HasSum (fun k : ℤ ↦ d k * (x : ℂ) ^ k)
      (eval₂ (algebraMap ℚ ℂ) x a / eval₂ (algebraMap ℚ ℂ) x b)) (k : ℤ) :
    (balancedExpansion a b k : ℂ) = (c k + d k) / 2 :=
  Checks.LaurentExpansion.balancedExpansion_eq_average hb ⟨r, hr, hc⟩ ⟨R, hd⟩ k

end LaurentPolynomial.BalancedExpansionTests
