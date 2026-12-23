/-
Convergent Laurent expansions of rational functions.
-/
import Canon.Algebra.LaurentPolynomial.BalancedExpansion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The symmetric expansion of a rational function

The symmetric expansion of a rational function `Q` is the average of its expansions as `x → 0` and
as `x → ∞`.  `LaurentPolynomial.balancedExpansion` computes with formal Laurent series over `ℚ`.
Here the two expansions are those of analysis: series in the powers of `x` that converge to `Q x`
for small and for large complex `x`.  They exist, they are unique, and the coefficients of
`balancedExpansion` are the averages of theirs.

## Main definitions

* `LaurentExpansion.ratio`: the values of the rational function `a / b`.
* `LaurentExpansion.IsExpansionAtZero`, `LaurentExpansion.IsExpansionAtInfinity`: the expansions as
  `x → 0` and as `x → ∞`.

## Main results

* `LaurentExpansion.hasSum_expansionAtOrigin`, `LaurentExpansion.hasSum_expansionAtInfinity`: the
  formal expansions converge to the function up to the first pole and from the last one on.
* `LaurentExpansion.isExpansionAtZero`, `LaurentExpansion.isExpansionAtInfinity`: both expansions
  exist.
* `LaurentExpansion.balancedExpansion_eq_average`: the balanced expansion is their average.
-/

open LaurentPolynomial Complex MeasureTheory Filter Topology Metric

open scoped Real

namespace Checks.LaurentExpansion

/-- The coefficients of a series in powers of `x`, positive and negative, that converges on a
circle around `0` are integrals over that circle. -/
theorem circleIntegral_zpow_mul_eq {f : ℂ → ℂ} {c : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x : ℂ, ‖x‖ = ρ → HasSum (fun k : ℤ ↦ c k * x ^ k) (f x)) (k : ℤ) :
    (∮ x in C(0, ρ), x ^ (-k - 1) * f x) = 2 * π * I * c k := by
  have hs : Summable fun n : ℤ ↦ ‖c n‖ * ρ ^ n := by
    simpa [abs_of_pos hρ] using (h ρ (by simp [abs_of_pos hρ])).summable.norm
  have hcirc (θ : ℝ) : ‖circleMap 0 ρ θ‖ = ρ := by simp [abs_of_pos hρ]
  have hne (θ : ℝ) : circleMap 0 ρ θ ≠ 0 := by
    rw [← norm_ne_zero_iff, hcirc]
    exact hρ.ne'
  have hcont (m : ℤ) : Continuous fun θ ↦ circleMap 0 ρ θ ^ m :=
    (continuous_circleMap 0 ρ).zpow₀ m fun θ ↦ .inl (hne θ)
  have key : HasSum (fun n : ℤ ↦ ∮ x in C(0, ρ), x ^ (-k - 1) * (c n * x ^ n))
      (∮ x in C(0, ρ), x ^ (-k - 1) * f x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ ρ ^ (-k) * (‖c n‖ * ρ ^ n)) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_ ?_
    · simp only [deriv_circleMap, smul_eq_mul]
      exact (((continuous_circleMap 0 ρ).mul continuous_const).mul
        ((hcont _).mul (continuous_const.mul (hcont n)))).aestronglyMeasurable
    · refine .of_forall fun θ _ ↦ le_of_eq ?_
      rw [norm_smul, norm_mul, norm_mul, norm_zpow, norm_zpow, deriv_circleMap, norm_mul, hcirc,
        norm_I, mul_one, ← mul_assoc, ← zpow_one_add₀ hρ.ne']
      congr 2
      ring
    · exact .of_forall fun θ _ ↦ hs.mul_left _
    · exact intervalIntegrable_const
    · exact .of_forall fun θ _ ↦ ((h _ (hcirc θ)).mul_left _).const_smul _
  refine (key.unique (hasSum_single k fun n hn ↦ ?_)).trans ?_
  · have : (∮ x in C(0, ρ), x ^ (-k - 1) * (c n * x ^ n)) =
        c n * ∮ x in C(0, ρ), (x - 0) ^ (n - k - 1) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ.le fun x hx ↦ ?_
      have hx : x ≠ 0 := by
        rintro rfl
        simp [hρ.ne] at hx
      simp only [sub_zero]
      rw [mul_left_comm, ← zpow_add₀ hx]
      congr 2
      ring
    rw [this, circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  · have : (∮ x in C(0, ρ), x ^ (-k - 1) * (c k * x ^ k)) =
        c k * ∮ x in C(0, ρ), (x - 0)⁻¹ := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hρ.le fun x hx ↦ ?_
      have hx : x ≠ 0 := by
        rintro rfl
        simp [hρ.ne] at hx
      simp only [sub_zero]
      rw [mul_left_comm, ← zpow_add₀ hx, ← zpow_neg_one]
      congr 2
      ring
    rw [this, circleIntegral.integral_sub_center_inv 0 hρ.ne', mul_comm]

/-- Two convergent power series multiply as formal series do. -/
theorem hasSum_coeff_mul {φ ψ : PowerSeries ℂ} {x a b : ℂ}
    (ha : HasSum (fun n : ℕ ↦ PowerSeries.coeff n φ * x ^ n) a)
    (hb : HasSum (fun n : ℕ ↦ PowerSeries.coeff n ψ * x ^ n) b) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (φ * ψ) * x ^ n) (a * b) := by
  have h (n : ℕ) : PowerSeries.coeff n (φ * ψ) * x ^ n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 φ * x ^ p.1 * (PowerSeries.coeff p.2 ψ * x ^ p.2) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    ring
  simp only [h]
  rw [← ha.tsum_eq, ← hb.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm hb.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm).of_norm.hasSum

/-- A power series that converges to a function near `0` is determined by it. -/
theorem powerSeries_ext {φ ψ : PowerSeries ℂ} {f : ℂ → ℂ}
    (hφ : ∀ᶠ x in 𝓝 0, HasSum (fun n : ℕ ↦ PowerSeries.coeff n φ * x ^ n) (f x))
    (hψ : ∀ᶠ x in 𝓝 0, HasSum (fun n : ℕ ↦ PowerSeries.coeff n ψ * x ^ n) (f x)) : φ = ψ := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (hφ.and hψ)
  have key (χ : PowerSeries ℂ)
      (hχ : ∀ x : ℂ, ‖x‖ < r → HasSum (fun n : ℕ ↦ PowerSeries.coeff n χ * x ^ n) (f x)) (n : ℕ) :
      (∮ x in C(0, r / 2), x ^ (-(n : ℤ) - 1) * f x) = 2 * π * I * PowerSeries.coeff n χ := by
    have := circleIntegral_zpow_mul_eq (f := f) (c := fun k ↦ if 0 ≤ k then
      PowerSeries.coeff k.toNat χ else 0) (half_pos hr) (fun x hx ↦ ?_) n
    · simpa using this
    · refine (Nat.cast_injective.hasSum_iff fun k hk ↦ ?_).1 (?_ : HasSum _ _)
      · rw [if_neg, zero_mul]
        exact fun h ↦ hk ⟨k.toNat, Int.toNat_of_nonneg h⟩
      · simpa [Function.comp_def] using hχ x (by rw [hx]; linarith)
  ext n
  refine mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * π * I : ℂ) ≠ 0) ?_
  rw [← key φ (fun x hx ↦ (h (by simpa using hx)).1) n,
    ← key ψ (fun x hx ↦ (h (by simpa using hx)).2) n]

/-- A polynomial is the sum of its power series. -/
theorem hasSum_coeff_polynomial (p : Polynomial ℂ) (x : ℂ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (p : PowerSeries ℂ) * x ^ n) (p.eval x) := by
  rw [Polynomial.eval_eq_sum]
  have h (n : ℕ) : PowerSeries.coeff n (p : PowerSeries ℂ) * x ^ n = p.coeff n * x ^ n := by
    rw [Polynomial.coeff_coe]
  simp only [h]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  rw [Polynomial.notMem_support_iff.1 hn, zero_mul]

/-- The power series of the quotient of two polynomials converges to the quotient on every disc
about `0` in which the denominator has no zero. -/
theorem hasSum_coeff_div (p g : Polynomial ℂ) {r : ℝ} (hg : ∀ x : ℂ, ‖x‖ < r → g.eval x ≠ 0) {x : ℂ}
    (hx : ‖x‖ < r) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((p : PowerSeries ℂ) * (g : PowerSeries ℂ)⁻¹) * x ^ n)
      (p.eval x / g.eval x) := by
  obtain ⟨R, hxR, hRr⟩ := exists_between hx
  have hR : 0 < R := (norm_nonneg x).trans_lt hxR
  lift R to NNReal using hR.le
  have hd (y : ℂ) : DifferentiableAt ℂ (fun y ↦ g.eval y) y :=
    (AnalyticAt.aeval_polynomial (analyticAt_id (𝕜 := ℂ)) g).differentiableAt
  have hdiff : DifferentiableOn ℂ (fun y ↦ (g.eval y)⁻¹) (closedBall 0 R) := fun y hy ↦
    ((hd y).inv (hg y ((mem_closedBall_zero_iff.1 hy).trans_lt hRr))).differentiableWithinAt
  have hq := hdiff.hasFPowerSeriesOnBall (by exact_mod_cast hR)
  set q := cauchyPowerSeries (fun y ↦ (g.eval y)⁻¹) 0 R
  have hq' (y : ℂ) (hy : ‖y‖ < R) :
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.mk q.coeff) * y ^ n) (g.eval y)⁻¹ := by
    simpa [mul_comm] using hq.hasSum (y := y) (by simpa using hy)
  have hone : (g : PowerSeries ℂ) * PowerSeries.mk q.coeff = 1 := by
    refine powerSeries_ext (f := fun _ ↦ 1) ?_ (.of_forall fun y ↦ ?_)
    · filter_upwards [ball_mem_nhds (0 : ℂ) hR] with y hy
      rw [mem_ball_zero_iff] at hy
      simpa [hg y (hy.trans hRr)] using hasSum_coeff_mul (hasSum_coeff_polynomial g y) (hq' y hy)
    · simpa using hasSum_coeff_polynomial 1 y
  have hinv : (g : PowerSeries ℂ)⁻¹ = PowerSeries.mk q.coeff := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one, mul_comm, hone]
    have h0 := hg 0 (by simpa using hR.trans hRr)
    rwa [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0
  rw [hinv, div_eq_mul_inv]
  exact hasSum_coeff_mul (hasSum_coeff_polynomial p x) (hq' x hxR)

/-- The value of the rational function `a / b` at a nonzero complex number. -/
noncomputable def ratio (a b : ℚ[T;T⁻¹]) (x : ℂˣ) : ℂ :=
  eval₂ (algebraMap ℚ ℂ) x a / eval₂ (algebraMap ℚ ℂ) x b

/-- Polynomials are read as Laurent series through their power series. -/
theorem expansionAtOrigin_toLaurent (p : Polynomial ℚ) :
    expansionAtOrigin (Polynomial.toLaurent p) = HahnSeries.ofPowerSeries ℤ ℚ p := by
  have h : expansionAtOrigin.comp (Polynomial.toLaurent (R := ℚ)) =
      (HahnSeries.ofPowerSeries ℤ ℚ).comp Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · simp [expansionAtOrigin, HahnSeries.ofPowerSeries_C]
    · simp [expansionAtOrigin, HahnSeries.ofPowerSeries_X, eval₂_T]
  exact DFunLike.congr_fun h p

/-- The formal expansion of `a / b` at the origin converges to `a / b` up to the first zero of
`b`. -/
theorem hasSum_expansionAtOrigin (a b : ℚ[T;T⁻¹]) {r : ℝ}
    (hb : ∀ x : ℂˣ, ‖(x : ℂ)‖ < r → eval₂ (algebraMap ℚ ℂ) x b ≠ 0) {x : ℂˣ} (hx : ‖(x : ℂ)‖ < r) :
    HasSum (fun k : ℤ ↦ (((expansionAtOrigin a / expansionAtOrigin b).coeff k : ℚ) : ℂ) *
      (x : ℂ) ^ k) (ratio a b x) := by
  obtain ⟨m, p, hp⟩ := exists_T_pow a
  obtain ⟨n, g', hg'⟩ := exists_T_pow b
  have hg0 : g' ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, (isUnit_T (n : ℤ)).mul_left_eq_zero] at hg'
    exact hb x hx (by rw [hg', map_zero])
  obtain ⟨g, hg, hdvd⟩ := g'.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg0 0
  set j := g'.rootMultiplicity 0
  rw [map_zero, sub_zero] at hg hdvd
  rw [Polynomial.X_dvd_iff] at hdvd
  have hT (i : ℕ) : expansionAtOrigin (T (i : ℤ)) = HahnSeries.single (i : ℤ) 1 := by
    rw [← Polynomial.toLaurent_X_pow, expansionAtOrigin_toLaurent, Polynomial.coe_pow,
      Polynomial.coe_X, HahnSeries.ofPowerSeries_X_pow]
  have hsingle (i i' : ℤ) : (HahnSeries.single i (1 : ℚ) : LaurentSeries ℚ) *
      HahnSeries.single i' 1 = HahnSeries.single (i + i') 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hseries : expansionAtOrigin a / expansionAtOrigin b =
      HahnSeries.single ((n : ℤ) - m - j) 1 *
        HahnSeries.ofPowerSeries ℤ ℚ ((p : PowerSeries ℚ) * (g : PowerSeries ℚ)⁻¹) := by
    have hG : (HahnSeries.ofPowerSeries ℤ ℚ (g : PowerSeries ℚ)) *
        HahnSeries.ofPowerSeries ℤ ℚ (g : PowerSeries ℚ)⁻¹ = 1 := by
      rw [← map_mul, PowerSeries.mul_inv_cancel _ (by simpa using hdvd), map_one]
    have hs (i : ℕ) : (HahnSeries.single (i : ℤ) (1 : ℚ) : LaurentSeries ℚ) *
        HahnSeries.single (-(i : ℤ)) 1 = 1 := by
      rw [hsingle, add_neg_cancel]
      rfl
    have ha := congrArg expansionAtOrigin hp
    have hb' := congrArg expansionAtOrigin hg'
    rw [expansionAtOrigin_toLaurent, map_mul, hT] at ha hb'
    rw [hg, Polynomial.coe_mul, map_mul, Polynomial.coe_pow, Polynomial.coe_X,
      HahnSeries.ofPowerSeries_X_pow] at hb'
    have hb0 : expansionAtOrigin b ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hb'
      exact mul_ne_zero (left_ne_zero_of_mul_eq_one (hs j)) (left_ne_zero_of_mul_eq_one hG) hb'
    rw [div_eq_iff hb0]
    rw [map_mul, sub_eq_add_neg, sub_eq_add_neg, ← hsingle, ← hsingle]
    linear_combination (HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.single (-(j : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ ℚ (p : PowerSeries ℚ) *
        HahnSeries.ofPowerSeries ℤ ℚ (g : PowerSeries ℚ)⁻¹) * hb' -
      HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ ℚ (p : PowerSeries ℚ) *
        HahnSeries.ofPowerSeries ℤ ℚ (g : PowerSeries ℚ) *
        HahnSeries.ofPowerSeries ℤ ℚ (g : PowerSeries ℚ)⁻¹ * hs j -
      HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ ℚ (p : PowerSeries ℚ) * hG -
      expansionAtOrigin a * hs m - HahnSeries.single (-(m : ℤ)) 1 * ha
  have hbx (y : ℂˣ) : eval₂ (algebraMap ℚ ℂ) y b =
      (y : ℂ) ^ ((j : ℤ) - n) * Polynomial.eval₂ (algebraMap ℚ ℂ) y g := by
    have hb' := congrArg (eval₂ (algebraMap ℚ ℂ) y) hg'
    rw [eval₂_toLaurent, map_mul, eval₂_T_n, hg, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow] at hb'
    rw [zpow_sub₀ y.ne_zero, div_mul_eq_mul_div, zpow_natCast, zpow_natCast, hb',
      mul_div_cancel_right₀ _ (pow_ne_zero n y.ne_zero)]
  have hgr (y : ℂ) (hy : ‖y‖ < r) : (g.map (algebraMap ℚ ℂ)).eval y ≠ 0 := by
    obtain rfl | hy0 := eq_or_ne y 0
    · rw [← Polynomial.coeff_zero_eq_eval_zero]
      simpa using hdvd
    · have h := hb (Units.mk0 y hy0) hy
      rw [hbx, Units.val_mk0] at h
      rw [Polynomial.eval_map]
      exact right_ne_zero_of_mul h
  have h1 := (hasSum_coeff_div (p.map (algebraMap ℚ ℂ)) _ hgr hx).mul_left
    ((x : ℂ) ^ ((n : ℤ) - m - j))
  have hval : ratio a b x = (x : ℂ) ^ ((n : ℤ) - m - j) *
      ((p.map (algebraMap ℚ ℂ)).eval (x : ℂ) / (g.map (algebraMap ℚ ℂ)).eval (x : ℂ)) := by
    have ha := congrArg (eval₂ (algebraMap ℚ ℂ) x) hp
    rw [eval₂_toLaurent, map_mul, eval₂_T_n] at ha
    have hpow : (x : ℂ) ^ ((n : ℤ) - m - j) * (x : ℂ) ^ m = ((x : ℂ) ^ ((j : ℤ) - n))⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ x.ne_zero, ← zpow_neg]
      congr 1
      ring
    rw [ratio, Polynomial.eval_map, Polynomial.eval_map, ha, hbx, mul_comm (eval₂ _ _ a),
      mul_div_assoc, ← mul_assoc, hpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hval, hseries]
  have hinj : Function.Injective fun i : ℕ ↦ (i : ℤ) + ((n : ℤ) - m - j) := fun i i' h ↦ by
    simpa using h
  refine (hinj.hasSum_iff fun k hk ↦ ?_).1 ?_
  · rw [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe, if_pos, Rat.cast_zero,
      zero_mul]
    by_contra h0
    exact hk ⟨(k - ((n : ℤ) - m - j)).toNat, by simp [Int.toNat_of_nonneg (not_lt.1 h0)]⟩
  · refine h1.congr_fun fun i ↦ ?_
    have hmap : PowerSeries.map (algebraMap ℚ ℂ) (g : PowerSeries ℚ)⁻¹ =
        ((g.map (algebraMap ℚ ℂ) : Polynomial ℂ) : PowerSeries ℂ)⁻¹ := by
      have h0 : PowerSeries.constantCoeff ((g.map (algebraMap ℚ ℂ) : Polynomial ℂ) :
          PowerSeries ℂ) ≠ 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
        simpa using hdvd
      rw [eq_comm, PowerSeries.inv_eq_iff_mul_eq_one h0, Polynomial.polynomial_map_coe, ← map_mul,
        PowerSeries.inv_mul_cancel _ (by simpa using hdvd), map_one]
    rw [Function.comp_apply, HahnSeries.coeff_single_mul, one_mul, add_sub_cancel_right,
      HahnSeries.ofPowerSeries_apply_coeff, Polynomial.polynomial_map_coe, ← hmap, ← map_mul,
      PowerSeries.coeff_map, zpow_add₀ x.ne_zero, zpow_natCast, eq_ratCast]
    ring

/-- A Laurent polynomial other than zero has no zeros near the origin. -/
theorem exists_forall_eval₂_ne_zero {b : ℚ[T;T⁻¹]} (hb : b ≠ 0) :
    ∃ r > 0, ∀ x : ℂˣ, ‖(x : ℂ)‖ < r → eval₂ (algebraMap ℚ ℂ) x b ≠ 0 := by
  obtain ⟨n, g, hg⟩ := exists_T_pow b
  have hg0 : g.map (algebraMap ℚ ℂ) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective]
    rintro rfl
    rw [map_zero, eq_comm, (isUnit_T (n : ℤ)).mul_left_eq_zero] at hg
    exact hb hg
  have hfin : ({x | (g.map (algebraMap ℚ ℂ)).IsRoot x} \ {0}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hg0).sdiff
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl 0 (by simp)
  refine ⟨r, hr, fun x hx h0 ↦ h (mem_ball_zero_iff.2 hx) ⟨?_, x.ne_zero⟩⟩
  have := congrArg (eval₂ (algebraMap ℚ ℂ) x) hg
  rwa [eval₂_toLaurent, map_mul, h0, zero_mul, ← Polynomial.eval_map] at this

/-- Exchanging `T` and `T⁻¹` exchanges the values at `x` and `x⁻¹`. -/
theorem eval₂_invert (a : ℚ[T;T⁻¹]) (x : ℂˣ) :
    eval₂ (algebraMap ℚ ℂ) x (invert a) = eval₂ (algebraMap ℚ ℂ) x⁻¹ a := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n r => rw [map_mul, invert_C, invert_T, eval₂_C_mul_T, eval₂_C_mul_T, inv_zpow']

/-- The formal expansion of `a / b` in `T⁻¹` converges to `a / b` from the last zero of `b` on. -/
theorem hasSum_expansionAtInfinity (a b : ℚ[T;T⁻¹]) {r : ℝ} (hr : 0 < r)
    (hb : ∀ x : ℂˣ, r < ‖(x : ℂ)‖ → eval₂ (algebraMap ℚ ℂ) x b ≠ 0) {x : ℂˣ} (hx : r < ‖(x : ℂ)‖) :
    HasSum (fun k : ℤ ↦
      (((expansionAtOrigin (invert a) / expansionAtOrigin (invert b)).coeff (-k) : ℚ) : ℂ) *
        (x : ℂ) ^ k) (ratio a b x) := by
  have h1 := hasSum_expansionAtOrigin (invert a) (invert b) (r := r⁻¹) (x := x⁻¹) (fun y hy ↦ by
    rw [eval₂_invert]
    refine hb y⁻¹ ?_
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 y.ne_zero) hy) (by
      rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_strictAnti₀ hr hx)
  rw [ratio, eval₂_invert, eval₂_invert, inv_inv] at h1
  refine (((Equiv.neg ℤ).hasSum_iff (a := ratio a b x)).2 h1).congr_fun fun k ↦ ?_
  simp [inv_zpow']

/-- The function `f` has the expansion `∑ c k x ^ k` as `x → 0`. -/
def IsExpansionAtZero (f : ℂˣ → ℂ) (c : ℤ → ℂ) : Prop :=
  ∃ r > 0, ∀ x : ℂˣ, ‖(x : ℂ)‖ < r → HasSum (fun k : ℤ ↦ c k * (x : ℂ) ^ k) (f x)

/-- The function `f` has the expansion `∑ c k x ^ k` as `x → ∞`. -/
def IsExpansionAtInfinity (f : ℂˣ → ℂ) (c : ℤ → ℂ) : Prop :=
  ∃ r, ∀ x : ℂˣ, r < ‖(x : ℂ)‖ → HasSum (fun k : ℤ ↦ c k * (x : ℂ) ^ k) (f x)

/-- The expansion as `x → 0` is given by the formal expansion at the origin. -/
theorem isExpansionAtZero (a b : ℚ[T;T⁻¹]) (hb : b ≠ 0) : IsExpansionAtZero (ratio a b)
    fun k ↦ (((expansionAtOrigin a / expansionAtOrigin b).coeff k : ℚ) : ℂ) :=
  let ⟨r, hr, h⟩ := exists_forall_eval₂_ne_zero hb
  ⟨r, hr, fun _ hx ↦ hasSum_expansionAtOrigin a b h hx⟩

/-- The expansion as `x → ∞` is given by the formal expansion at the origin in `x⁻¹`. -/
theorem isExpansionAtInfinity (a b : ℚ[T;T⁻¹]) (hb : b ≠ 0) :
    IsExpansionAtInfinity (ratio a b) fun k ↦
      (((expansionAtOrigin (invert a) / expansionAtOrigin (invert b)).coeff (-k) : ℚ) : ℂ) := by
  obtain ⟨r, hr, h⟩ := exists_forall_eval₂_ne_zero ((map_ne_zero_iff _ invert.injective).2 hb)
  refine ⟨r⁻¹, fun x hx ↦ hasSum_expansionAtInfinity a b (inv_pos.2 hr) (fun y hy ↦ ?_) hx⟩
  have h1 := h y⁻¹ (by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_lt_of_inv_lt₀ hr hy)
  rwa [eval₂_invert, inv_inv] at h1

/-- A series in both directions that converges to a function on a circle is determined by it. -/
theorem coeff_unique {f : ℂˣ → ℂ} {c c' : ℤ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x : ℂˣ, ‖(x : ℂ)‖ = ρ → HasSum (fun k : ℤ ↦ c k * (x : ℂ) ^ k) (f x))
    (h' : ∀ x : ℂˣ, ‖(x : ℂ)‖ = ρ → HasSum (fun k : ℤ ↦ c' k * (x : ℂ) ^ k) (f x)) : c = c' := by
  classical
  let F (x : ℂ) : ℂ := if hx : x = 0 then 0 else f (Units.mk0 x hx)
  have key (d : ℤ → ℂ)
      (hd : ∀ x : ℂˣ, ‖(x : ℂ)‖ = ρ → HasSum (fun k : ℤ ↦ d k * (x : ℂ) ^ k) (f x)) (k : ℤ) :
      (∮ x in C(0, ρ), x ^ (-k - 1) * F x) = 2 * π * I * d k :=
    circleIntegral_zpow_mul_eq hρ (fun x hx ↦ by
      have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hx ▸ hρ.ne')
      simpa [F, hx0] using hd (Units.mk0 x hx0) hx) k
  funext k
  exact mul_left_cancel₀ two_pi_I_ne_zero ((key c h k).symm.trans (key c' h' k))

/-- A function has one expansion as `x → 0`. -/
theorem IsExpansionAtZero.unique {f : ℂˣ → ℂ} {c c' : ℤ → ℂ} (h : IsExpansionAtZero f c)
    (h' : IsExpansionAtZero f c') : c = c' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  obtain ⟨ρ, hρ, hlt⟩ := exists_between (lt_min hr hr')
  exact coeff_unique hρ (fun x hx ↦ h x (hx.trans_lt (hlt.trans_le (min_le_left _ _))))
    fun x hx ↦ h' x (hx.trans_lt (hlt.trans_le (min_le_right _ _)))

/-- A function has one expansion as `x → ∞`. -/
theorem IsExpansionAtInfinity.unique {f : ℂˣ → ℂ} {c c' : ℤ → ℂ} (h : IsExpansionAtInfinity f c)
    (h' : IsExpansionAtInfinity f c') : c = c' := by
  obtain ⟨r, h⟩ := h
  obtain ⟨r', h'⟩ := h'
  obtain ⟨ρ, hlt⟩ := exists_gt (max 0 (max r r'))
  rw [max_lt_iff, max_lt_iff] at hlt
  exact coeff_unique hlt.1 (fun x hx ↦ h x (hlt.2.1.trans_eq hx.symm))
    fun x hx ↦ h' x (hlt.2.2.trans_eq hx.symm)

/-- **The balanced expansion of `a / b` is the average of the expansions of the function `a / b` as
`x → 0` and as `x → ∞`**, coefficient by coefficient. -/
theorem balancedExpansion_eq_average {a b : ℚ[T;T⁻¹]} (hb : b ≠ 0) {c d : ℤ → ℂ}
    (hc : IsExpansionAtZero (ratio a b) c) (hd : IsExpansionAtInfinity (ratio a b) d) (k : ℤ) :
    (balancedExpansion a b k : ℂ) = (c k + d k) / 2 := by
  rw [hc.unique (isExpansionAtZero a b hb), hd.unique (isExpansionAtInfinity a b hb),
    balancedExpansion]
  push_cast
  rfl

end Checks.LaurentExpansion
