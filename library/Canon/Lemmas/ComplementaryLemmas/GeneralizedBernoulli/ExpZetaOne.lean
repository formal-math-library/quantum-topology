import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# The exponential zeta function at one

For `x` not an integer, the analytic continuation of `∑ e(m x) / m ^ s` has the value
`-log (1 - e(x))` at `s = 1`.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.expZeta_one`: this formula.
* `ComplementaryLemmas.GeneralizedBernoulli.expZeta_add_neg`: the values at positive integers `n`, summed
  over `x` and `-x` with the sign `(-1) ^ n`, are values of Bernoulli polynomials.
-/

open Complex Set Filter MeasureTheory HurwitzZeta Asymptotics Finset

open scoped Topology Nat

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {w : ℂ}

/-- The numbers `1 - w r`, for `w ≠ 1` on the unit circle and `0 ≤ r ≤ 1`, have positive real
part. -/
theorem re_one_sub_pos (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 < (1 - w * r).re := by
  have hre : w.re < 1 := by
    refine lt_of_le_of_ne (hw ▸ re_le_norm w) fun h => hw1 ?_
    have him : w.im = 0 := by
      have := Complex.sq_norm w
      rw [hw, normSq_apply, h] at this
      nlinarith
    exact Complex.ext h him
  rw [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_pos]
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · exact (mul_lt_of_lt_one_left h0 hre).trans_le h1

/-- The numbers `exp (-t)` for `0 ≤ t` lie between zero and one. -/
theorem re_one_sub_exp_pos (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < (1 - w * (Real.exp (-t) : ℝ)).re :=
  re_one_sub_pos hw hw1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))

/-- The sum of the series `∑ w ^ m e ^ (-m t)` over `m > 0`. -/
noncomputable def expSum (w : ℂ) (t : ℝ) : ℂ :=
  w * (Real.exp (-t) : ℝ) / (1 - w * (Real.exp (-t) : ℝ))

/-- The sum of the series is the derivative of `log (1 - w e ^ (-t))`. -/
theorem hasDerivAt_log (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => log (1 - w * (Real.exp (-t) : ℝ))) (expSum w t) t := by
  have h : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (-(Real.exp (-t) : ℝ) : ℂ) t := by
    have := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
    simpa using this
  have h' := ((h.const_mul w).const_sub 1).clog_real (Or.inl (re_one_sub_exp_pos hw hw1 ht))
  rwa [mul_neg, neg_neg] at h'

/-- The sum of the series is continuous for `0 ≤ t`. -/
theorem continuousOn_expSum (hw : ‖w‖ = 1) (hw1 : w ≠ 1) : ContinuousOn (expSum w) (Ici 0) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht h => ?_
  exact (re_one_sub_exp_pos hw hw1 ht).ne' (by rw [h, zero_re])

/-- The sum of the series at `t > 0`. -/
theorem hasSum_expSum (hw : ‖w‖ = 1) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => w ^ (m + 1) * (Real.exp (-((m + 1 : ℕ) : ℝ) * t) : ℝ)) (expSum w t) := by
  have hlt : ‖w * (Real.exp (-t) : ℝ)‖ < 1 := by
    rw [norm_mul, hw, one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (neg_neg_of_pos ht)
  refine ((hasSum_geometric_of_norm_lt_one hlt).mul_left (w * (Real.exp (-t) : ℝ))).congr_fun
    fun m => ?_
  rw [← pow_succ', mul_pow, ← ofReal_pow, ← Real.exp_nat_mul, neg_mul, mul_neg]

/-- The Mellin transform of the sum of the series. -/
theorem hasSum_mellin_expSum (hw : ‖w‖ = 1) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => Gamma s * w ^ (m + 1) / ((m + 1 : ℕ) : ℂ) ^ s) (mellin (expSum w) s) := by
  have h := hasSum_mellin (a := fun m : ℕ => w ^ (m + 1)) (p := fun m : ℕ => ((m + 1 : ℕ) : ℝ))
    (F := expSum w) (s := s) (fun m => Or.inr (Nat.cast_pos.2 m.succ_pos)) (one_pos.trans hs)
    (fun t ht => hasSum_expSum hw ht) ?_
  · simpa only [ofReal_natCast] using h
  · simp only [norm_pow, hw, one_pow]
    exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)

/-- The sum of the series decays exponentially. -/
theorem isBigO_expSum (w : ℂ) : expSum w =O[atTop] fun t => Real.exp (-1 * t) := by
  have h0 : Tendsto (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero).ofReal
    simpa using this
  have h1 : Tendsto (fun t : ℝ => w / (1 - w * (Real.exp (-t) : ℝ))) atTop (𝓝 (w / (1 - w * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)) (by simp)
  have h2 : (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) =O[atTop] fun t => Real.exp (-1 * t) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun t => by
      rw [norm_real, one_mul, neg_one_mul])
  refine ((h1.isBigO_one ℝ).mul h2).congr (fun t => ?_) fun t => one_mul _
  rw [expSum, div_mul_eq_mul_div]

/-- The sum of the series is bounded near zero. -/
theorem isBigO_expSum_zero (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    expSum w =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  have h : Tendsto (expSum w) (𝓝[>] 0) (𝓝 (expSum w 0)) :=
    ((continuousOn_expSum hw hw1) 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine (h.isBigO_one ℝ).congr_right fun t => ?_
  rw [neg_zero, Real.rpow_zero]

/-- The integral of the sum of the series is `-log (1 - w)`. -/
theorem mellin_expSum_one (hw : ‖w‖ = 1) (hw1 : w ≠ 1) : mellin (expSum w) 1 = -log (1 - w) := by
  have hloc : LocallyIntegrableOn (expSum w) (Ioi 0) :=
    ((continuousOn_expSum hw hw1).mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi
  have hint : IntegrableOn (expSum w) (Ioi 0) := by
    have := mellinConvergent_of_isBigO_rpow_exp one_pos hloc (isBigO_expSum w)
      (isBigO_expSum_zero hw hw1) (s := 1) (by simp)
    simpa [MellinConvergent] using this
  have hlim : Tendsto (fun t : ℝ => log (1 - w * (Real.exp (-t) : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).ofReal
      simpa using this
    have h1 := (h0.const_mul w).const_sub 1
    rw [mul_zero, sub_zero] at h1
    have := (continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp h1
    rwa [log_one] at this
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t ht => hasDerivAt_log hw hw1 ht) hint hlim
  simpa [mellin] using this

/-- The value at one of the exponential zeta function at `x` is `-log (1 - e(x))`. -/
theorem expZeta_one {x : ℝ} (hx : (x : UnitAddCircle) ≠ 0) :
    expZeta x 1 = -log (1 - cexp (2 * Real.pi * I * x)) := by
  set w := cexp (2 * Real.pi * I * x) with hw_def
  have hw : ‖w‖ = 1 := by
    rw [hw_def, show 2 * Real.pi * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have hw1 : w ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    refine hx ?_
    have : (x : ℂ) = n := by
      rw [mul_comm (n : ℂ)] at hn
      exact mul_left_cancel₀ Complex.two_pi_I_ne_zero hn
    have hxn : x = n := by exact_mod_cast this
    rw [hxn, AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  have hmel : ∀ s : ℂ, 1 < s.re → mellin (expSum w) s = Gamma s * expZeta x s := by
    intro s hs
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_expZeta_of_one_lt_re x hs)
    rw [sum_range_one, Nat.cast_zero, zero_cpow (ne_zero_of_one_lt_re hs), div_zero, sub_zero] at h
    refine (hasSum_mellin_expSum hw hs).unique ((h.mul_left (Gamma s)).congr_fun fun m => ?_)
    rw [hw_def, ← Complex.exp_nat_mul, mul_div_assoc, mul_comm ((m + 1 : ℕ) : ℂ)]
  have hlim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hloc : LocallyIntegrableOn (expSum w) (Ioi 0) :=
    ((continuousOn_expSum hw hw1).mono Ioi_subset_Ici_self).locallyIntegrableOn measurableSet_Ioi
  have h1 : Tendsto (fun t : ℝ => mellin (expSum w) t) (𝓝[>] 1) (𝓝 (mellin (expSum w) 1)) :=
    (mellin_differentiableAt_of_isBigO_rpow_exp one_pos hloc (isBigO_expSum w)
      (isBigO_expSum_zero hw hw1) (by simp)).continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun t : ℝ => Gamma t * expZeta x t) (𝓝[>] 1) (𝓝 (Gamma 1 * expZeta x 1)) :=
    (((differentiableAt_Gamma 1 fun m h => by
      have := congrArg re h
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt.mul
      (differentiableAt_expZeta x 1 (Or.inr hx)).continuousAt).tendsto).comp hlim
  have := tendsto_nhds_unique_of_eventuallyEq h1 h2 (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hmel t (by simpa using ht))
  rw [mellin_expSum_one hw hw1, Gamma_one, one_mul] at this
  exact this.symm

/-- The argument of `1 - e(x)` for `x` between zero and one. -/
theorem arg_one_sub_exp {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    arg (1 - cexp (2 * Real.pi * I * x)) = Real.pi * x - Real.pi / 2 := by
  have hpi := Real.pi_pos
  have hsin : 0 < 2 * Real.sin (Real.pi * x) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith))
  have e : 1 - cexp (2 * Real.pi * I * x) = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) *
      (Complex.cos (Real.pi * x - Real.pi / 2 : ℝ) +
        Complex.sin (Real.pi * x - Real.pi / 2 : ℝ) * I) := by
    rw [show 2 * Real.pi * I * (x : ℂ) = 2 * (Real.pi * x) * I by ring, exp_mul_I, cos_two_mul,
      sin_two_mul, ofReal_sub, ofReal_div, ofReal_ofNat, Complex.cos_sub_pi_div_two,
      Complex.sin_sub_pi_div_two]
    push_cast
    linear_combination (-2 : ℂ) * Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * x)
  rw [e]
  exact arg_mul_cos_add_sin_mul_I hsin ⟨by nlinarith, by nlinarith⟩

/-- The values at one of the exponential zeta functions at `x` and `-x`. -/
theorem expZeta_one_sub_neg {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    expZeta x 1 - expZeta (-x : UnitAddCircle) 1 = -(2 * Real.pi * I) * (x - 1 / 2) := by
  have hx : (x : UnitAddCircle) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    rw [zsmul_one] at hn
    have h0' : (0 : ℝ) < n := hn ▸ h0
    have h1' : (n : ℝ) < 1 := hn ▸ h1
    have : 0 < n := by exact_mod_cast h0'
    have : n < 1 := by exact_mod_cast h1'
    lia
  have hx' : ((-x : ℝ) : UnitAddCircle) ≠ 0 := by rwa [AddCircle.coe_neg, neg_ne_zero]
  have harg := arg_one_sub_exp h0 h1
  have hconj : 1 - cexp (2 * Real.pi * I * (-x : ℝ)) =
      (starRingEnd ℂ) (1 - cexp (2 * Real.pi * I * x)) := by
    rw [map_sub, map_one, ← exp_conj]
    simp [map_ofNat (starRingEnd ℂ) 2]
  rw [← AddCircle.coe_neg, expZeta_one hx, expZeta_one hx', hconj, log_conj]
  · rw [show ∀ z : ℂ, -z - -(starRingEnd ℂ) z = -(z - (starRingEnd ℂ) z) from fun z => by ring,
      sub_conj, log_im, harg]
    push_cast
    ring
  · rw [harg]
    nlinarith [Real.pi_pos]

/-- **The values at a positive integer `n`** of the exponential zeta functions at `x` and `-x`,
added with the sign `(-1) ^ n`: up to a factor, the value at `x` of the Bernoulli polynomial. -/
theorem expZeta_add_neg {n : ℕ} (hn : n ≠ 0) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    expZeta x n + (-1) ^ n * expZeta (-x : UnitAddCircle) n =
      -(2 * Real.pi * I) ^ n / n ! * Polynomial.aeval (x : ℂ) (Polynomial.bernoulli n) := by
  have e : ∀ n, Polynomial.aeval (x : ℂ) (Polynomial.bernoulli n) = (bernoulliFun n x : ℂ) := by
    intro n
    rw [bernoulliFun, Polynomial.eval_map_algebraMap]
    exact Polynomial.aeval_algebraMap_apply ℂ x _
  rw [e]
  rcases (Nat.one_le_iff_ne_zero.2 hn).eq_or_lt with rfl | hn1
  · have := expZeta_one_sub_neg h0 h1
    rw [bernoulliFun_one, Nat.cast_one]
    push_cast
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    linear_combination this
  · have hs : 1 < (n : ℂ).re := by simpa using hn1
    have h := hasSum_one_div_nat_pow_mul_fourier hn1 ⟨h0.le, h1.le⟩
    have h' := (hasSum_expZeta_of_one_lt_re x hs).add
      ((hasSum_expZeta_of_one_lt_re (-x) hs).mul_left ((-1) ^ n))
    rw [AddCircle.coe_neg] at h'
    refine h'.unique (h.congr_fun fun m => ?_)
    rw [fourier_coe_apply, fourier_coe_apply, cpow_natCast]
    push_cast
    rw [div_one, div_one, mul_right_comm _ (m : ℂ), show 2 * (Real.pi : ℂ) * I * -m * x =
      2 * Real.pi * I * -x * m by ring]
    ring

end ComplementaryLemmas.GeneralizedBernoulli
