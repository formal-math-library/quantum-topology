/-
Pringsheim's theorem for a function that is analytic along the positive ray.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Positivity

/-!
# Power series with nonnegative coefficients

* `ConjectureProofs.GukovManolescu.summable_of_analyticAt_ray`: if a function that is analytic
  at every point of `[0, ∞)` has a Taylor series at `0` with nonnegative coefficients, then that
  series converges everywhere.
-/

open Filter Topology Metric
open scoped ComplexOrder ENNReal NNReal

namespace ConjectureProofs.GukovManolescu

variable {β : ℕ → ℝ} {G : ℂ → ℂ}

/-- The series with the coefficients `β`. -/
private noncomputable def seriesOf (β : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun k => (β k : ℂ)

/-- The radius is at least every number at which the series converges. -/
private theorem le_radius (hβ : ∀ k, 0 ≤ β k) {u : ℝ≥0}
    (h : Summable fun k => β k * (u : ℝ) ^ k) : (u : ℝ≥0∞) ≤ (seriesOf β).radius := by
  refine FormalMultilinearSeries.le_radius_of_summable _ (h.congr fun k => ?_)
  rw [seriesOf, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hβ k)]

/-- The derivatives at `0` of a function with given Taylor series. -/
private theorem iteratedDeriv_eq {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (n : ℕ) :
    iteratedDeriv n f 0 = n.factorial * a n := by
  have h' := (h.analyticAt).hasFPowerSeriesAt
  have he := h.eq_formalMultilinearSeries h'
  have hn := congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he) n
  beta_reduce at hn
  rw [hn, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

/-- **Pringsheim's theorem along the ray.** -/
theorem summable_of_analyticAt_ray (hβ : ∀ k, 0 ≤ β k)
    (hG : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ fun k => (β k : ℂ)) 0)
    (han : ∀ u : ℝ, 0 ≤ u → AnalyticAt ℂ G u) {u : ℝ} (hu : 0 ≤ u) :
    Summable fun k => β k * u ^ k := by
  by_contra hcon
  set S := {v : ℝ | 0 ≤ v ∧ Summable fun k => β k * v ^ k} with hS
  have hdown : ∀ v ∈ S, ∀ w, 0 ≤ w → w ≤ v → w ∈ S := fun v hv w hw hwv =>
    ⟨hw, hv.2.of_nonneg_of_le (fun k => mul_nonneg (hβ k) (pow_nonneg hw k))
      fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hwv k) (hβ k)⟩
  have hbdd : BddAbove S := ⟨u, fun v hv => le_of_not_gt fun h => hcon (hdown v hv u hu h.le).2⟩
  -- some positive number is in the set
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ∈ S := by
    obtain ⟨ρ, hρ⟩ := hG
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hρ.r_pos
    refine ⟨r, by exact_mod_cast hr0, r.coe_nonneg, ?_⟩
    have := (seriesOf β).summable_norm_mul_pow (r := r) (hr.trans_le hρ.r_le)
    refine this.congr fun k => ?_
    rw [seriesOf, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hβ k)]
  set R := sSup S with hR
  have hR0 : 0 < R := hr0.trans_le (le_csSup hbdd hr)
  have hlt : ∀ v : ℝ, 0 ≤ v → v < R → v ∈ S := fun v hv hvR => by
    obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup ⟨r, hr⟩ hvR
    exact hdown w hw v hv hvw.le
  -- the sum of the series in the disc of radius `R`
  set p := seriesOf β with hp
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun v hv => ?_
    refine le_radius hβ (hlt v v.coe_nonneg ?_).2
    have := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).1 hv
    simpa using this
  have hpos : 0 < p.radius := lt_of_lt_of_le (by simpa using hR0) hrad
  have hF : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hpos
  have hFan : ∀ z ∈ ball (0 : ℂ) R, AnalyticAt ℂ p.sum z := fun z hz =>
    hF.analyticAt_of_mem (eball_subset_eball hrad (by rwa [eball_ofReal]))
  -- `G` is differentiable around `R`
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff_ball.1 (han R hR0.le).eventually_analyticAt
  set δ := min (ε / 4) (R / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδR : δ ≤ R / 2 := min_le_right _ _
  set x : ℝ := R - δ with hx
  have hx0 : 0 < x := by linarith
  have hxball : (x : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    linarith
  have hGball : DifferentiableOn ℂ G (ball (x : ℂ) (3 * δ)) := fun z hz => by
    refine (hεG z ?_).differentiableAt.differentiableWithinAt
    rw [mem_ball, Complex.dist_eq] at hz ⊢
    have : ‖(x : ℂ) - (R : ℂ)‖ = δ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hx,
        show R - δ - R = -δ by ring, abs_neg, abs_of_pos hδ0]
    calc ‖z - (R : ℂ)‖ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ) - (R : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 3 * δ + δ := by linarith
      _ ≤ ε := by linarith
  -- the sum agrees with `G` near `x`
  have hev : p.sum =ᶠ[𝓝 (x : ℂ)] G := by
    set s : Set ℂ := Complex.ofReal '' Set.Ico 0 R with hs
    have hsF : AnalyticOnNhd ℂ p.sum s := by
      rintro _ ⟨v, hv, rfl⟩
      refine hFan _ ?_
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
      exact hv.2
    have hsG : AnalyticOnNhd ℂ G s := by
      rintro _ ⟨v, hv, rfl⟩
      exact han v hv.1
    have heq : Set.EqOn p.sum G s :=
      hsF.eqOn_of_preconnected_of_eventuallyEq hsG
        (isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn)
        (z₀ := 0) ⟨0, ⟨le_rfl, hR0⟩, Complex.ofReal_zero⟩ (by
          have h1 : HasFPowerSeriesAt (p.sum - G) (0 : FormalMultilinearSeries ℂ ℂ ℂ) 0 := by
            simpa [hp, seriesOf] using hF.hasFPowerSeriesAt.sub hG
          exact h1.eventually_eq_zero.mono fun z hz => sub_eq_zero.1 hz)
    refine ((hFan _ hxball).frequently_eq_iff_eventually_eq (han x hx0.le)).1 ?_
    have ht : Tendsto (fun n : ℕ => ((x - x / (n + 2) : ℝ) : ℂ)) atTop (𝓝[≠] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n h => ?_⟩
      · refine (Complex.continuous_ofReal.tendsto x).comp ?_
        have h0 : Tendsto (fun n : ℕ => x / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := x)).sub h0
      · have h' : x - x / (n + 2) = x := Complex.ofReal_inj.1 h
        have : 0 < x / ((n : ℝ) + 2) := by positivity
        linarith
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    refine heq ⟨_, ⟨?_, ?_⟩, rfl⟩
    · have : x / ((n : ℝ) + 2) ≤ x := div_le_self hx0.le
        (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith
    · have : 0 < x / ((n : ℝ) + 2) := by positivity
      linarith
  -- the partial sums at `x + 2 δ` are bounded by the value of `G`
  have key : ∀ K : ℕ, (∑ k ∈ Finset.range K, (β k : ℂ) * ((x + 2 * δ : ℝ) : ℂ) ^ k) ≤
      G ((x + 2 * δ : ℝ) : ℂ) := by
    intro K
    set P : ℂ → ℂ := fun z => ∑ k ∈ Finset.range K, (β k : ℂ) * z ^ k with hP
    have hPd : Differentiable ℂ P := Differentiable.fun_sum fun k _ => by fun_prop
    set D : ℂ → ℂ := fun z => p.sum z - P z with hD
    have hDd : DifferentiableOn ℂ D (ball 0 R) := fun z hz =>
      ((hFan z hz).differentiableAt.sub (hPd z)).differentiableWithinAt
    have hD0 : ∀ n, 0 ≤ iteratedDeriv n D 0 := by
      intro n
      have h1 : ContDiffAt ℂ n p.sum 0 := hF.hasFPowerSeriesAt.analyticAt.contDiffAt
      have h2 : ContDiffAt ℂ n P 0 := hPd.contDiff.contDiffAt
      rw [show D = p.sum - P from rfl, iteratedDeriv_sub h1 h2,
        iteratedDeriv_eq (a := fun k => (β k : ℂ)) hF.hasFPowerSeriesAt, hP,
        iteratedDeriv_fun_sum fun k _ => by fun_prop]
      have h3 : ∀ k, iteratedDeriv n (fun z : ℂ => (β k : ℂ) * z ^ k) 0 =
          if n = k then (n.factorial : ℂ) * β k else 0 := by
        intro k
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        rcases eq_or_ne n k with rfl | h
        · simp [mul_comm]
        · simp [h]
      rw [Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_ite_eq]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]
        exact_mod_cast mul_nonneg (Nat.cast_nonneg n.factorial) (hβ n)
    have hDx : ∀ j, iteratedDeriv j P x ≤ iteratedDeriv j G x := by
      intro j
      have h1 : 0 ≤ iteratedDeriv j D (x : ℂ) := by
        refine DifferentiableOn.nonneg_of_iteratedDeriv_nonneg (c := 0) ?_ (fun m => ?_) ?_ hxball
        · intro z hz
          have hA : AnalyticOnNhd ℂ D (ball 0 R) := hDd.analyticOnNhd isOpen_ball
          rw [iteratedDeriv_eq_iterate]
          exact (hA.iterated_deriv j z hz).differentiableAt.differentiableWithinAt
        · have : iteratedDeriv m (iteratedDeriv j D) = iteratedDeriv (m + j) D := by
            simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
          rw [this]
          exact hD0 _
        · exact_mod_cast hx0.le
      have h2 : iteratedDeriv j D (x : ℂ) = iteratedDeriv j G x - iteratedDeriv j P x := by
        have hd : D =ᶠ[𝓝 (x : ℂ)] G - P := hev.mono fun z hz => by
          simp [hD, hz]
        rw [hd.iteratedDeriv_eq j, iteratedDeriv_sub (han x hx0.le).contDiffAt
          hPd.contDiff.contDiffAt]
      rw [h2, sub_nonneg] at h1
      exact h1
    have hy : ((x + 2 * δ : ℝ) : ℂ) ∈ ball (x : ℂ) (3 * δ) := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith
    refine hasSum_le (fun j => ?_) (Complex.hasSum_taylorSeries_on_ball hPd.differentiableOn hy)
      (Complex.hasSum_taylorSeries_on_ball hGball hy)
    simp only [smul_eq_mul, ← Complex.ofReal_sub, add_sub_cancel_left]
    have hc : (0 : ℂ) ≤ (j.factorial : ℂ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact_mod_cast inv_nonneg.2 (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDx j) ?_) hc
    exact_mod_cast pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * δ) j
  have hmem : x + 2 * δ ∈ S := by
    refine ⟨by linarith, summable_of_sum_range_le (c := (G ((x + 2 * δ : ℝ) : ℂ)).re)
      (fun k => mul_nonneg (hβ k) (pow_nonneg (by linarith) k)) fun K => ?_⟩
    have := (Complex.le_def.1 (key K)).1
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
      at this
    exact this
  have := le_csSup hbdd hmem
  linarith

end ConjectureProofs.GukovManolescu
