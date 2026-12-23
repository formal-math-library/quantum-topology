import Canon.KnotResurgence.Stokes
import Canon.Analysis.BorelSummation.Sanity
import Canon.Lemmas.Supplements.KnotResurgence.TwistedExponents
import Canon.Lemmas.KnotResurgence.LogLaplace
import Canon.Lemmas.KnotResurgence.SquareLaplace
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Canon.Lemmas.KnotResurgence.GeometricSum
import Canon.Lemmas.ComplementaryLemmas.StirlingStokes
import Canon.Lemmas.KnotResurgence.Horodisc

/-!
# Tests: Stokes constants and Stokes matrices

* lateral limits are unique, extend the lateral Borel sums and need not exist;
* singular points match the ratios of the exponential prefactors and translations by `2 π i k`;
* a constant series has Stokes constants `0` and no others;
* the Borel transforms continue along the rays without singular points, and the series of a finite
  family are resurgent;
* the Stokes matrices multiply the constants in the order of the rays, each next one taken at the
  index that the previous one reaches;
* constant series jump by the identity across either half-plane, multiples by `q̃` by `q̃`;
* the sums continued to a horodisc are unique, and they are compared near `0` only: a series whose
  sum has a pole in the half-plane still jumps by the identity;
* a series whose Borel transform has a logarithmic branch point at `1` has Stokes constant
  `2 π i` there, with positive sign;
* with a branch point at `-1` the Stokes matrices connect the sums across the two half-planes,
  and the identity does not across the lower one;
* for the powers of a series two singular points lie on one ray: its jump takes the lower sums of
  the other members, and its Stokes matrix no products of steps along the ray;
* multiplying the members by powers of `q̃` shifts the numbers of the Stokes constants.
-/

noncomputable section

open Complex Filter MeasureTheory

open scoped Real Topology

namespace Resurgence.StokesSanity

open PowerSeries PowerSeries.BorelSummationSanity ExponentialFamily

theorem hasLateralLimit_of_eventually {f : PowerSeries ℂ} {τ s : ℂ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ᶠ θ in l, HasBorelSumAlong f τ θ s) : HasLateralLimit f τ l s := by
  refine ⟨(h.mono fun θ hθ => ⟨s, hθ⟩).frequently, fun ε hε => ?_⟩
  filter_upwards [h] with θ hθ s' hs'
  rwa [hasBorelSumAlong_unique hs' hθ, sub_self, norm_zero]

/-- Resurgence is continuation outside some closed discrete set. -/
theorem isResurgent_iff_exists_continuesOutside (f : PowerSeries ℂ) :
    IsResurgent f ↔ ∃ Ω : Set ℂ, IsClosed Ω ∧ IsDiscrete Ω ∧ f.ContinuesOutside Ω :=
  ⟨fun ⟨hr, Ω, hc, hd, h⟩ => ⟨Ω, hc, hd, hr, h⟩, fun ⟨Ω, hc, hd, hr, h⟩ => ⟨hr, Ω, hc, hd, h⟩⟩

/-- A lateral Borel sum is a lateral limit. -/
theorem hasLateralLimit_of_hasUpperLateralBorelSum {f : PowerSeries ℂ} {τ s : ℂ}
    (h : HasUpperLateralBorelSum f τ s) : HasLateralLimit f τ (𝓝[>] 0) s :=
  hasLateralLimit_of_eventually h

theorem hasLateralLimit_of_hasLowerLateralBorelSum {f : PowerSeries ℂ} {τ s : ℂ}
    (h : HasLowerLateralBorelSum f τ s) : HasLateralLimit f τ (𝓝[<] 0) s :=
  hasLateralLimit_of_eventually h

theorem hasLateralLimit_unique {f : PowerSeries ℂ} {τ s s' : ℂ} {l : Filter ℝ}
    (h : HasLateralLimit f τ l s) (h' : HasLateralLimit f τ l s') : s = s' := by
  by_contra hne
  have hpos : 0 < ‖s - s'‖ / 2 := by
    have := sub_ne_zero.mpr hne
    positivity
  obtain ⟨θ, ⟨x, hx⟩, h1, h2⟩ :=
    (h.1.and_eventually ((h.2 _ hpos).and (h'.2 _ hpos))).exists
  have h3 := norm_sub_le_norm_sub_add_norm_sub s x s'
  rw [norm_sub_rev s x] at h3
  linarith [h1 x hx, h2 x hx]

theorem hasLateralLimit_const (a τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (PowerSeries.C a) τ l a := by
  refine hasLateralLimit_of_eventually (Filter.Eventually.filter_mono hl ?_)
  have hc : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < Real.cos θ :=
    continuous_const.continuousAt.eventually_lt Real.continuous_cos.continuousAt (by simp)
  filter_upwards [hc] with θ hθ
  simpa using hasBorelSumAlong_linear a 0 τ θ hθ

/-- At the pole of the geometric series the upper limit is `i` and there is no lower one. -/
theorem hasLateralLimit_geometric :
    HasLateralLimit (geometric 1) (1 + I) (𝓝[>] 0) I ∧
      ¬ HasLateralLimit (geometric 1) (1 + I) (𝓝[<] 0) I := by
  refine ⟨hasLateralLimit_of_eventually hasUpperLateralBorelSum_geometric, fun h => ?_⟩
  obtain ⟨θ, ⟨s, hs⟩, hθ⟩ :=
    (h.1.and_eventually (Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos))).exists
  have h1 := ((hasBorelSumAlong_geometric_iff _ _ θ s (by simp)).mp hs).1
  rw [re_circle_mul_neg_I] at h1
  exact (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1).not_gt h1

theorem not_hasBorelSumAlong_one {τ s : ℂ} {θ : ℝ} (hθ : Real.cos θ < 0) :
    ¬ HasBorelSumAlong (1 : PowerSeries ℂ) τ θ s := by
  rintro ⟨g, hg, hga, hgs⟩
  have h1 : HasFPowerSeriesAt (fun _ => (1 : ℂ)) (borelSeries (1 : PowerSeries ℂ)) 0 := by
    simpa using hasFPowerSeriesAt_linear 1 0
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hu0 : u ≠ 0 := Circle.coe_ne_zero _
  refine not_tendsto_exp_neg_mul hu0 ?_ (1 - s)
    ((hgs.const_sub 1).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => ?_))
  · rw [hu, Circle.coe_exp, exp_ofReal_mul_I_re]; exact hθ.le
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -exp (-(t * u))) (u * exp (-(t * u))) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
    exact h2.neg.cexp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hint : (∫ t in (0 : ℝ)..R, u * exp (-(t * u)) * g (t * u * τ)) =
      ∫ t in (0 : ℝ)..R, u * exp (-(t * u)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hR] at ht
    have h3 := continuation_eq (v := u * τ) hg h1 (Set.Ici 0) isPreconnected_Ici Set.self_mem_Ici
      (fun t ht => by rw [← mul_assoc]; exact hga t ht) (fun t _ => analyticAt_const) t ht.1
    rw [← mul_assoc] at h3
    simp only [h3, mul_one]
  rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

/-- Where no nearby direction has a sum there is no lateral limit. -/
theorem not_hasLateralLimit_opposite :
    ¬ HasLateralLimit (1 : PowerSeries ℂ) 1 (𝓝 π) 0 := by
  intro h
  have hc : ∀ᶠ θ in 𝓝 π, Real.cos θ < 0 :=
    Real.continuous_cos.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨θ, ⟨s, hs⟩, hθ⟩ := (h.1.and_eventually hc).exists
  exact not_hasBorelSumAlong_one hθ hs

/-- Directions without a sum may accumulate: near the edge of its half-plane of convergence the
series `1` has the limit `1`, although the directions beyond the edge have no sum. -/
theorem hasLateralLimit_half : HasLateralLimit (1 : PowerSeries ℂ) 1 (𝓝[≠] (π / 2)) 1 := by
  have hbelow : ∀ᶠ θ in 𝓝[<] (π / 2), HasBorelSumAlong (1 : PowerSeries ℂ) 1 θ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(π / 2) < π / 2)] with θ hθ
    simpa using hasBorelSumAlong_linear 1 0 1 θ (Real.cos_pos_of_mem_Ioo hθ)
  have habove : ∀ᶠ θ in 𝓝[>] (π / 2), ∀ s, ¬ HasBorelSumAlong (1 : PowerSeries ℂ) 1 θ s := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_pos] : π / 2 < π + π / 2)] with θ hθ s
    exact not_hasBorelSumAlong_one (Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 hθ.2)
  refine ⟨(hbelow.mono fun θ h => ⟨1, h⟩).frequently.filter_mono (nhdsLT_le_nhdsNE _),
    fun ε hε => ?_⟩
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨hbelow.mono fun θ h s hs => by rwa [hasBorelSumAlong_unique hs h, sub_self, norm_zero],
    habove.mono fun θ h s hs => absurd hs (h s)⟩

/-- `exp (-ι/τ)` is the ratio of the prefactor of `q̃^k Φ_σ'` to that of `Φ_σ`. -/
theorem exp_singularPoint {J : Type*} (F : ExponentialFamily J) (σ σ' : J) (k : ℤ) (τ : ℂ) :
    exp (F.action σ / (2 * π * I * τ)) * exp (-F.singularPoint σ σ' k / τ) =
      exp (-2 * π * I / τ) ^ k * exp (F.action σ' / (2 * π * I * τ)) := by
  rw [← exp_int_mul, ← exp_add, ← exp_add, singularPoint]
  congr 1
  ring

/-- Two members with exponents `0` and `2 π i`, both with the series `1`. -/
def pair : ExponentialFamily (Fin 2) where
  action := ![0, 2 * π * I]
  series _ := 1

theorem singularPoint_pair (k : ℤ) :
    pair.singularPoint 0 1 k = -1 + 2 * π * I * k ∧
    pair.singularPoint 1 0 k = 1 + 2 * π * I * k ∧
    pair.singularPoint 1 1 k = 2 * π * I * k ∧
    pair.singularPoint 0 0 k = 2 * π * I * k := by
  have h : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  simp [singularPoint, pair]

/-- Members may share an exponent. -/
theorem exists_family_equal_actions :
    ∃ F : ExponentialFamily (Fin 2), F.action 0 = F.action 1 ∧ F.series 0 ≠ F.series 1 :=
  ⟨⟨fun _ => 0, ![1, 0]⟩, rfl, by simp⟩

/-- A series may begin above the constant term. -/
theorem exists_family_series_X :
    ∃ F : ExponentialFamily Unit, F.series () = PowerSeries.X ∧ F.action () = 2 * π * I :=
  ⟨⟨fun _ => 2 * π * I, fun _ => PowerSeries.X⟩, rfl, rfl⟩

/-- One member, with exponent `0` and the series `1`. -/
def constant : ExponentialFamily Unit where
  action _ := 0
  series _ := 1

theorem continuesOutside_linear (a b : ℂ) (Ω : Set ℂ) :
    (PowerSeries.C a + PowerSeries.C b * PowerSeries.X).ContinuesOutside Ω := by
  refine ⟨(isGevreyOne_iff_radius_pos _).mp ⟨1 + ‖a‖ + ‖b‖, fun n => ?_⟩, fun γ h0 _ =>
    ⟨fun _ z => a + b * z, by rw [h0]; exact hasFPowerSeriesAt_linear a b,
      fun t => by fun_prop, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩
  have hC : 1 ≤ 1 + ‖a‖ + ‖b‖ := by linarith [norm_nonneg a, norm_nonneg b]
  have hle : ‖PowerSeries.coeff n (PowerSeries.C a + PowerSeries.C b * PowerSeries.X)‖ ≤
      1 + ‖a‖ + ‖b‖ := by
    rcases n with - | - | n <;> simp [PowerSeries.coeff_C] <;>
      linarith [norm_nonneg a, norm_nonneg b]
  refine hle.trans ?_
  calc 1 + ‖a‖ + ‖b‖ = (1 + ‖a‖ + ‖b‖) ^ 1 * 1 := by ring
    _ ≤ (1 + ‖a‖ + ‖b‖) ^ (n + 1) * (n.factorial : ℝ) := by
      gcongr
      · omega
      · exact_mod_cast n.factorial_pos

theorem hasLateralLimit_one (τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (1 : PowerSeries ℂ) τ l 1 := by
  simpa using hasLateralLimit_const 1 τ (l := l) hl

/-- **The series of a finite family with Stokes constants are resurgent**: the singular points form
a closed discrete set, off which the Borel transforms continue. -/
theorem isResurgent_of_isStokesData {J : Type*} [Finite J] {F : ExponentialFamily J}
    {S : J → J → ℤ → ℂ} (h : F.IsStokesData S) (σ : J) : IsResurgent (F.series σ) := by
  have he (σ' : J) : Topology.IsClosedEmbedding (F.singularPoint σ σ') := by
    convert (Homeomorph.addLeft ((F.action σ - F.action σ') / (2 * π * I))).isClosedEmbedding.comp
      ((Homeomorph.mulLeft₀ (2 * π * I) two_pi_I_ne_zero).isClosedEmbedding.comp
        (isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real)) using 1
    ext k
    simp [singularPoint]
  have hΩ : {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}ᶜ ∈ codiscrete ℂ := by
    rw [show {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}ᶜ =
      ⋂ σ', (Set.range (F.singularPoint σ σ'))ᶜ by ext; simp]
    exact iInter_mem.2 fun σ' => mem_codiscrete'.2 ⟨(he σ').isClosed_range.isOpen_compl,
      (compl_compl (Set.range (F.singularPoint σ σ'))).symm ▸ (he σ').isEmbedding.isDiscrete_range⟩
  obtain ⟨ho, hd⟩ := mem_codiscrete'.1 hΩ
  exact (isResurgent_iff_exists_continuesOutside _).2
    ⟨_, isOpen_compl_iff.1 ho, compl_compl {ι | ∃ σ' k, F.singularPoint σ σ' k = ι} ▸ hd, h.1 σ⟩

theorem isStokesData_constant : constant.IsStokesData 0 := by
  refine ⟨fun σ => ?_, fun _ _ _ _ => rfl, fun θ => ⟨1, one_pos, fun t _ => ?_⟩⟩
  · simpa [constant] using continuesOutside_linear 1 0 _
  · exact ⟨fun _ => 1, fun _ => 1,
      fun _ => ⟨hasLateralLimit_one _ nhdsWithin_le_nhds, hasLateralLimit_one _ nhdsWithin_le_nhds⟩,
      fun _ => by simp [constant]⟩

theorem not_isStokesData_constant :
    ¬ constant.IsStokesData fun _ _ k => if k = 1 then 1 else 0 := by
  rintro ⟨-, -, h⟩
  obtain ⟨r, hr, h⟩ := h (π / 2)
  obtain ⟨u, l, hul, hsum⟩ := h (r / 2) ⟨by positivity, by linarith⟩
  have hu : u () = 1 :=
    hasLateralLimit_unique (hul ()).1 (hasLateralLimit_one _ nhdsWithin_le_nhds)
  have hl : l () = 1 :=
    hasLateralLimit_unique (hul ()).2 (hasLateralLimit_one _ nhdsWithin_le_nhds)
  have hmem : ((), (1 : ℤ)) ∈ constant.onRay () (π / 2) := by
    refine ⟨2 * π, by positivity, ?_⟩
    simp [singularPoint, constant, Circle.coe_exp, exp_pi_div_two_mul_I]
  have h1 := (hasSum_single (⟨_, hmem⟩ : constant.onRay () (π / 2)) fun p hp => ?_).unique
    (hsum ())
  · simp [hu, hl, exp_ne_zero] at h1
  · have : p.1.2 ≠ 1 := fun e => hp (Subtype.ext (Prod.ext rfl e))
    simp [this]

/-- A power series with the sum `0` at all small positive numbers vanishes. -/
theorem eq_zero_of_hasSum_pow {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ q ∈ Set.Ioo 0 r, HasSum (fun n => a n * (q : ℂ) ^ n) 0) : a = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hrad : 0 < p.radius := by
    lift r / 2 to NNReal using (half_pos hr).le with s hs
    have hs0 : 0 < (s : ℝ) := hs ▸ half_pos hr
    refine lt_of_lt_of_le (ENNReal.coe_pos.mpr hs0) (p.le_radius_of_summable ?_)
    refine (h s ⟨hs0, hs ▸ half_lt_self hr⟩).summable.norm.congr fun n => ?_
    simp [p]
  have hf := (p.hasFPowerSeriesOnBall hrad).hasFPowerSeriesAt
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p.sum z = 0 := by
    have ht : Tendsto (fun q : ℝ => (q : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun q hq => by simpa using hq.ne'⟩
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hr] with q hq
    simpa [p, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm] using (h q hq).tsum_eq
  have hp := hf.eq_zero_of_eventually (hf.analyticAt.frequently_zero_iff_eventually_zero.mp hfreq)
  exact FormalMultilinearSeries.ofScalars_series_eq_zero ℂ |>.mp hp

/-- **The constant series has the Stokes constants `0` and no others.** -/
theorem isStokesData_constant_iff {S : Unit → Unit → ℤ → ℂ} :
    constant.IsStokesData S ↔ S = 0 := by
  refine ⟨fun ⟨_, h0, h⟩ => ?_, fun h => h ▸ isStokesData_constant⟩
  have hpt (k : ℤ) : constant.singularPoint () () k = 2 * π * I * k := by
    simp [singularPoint, constant]
  have key (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : (fun n : ℕ => S () () (ε * n)) = 0 := by
    obtain ⟨r, hr, h⟩ := h (ε * (π / 2))
    have hexp : (Circle.exp (ε * (π / 2)) : ℂ) = ε * I := by
      rcases hε with rfl | rfl
      · simp [Circle.coe_exp, exp_pi_div_two_mul_I]
      · rw [Int.cast_neg, Int.cast_one, neg_one_mul, Circle.exp_neg, Circle.coe_inv]
        simp [Circle.coe_exp, exp_pi_div_two_mul_I]
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
    have hεR : (ε * ε : ℝ) = 1 := mod_cast hε2
    have hε0 : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
    refine eq_zero_of_hasSum_pow (Real.exp_pos (-(2 * π / r))) fun q hq => ?_
    have hlog : 2 * π / r < -Real.log q := by
      have := (Real.log_lt_iff_lt_exp hq.1).mpr hq.2
      linarith
    have hlog0 : 0 < -Real.log q := lt_trans (by positivity) hlog
    obtain ⟨u, l, hul, hsum⟩ :=
      h (2 * π / -Real.log q) ⟨by positivity, (div_lt_comm₀ hr hlog0).mp hlog⟩
    have hu : u () = 1 :=
      hasLateralLimit_unique (hul ()).1 (hasLateralLimit_one _ nhdsWithin_le_nhds)
    have hl : l () = 1 :=
      hasLateralLimit_unique (hul ()).2 (hasLateralLimit_one _ nhdsWithin_le_nhds)
    have hs := hasSum_subtype_iff_indicator (f := fun p : Unit × ℤ => S () p.1 p.2 *
      exp (-constant.singularPoint () p.1 p.2 / ((2 * π / -Real.log q : ℝ) *
        Circle.exp (ε * (π / 2)))) * l p.1).mp (hsum ())
    rw [hu, hl, sub_self] at hs
    have hray (k : ℤ) : ((), k) ∈ constant.onRay () (ε * (π / 2)) ↔ 0 < ε * k := by
      have hc (s : ℝ) : constant.singularPoint () () k = s * (Circle.exp (ε * (π / 2)) : ℂ) ↔
          2 * π * k = s * ε := by
        rw [hpt, hexp, ← mul_assoc, mul_right_comm, mul_left_inj' I_ne_zero]
        exact_mod_cast Iff.rfl
      refine (exists_congr fun s => and_congr_right fun _ => hc s).trans ⟨?_, fun hk =>
        ⟨2 * π * (ε * k : ℤ), by positivity, ?_⟩⟩
      · rintro ⟨s, hs, h⟩
        have h1 : 2 * π * (ε * k : ℤ) = s := by
          push_cast
          linear_combination ε * h + s * hεR
        exact_mod_cast pos_of_mul_pos_right (h1 ▸ hs) (by positivity)
      · push_cast
        linear_combination -(2 * π * k) * hεR
    have he : Function.Injective fun n : ℕ => ((), ε * (n : ℤ)) := fun m n hmn => by
      rcases hε with rfl | rfl <;> simpa using hmn
    have hfun := (he.hasSum_iff fun x hx => Set.indicator_of_notMem (fun hmem => hx ?_) _).mpr hs
    · convert hfun using 2 with n
      rw [Function.comp_apply]
      rcases n.eq_zero_or_pos with rfl | hn
      · rw [Set.indicator_of_notMem (by simp [hray])]
        simp [h0 () () 0 (by simp [hpt])]
      · rw [Set.indicator_of_mem ((hray _).mpr (by rw [← mul_assoc, hε2]; simpa using hn))]
        simp only [hl, mul_one, hpt, hexp]
        have hq1 : (q : ℂ) = exp (Real.log q : ℝ) := by rw [← ofReal_exp, Real.exp_log hq.1]
        have hq0 : ((Real.log q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (neg_pos.mp hlog0).ne
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [hq1, ← exp_nat_mul]
        congr 2
        rw [ofReal_div, ofReal_mul, ofReal_neg, Int.cast_mul, Int.cast_natCast, ofReal_ofNat]
        have := I_ne_zero
        field_simp
    · have hk := (hray x.2).mp hmem
      exact ⟨(ε * x.2).toNat, Prod.ext rfl (by
        simp only [Int.toNat_of_nonneg hk.le, ← mul_assoc, hε2, one_mul])⟩
  funext _ _ k
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using congrFun (key 1 (.inl rfl)) n
  · simpa using congrFun (key (-1) (.inr rfl)) n

/-- The family of the one series `1 + τ + τ² + ⋯`, with the exponent `0`. -/
def geometricFamily : ExponentialFamily Unit := ⟨fun _ => 0, fun _ => PowerSeries.mk fun _ => 1⟩

theorem geometricFamily_series : geometricFamily.series () = geometric 1 := by
  ext n
  simp [geometricFamily, geometric]

/-- The Borel transform `e^z` of `1 + τ + τ² + ⋯` is entire, so the Stokes constants are `0`,
although the series has no lateral sums far from `0`, such as at `τ = 2`. -/
theorem isStokesData_geometric : geometricFamily.IsStokesData 0 ∧
    ∀ s, ¬ HasLateralLimit (geometricFamily.series ()) 2 (𝓝[>] 0) s := by
  refine ⟨⟨fun _ => geometricFamily_series ▸ ⟨(hasFPowerSeriesAt_geometric 1).radius_pos,
    fun γ h0 _ => ⟨fun _ z => exp (1 * z), by rw [h0]; exact hasFPowerSeriesAt_geometric 1,
      fun t => by fun_prop, fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩,
    fun _ _ _ _ => rfl, fun θ => ⟨1, one_pos, fun t ht => ?_⟩⟩, fun s h => ?_⟩
  · have hre : 0 < (1 - 1 * ((t : ℂ) * Circle.exp θ)).re := by
      have h1 : (1 - 1 * ((t : ℂ) * Circle.exp θ)).re = 1 - t * Real.cos θ := by
        rw [Circle.coe_exp, one_mul, sub_re, one_re, re_ofReal_mul, exp_ofReal_mul_I_re]
      rw [h1]
      nlinarith [Real.cos_le_one θ, ht.1, ht.2]
    have key : ∀ l : Filter ℝ, l.NeBot → l ≤ 𝓝 0 → HasLateralLimit (geometricFamily.series ())
        ((t : ℂ) * Circle.exp θ) l (1 / (1 - 1 * ((t : ℂ) * Circle.exp θ))) := fun l _ hl => by
      refine hasLateralLimit_of_eventually (Filter.Eventually.filter_mono hl ?_)
      have hc : ∀ᶠ α in 𝓝 (0 : ℝ),
          0 < ((Circle.exp α : ℂ) * (1 - 1 * ((t : ℂ) * Circle.exp θ))).re :=
        continuousAt_const.eventually_lt (by fun_prop) (by simpa using hre)
      filter_upwards [hc] with α hα
      rw [geometricFamily_series]
      exact (hasBorelSumAlong_geometric_iff _ _ α _ fun h0 => hre.ne' (congrArg re h0)).2 ⟨hα, rfl⟩
    exact ⟨_, _, fun _ => ⟨key _ inferInstance nhdsWithin_le_nhds,
      key _ inferInstance nhdsWithin_le_nhds⟩, fun _ => by simp⟩
  · have hc : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 < Real.cos α := nhdsWithin_le_nhds
      (continuous_const.continuousAt.eventually_lt Real.continuous_cos.continuousAt (by simp))
    obtain ⟨α, ⟨s', hs'⟩, hα⟩ := (h.1.and_eventually hc).exists
    rw [geometricFamily_series] at hs'
    have h1 := ((hasBorelSumAlong_geometric_iff 1 2 α s' (by norm_num)).1 hs').1
    rw [show (1 - 1 * 2 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, re_mul_ofReal, Circle.coe_exp,
      exp_ofReal_mul_I_re] at h1
    linarith

theorem mem_onRay : ((), (1 : ℤ)) ∈ constant.onRay () (π / 2) := by
  refine ⟨2 * π, by positivity, ?_⟩
  simp [singularPoint, constant, Circle.coe_exp, exp_pi_div_two_mul_I]

theorem mem_halves : I ∈ upperHalf ∧ -I ∈ lowerHalf ∧ (1 : ℂ) ∈ upperHalf ∧ (-1 : ℂ) ∈ lowerHalf ∧
    (1 : ℂ) ∉ lowerHalf ∧ (-1 : ℂ) ∉ upperHalf := by
  norm_num [upperHalf, lowerHalf]

/-- Each point of the Borel plane other than the origin, so each ray, belongs to exactly one of the
two half-planes, and the origin to neither. -/
theorem mem_halves_iff (z : ℂ) :
    (z ∈ upperHalf ∨ z ∈ lowerHalf ↔ z ≠ 0) ∧ ¬ (z ∈ upperHalf ∧ z ∈ lowerHalf) := by
  simp only [upperHalf, lowerHalf, Set.mem_ofPred_eq, ne_eq, Complex.ext_iff, zero_re, zero_im]
  constructor
  · constructor
    · rintro ((h | h) | (h | h)) ⟨h1, h2⟩ <;> linarith
    · intro h
      rcases lt_trichotomy z.im 0 with h1 | h1 | h1
      · exact .inr (.inl h1)
      · rcases lt_trichotomy z.re 0 with h2 | h2 | h2
        · exact .inr (.inr ⟨h1, h2⟩)
        · exact absurd ⟨h2, h1⟩ h
        · exact .inl (.inr ⟨h1, h2⟩)
      · exact .inl (.inl h1)
  · rintro ⟨h | h, h' | h'⟩ <;> linarith

/-- A constant that vanishes off the origin of the Borel plane is not one of the Stokes
constants. -/
theorem not_isStokesData_origin :
    ¬ constant.IsStokesData fun _ _ k => if k = 0 then 1 else 0 := by
  rintro ⟨-, h, -⟩
  simpa using h () () 0 (by simp [singularPoint, constant])

theorem continuesSumsBelow_one (θ : ℝ) {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    (1 : PowerSeries ℂ).ContinuesSumsBelow θ U fun _ => 1 := by
  refine ⟨analyticOn_const, 1, one_pos, fun α _ η hη => ⟨1, one_pos, fun τ hU _ hre => ?_⟩⟩
  have hτ : τ ≠ 0 := fun h => h0 (h ▸ hU)
  have hcos : 0 < Real.cos (α - τ.arg) := by
    have h1 : 0 < (τ * Circle.exp (-α)).re :=
      lt_of_lt_of_le (mul_pos hη (norm_pos_iff.mpr hτ)) hre
    have h2 : (τ * Circle.exp (-α)).re = ‖τ‖ * Real.cos (α - τ.arg) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I τ]
      rw [Circle.coe_exp, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, re_ofReal_mul,
        exp_ofReal_mul_I_re, ← Real.cos_neg]
      congr 2
      ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (norm_nonneg _)
  simpa using hasBorelSumAlong_linear 1 0 τ (α - τ.arg) hcos

theorem hasSum_identity (τ : ℂ) :
    HasSum (fun p : Unit × ℤ => (if p.2 = 0 then (1 : ℂ) else 0) *
      exp (-constant.singularPoint () p.1 p.2 / τ) * 1) 1 := by
  convert hasSum_single ((), (0 : ℤ)) fun p hp => ?_ using 1
  · simp [singularPoint, constant]
  · have : p.2 ≠ 0 := fun h => hp (Prod.ext rfl h)
    simp [this]

/-- Stokes constants `2` at `-1 + 2 π i k` and `3` at `1 + 2 π i k`. -/
def two_three (k : ℤ) (a b : Fin 2) (n : ℤ) : ℂ :=
  if n = k then (if a = 0 ∧ b = 1 then 2 else if a = 1 ∧ b = 0 then 3 else 0) else 0

theorem chainProduct_two_three {k : ℤ} {σ : Fin 2} {p : Fin 2 × ℤ} {c : List (Fin 2 × ℤ)}
    (h : chainProduct (two_three k) σ (p :: c) ≠ 0) :
    p = (1 - σ, k) ∧ chainProduct (two_three k) p.1 c ≠ 0 := by
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  refine ⟨?_, h2⟩
  obtain ⟨a, n⟩ := p
  simp only [two_three] at h1
  split_ifs at h1 with hn h01 h10 <;> try exact absurd rfl h1
  · obtain ⟨rfl, rfl⟩ := h01; exact Prod.ext rfl hn
  · obtain ⟨rfl, rfl⟩ := h10; exact Prod.ext rfl hn

theorem chain_two_three {k : ℤ} {H : Set ℂ} {σ σ' : Fin 2} {n : ℤ} {c : List (Fin 2 × ℤ)}
    (hc : pair.IsChain H σ σ' n c) (hne : chainProduct (two_three k) σ c ≠ 0) :
    c = [] ∨ c = [(1 - σ, k)] ∨ c = [(1 - σ, k), (σ, k)] := by
  rcases c with - | ⟨p, c⟩
  · simp
  obtain ⟨rfl, hne⟩ := chainProduct_two_three hne
  rcases c with - | ⟨q, c⟩
  · simp
  obtain ⟨rfl, hne⟩ := chainProduct_two_three hne
  rcases c with - | ⟨r, c⟩
  · simp [sub_sub_cancel]
  obtain ⟨rfl, -⟩ := chainProduct_two_three hne
  exfalso
  obtain ⟨-, -, -, hp⟩ := hc
  simp only [sub_sub_cancel, List.map_cons, List.zipWith_cons_cons, List.pairwise_cons,
    List.mem_cons, forall_eq_or_imp] at hp
  have h := hp.1.2.1
  rw [mul_conj, ofReal_im] at h
  exact lt_irrefl _ h

theorem upperStokesMatrix_zero (σ σ' : Fin 2) (n : ℤ) :
    pair.upperStokesMatrix 0 σ σ' n = if σ = σ' ∧ n = 0 then 1 else 0 := by
  rw [upperStokesMatrix, stokesMatrix]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := {[]}) _ ?_]
    · simp [chainProduct]
    · ext c
      rcases c with - | ⟨p, c⟩ <;> simp [ExponentialFamily.IsChain, chainProduct]
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_
    rcases c with - | ⟨p, c⟩
    · simp [ExponentialFamily.IsChain] at hc
      exact absurd ⟨hc.1, hc.2.symm⟩ h
    · simp [chainProduct]

open Classical in
/-- Constants at the origin of the Borel plane, through which no ray passes, do not enter the
Stokes matrices: without others both are the identity. -/
theorem stokesMatrices_origin {J : Type} (F : ExponentialFamily J) (S : J → J → ℤ → ℂ)
    (hS : ∀ i j k, F.singularPoint i j k ≠ 0 → S i j k = 0) (i j : J) (n : ℤ) :
    F.upperStokesMatrix S i j n = (if i = j ∧ n = 0 then 1 else 0) ∧
      F.lowerStokesMatrix S i j n = if i = j ∧ n = 0 then 1 else 0 := by
  have key : ∀ H : Set ℂ, 0 ∉ H → F.stokesMatrix S H i j n = if i = j ∧ n = 0 then 1 else 0 := by
    intro H hH
    rw [stokesMatrix, finsum_eq_single _ []]
    · simp [finsum_eq_if, ExponentialFamily.IsChain, chainProduct, eq_comm (a := n)]
    · rintro (- | ⟨p, c⟩) hc
      · exact absurd rfl hc
      rw [finsum_eq_if]
      refine ite_eq_right_iff.2 fun h => ?_
      have hp : F.singularPoint i p.1 p.2 ∈ H := h.2.2.1 _ (by simp)
      rw [chainProduct, hS _ _ _ fun h0 => hH (h0 ▸ hp), zero_mul]
  exact ⟨key _ (by simp [upperHalf]), key _ (by simp [lowerHalf])⟩

theorem stokesMatrix_two_three (k : ℤ) (H : Set ℂ) (σ σ' : Fin 2) (n : ℤ)
    (c₀ : List (Fin 2 × ℤ)) (h₀ : pair.IsChain H σ σ' n c₀)
    (h : ∀ c, (c = [] ∨ c = [(1 - σ, k)] ∨ c = [(1 - σ, k), (σ, k)]) → c ≠ c₀ →
      ¬ pair.IsChain H σ σ' n c) :
    pair.stokesMatrix (two_three k) H σ σ' n = chainProduct (two_three k) σ c₀ := by
  rw [stokesMatrix, finsum_mem_eq_sum_of_inter_support_eq (t := {c₀}) _ ?_]
  · simp
  · ext c
    simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
      Function.mem_support, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hc, hp⟩ => ⟨?_, hp⟩, fun ⟨hc, hp⟩ => ⟨hc ▸ h₀, hp⟩⟩
    by_contra hne
    exact h c (chain_two_three hc hp) hne hc

theorem stokesMatrix_two_three_eq_zero (k : ℤ) (H : Set ℂ) (σ σ' : Fin 2) (n : ℤ)
    (h : ∀ c, (c = [] ∨ c = [(1 - σ, k)] ∨ c = [(1 - σ, k), (σ, k)]) →
      ¬ pair.IsChain H σ σ' n c) :
    pair.stokesMatrix (two_three k) H σ σ' n = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun c hc => ?_
  by_contra hp
  exact h c (chain_two_three hc hp) hc

/-- In `S⁺` the factor of `-1 + 2 π i` is left of that of `1 + 2 π i`. -/
theorem upperStokesMatrix_two_three :
    pair.upperStokesMatrix (two_three 1) 0 0 2 = 6 ∧
    pair.upperStokesMatrix (two_three 1) 1 1 2 = 0 ∧
    pair.upperStokesMatrix (two_three 1) 0 1 1 = 2 ∧
    pair.upperStokesMatrix (two_three 1) 1 0 1 = 3 ∧
    pair.upperStokesMatrix (two_three 1) 0 0 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [upperStokesMatrix]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(1, 1), (0, 1)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair, Real.pi_pos]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · refine stokesMatrix_two_three_eq_zero _ _ _ _ _ ?_
    rintro c (rfl | rfl | rfl) <;> simp [ExponentialFamily.IsChain, singularPoint_pair]
    intros
    nlinarith [Real.pi_pos]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(1, 1)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair, Real.pi_pos]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(0, 1)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair, Real.pi_pos]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · rw [stokesMatrix_two_three _ _ _ _ _ []]
    · simp [chainProduct]
    · simp [ExponentialFamily.IsChain]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]

/-- In `S⁻` the factor of `1 - 2 π i` is left of that of `-1 - 2 π i`. -/
theorem lowerStokesMatrix_two_three :
    pair.lowerStokesMatrix (two_three (-1)) 1 1 (-2) = 6 ∧
    pair.lowerStokesMatrix (two_three (-1)) 0 0 (-2) = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [lowerStokesMatrix]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(0, -1), (1, -1)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, lowerHalf, singularPoint_pair, Real.pi_pos]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · refine stokesMatrix_two_three_eq_zero _ _ _ _ _ ?_
    rintro c (rfl | rfl | rfl) <;> simp [ExponentialFamily.IsChain, singularPoint_pair]
    intros
    nlinarith [Real.pi_pos]

/-- The positive real axis is in `S⁺`, the negative one in `S⁻`. -/
theorem stokesMatrix_real_axis :
    pair.upperStokesMatrix (two_three 0) 1 0 0 = 3 ∧
    pair.upperStokesMatrix (two_three 0) 0 1 0 = 0 ∧
    pair.lowerStokesMatrix (two_three 0) 0 1 0 = 2 ∧
    pair.lowerStokesMatrix (two_three 0) 1 0 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [upperStokesMatrix, lowerStokesMatrix]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(0, 0)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · refine stokesMatrix_two_three_eq_zero _ _ _ _ _ ?_
    rintro c (rfl | rfl | rfl) <;>
      simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair]
  · rw [stokesMatrix_two_three _ _ _ _ _ [(1, 0)]]
    · norm_num [chainProduct, two_three]
    · simp [ExponentialFamily.IsChain, lowerHalf, singularPoint_pair]
    · rintro c (rfl | rfl | rfl) hc <;> simp_all [ExponentialFamily.IsChain]
  · refine stokesMatrix_two_three_eq_zero _ _ _ _ _ ?_
    rintro c (rfl | rfl | rfl) <;>
      simp [ExponentialFamily.IsChain, lowerHalf, singularPoint_pair]

/-- The constants `2` at `-1 + 2 π i`, from the first member to the second, and `3` at `1`, from
there back to the first. -/
def returnConstants (a b : Fin 2) (n : ℤ) : ℂ :=
  if a = 0 ∧ b = 1 ∧ n = 1 then 2 else if a = 1 ∧ b = 0 ∧ n = 0 then 3 else 0

/-- **The second point of a chain belongs to the index that the first one reaches**: the point `1`
is the one from the second member to the first, at `k = 0`. -/
theorem upperStokesMatrix_return : pair.upperStokesMatrix returnConstants 0 0 1 = 6 := by
  have hS {a : Fin 2} {p : Fin 2 × ℤ} (h : returnConstants a p.1 p.2 ≠ 0) :
      a = 0 ∧ p = (1, 1) ∨ a = 1 ∧ p = (0, 0) := by
    rw [returnConstants] at h
    split_ifs at h with h₁ h₂
    exacts [.inl ⟨h₁.1, Prod.ext h₁.2.1 h₁.2.2⟩, .inr ⟨h₂.1, Prod.ext h₂.2.1 h₂.2.2⟩,
      absurd rfl h]
  have h₀ : pair.IsChain upperHalf 0 0 1 [(1, 1), (0, 0)] := by
    simp [ExponentialFamily.IsChain, upperHalf, singularPoint_pair, Real.pi_pos]
  rw [upperStokesMatrix, stokesMatrix,
    finsum_mem_eq_sum_of_inter_support_eq (t := {[(1, 1), (0, 0)]}) _ ?_]
  · norm_num [chainProduct, returnConstants]
  ext c
  simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff, Function.mem_support,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hc, hp⟩ => ⟨?_, hp⟩, fun ⟨hc, hp⟩ => ⟨hc ▸ h₀, hp⟩⟩
  rcases c with - | ⟨p, c⟩
  · simp [ExponentialFamily.IsChain] at hc
  obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hS (left_ne_zero_of_mul hp)
  swap
  · exact absurd h (by decide)
  rcases c with - | ⟨q, c⟩
  · simp [ExponentialFamily.IsChain] at hc
  have hp := right_ne_zero_of_mul hp
  obtain ⟨h, -⟩ | ⟨-, rfl⟩ := hS (left_ne_zero_of_mul hp)
  · exact absurd h (by decide)
  rcases c with - | ⟨r, c⟩
  · rfl
  obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hS (left_ne_zero_of_mul (right_ne_zero_of_mul hp))
  swap
  · exact absurd h (by decide)
  -- a third step would pass the first point again
  have h := hc.2.2.2
  simp [singularPoint_pair] at h

/-- Constant series jump by the identity across the upper half-plane. -/
theorem hasUpperHalfPlaneJump_constant :
    constant.HasUpperHalfPlaneJump fun _ _ n => if n = 0 then 1 else 0 := by
  refine ⟨1, one_pos, fun _ _ => 1, fun _ _ => 1, fun σ => ?_, fun τ hτ _ => ?_⟩
  · exact ⟨continuesSumsBelow_one _ (by simp), continuesSumsBelow_one _ (by simp)⟩
  · exact hasSum_identity τ

theorem hasLowerHalfPlaneJump_constant :
    constant.HasLowerHalfPlaneJump fun _ _ n => if n = 0 then 1 else 0 := by
  refine ⟨1, one_pos, fun _ _ => 1, fun _ _ => 1, fun σ => ?_, fun τ hτ _ => ?_⟩
  · exact ⟨continuesSumsBelow_one _ (by simp), continuesSumsBelow_one _ (by simp)⟩
  · exact hasSum_identity τ

/-- Two members with the series `1` whose exponents differ by `(2 π i)²`: the first exponential
series is `q̃` times the second. -/
def shifted : ExponentialFamily (Fin 2) where
  action := ![0, (2 * π * I) ^ 2]
  series _ := 1

theorem hasSum_shifted (τ : ℂ) (i : Fin 2) :
    HasSum (fun p : Fin 2 × ℤ => (if p.1 = 1 ∧ p.2 = ![1, 0] i then (1 : ℂ) else 0) *
      exp (-shifted.singularPoint i p.1 p.2 / τ) * 1) 1 := by
  have h0 : shifted.singularPoint i 1 (![1, 0] i) = 0 := by
    fin_cases i <;> simp [singularPoint, shifted, pow_two, neg_div,
      mul_div_cancel_right₀ (2 * π * I : ℂ) two_pi_I_ne_zero]
  convert hasSum_single ((1 : Fin 2), (![1, 0] i : ℤ)) fun p hp => ?_ using 1
  · simp [h0]
  · rw [if_neg fun h => hp (Prod.ext h.1 h.2), zero_mul, zero_mul]

/-- The coefficient of `q̃` in the upper jump: the first exponential series is `q̃` times the
second. -/
theorem hasUpperHalfPlaneJump_shifted :
    shifted.HasUpperHalfPlaneJump fun i j n => if j = 1 ∧ n = ![1, 0] i then 1 else 0 :=
  ⟨1, one_pos, fun _ _ => 1, fun _ _ => 1, fun _ =>
    ⟨continuesSumsBelow_one _ (by simp), continuesSumsBelow_one _ (by simp)⟩,
    fun τ _ i => hasSum_shifted τ i⟩

/-- The same coefficient in the lower jump. -/
theorem hasLowerHalfPlaneJump_shifted :
    shifted.HasLowerHalfPlaneJump fun i j n => if j = 1 ∧ n = ![1, 0] i then 1 else 0 :=
  ⟨1, one_pos, fun _ _ => 1, fun _ _ => 1, fun _ =>
    ⟨continuesSumsBelow_one _ (by simp), continuesSumsBelow_one _ (by simp)⟩,
    fun τ _ i => hasSum_shifted τ i⟩

/-- **The Borel sums continued to a horodisc are unique**, by the identity theorem. -/
theorem continuesSumsBelow_unique {f : PowerSeries ℂ} {θ R : ℝ} (hR : 0 < R) {G G' : ℂ → ℂ}
    (h : f.ContinuesSumsBelow θ {τ | R < (-1 / τ).im} G)
    (h' : f.ContinuesSumsBelow θ {τ | R < (-1 / τ).im} G') :
    Set.EqOn G G' {τ | R < (-1 / τ).im} := by
  obtain ⟨ha, δ, hδ, h⟩ := h
  obtain ⟨ha', δ', hδ', h'⟩ := h'
  obtain ⟨α, hα, hα', hs⟩ : ∃ α, α ∈ Set.Ioo (θ - δ) θ ∧ α ∈ Set.Ioo (θ - δ') θ ∧
      0 < 1 + Real.sin α := by
    set d := min (min δ δ') 1 / 4 with hd
    have hd0 : 0 < d := by positivity
    have h1 : 4 * d ≤ δ := by
      rw [hd]; linarith [(min_le_left (min δ δ') 1).trans (min_le_left _ _)]
    have h2 : 4 * d ≤ δ' := by
      rw [hd]; linarith [(min_le_left (min δ δ') 1).trans (min_le_right _ _)]
    have h3 : 4 * d ≤ 1 := by rw [hd]; linarith [min_le_right (min δ δ') 1]
    by_cases h : Real.sin (θ - 2 * d) = -1
    · refine ⟨θ - d, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      have hc : Real.cos (θ - 2 * d) = 0 := by
        have := Real.sin_sq_add_cos_sq (θ - 2 * d)
        rw [h] at this
        nlinarith
      rw [show θ - d = θ - 2 * d + d by ring, Real.sin_add, h, hc]
      have : Real.cos d < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one d) fun h => hd0.ne' ?_
        exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
          (by linarith [Real.pi_gt_three])).1 h
      linarith
    · refine ⟨θ - 2 * d, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
      have := lt_of_le_of_ne (Real.neg_one_le_sin (θ - 2 * d)) (Ne.symm h)
      linarith
  set c := 1 + Real.sin α with hc
  obtain ⟨r, hr, h⟩ := h α hα (c / 4) (by positivity)
  obtain ⟨r', hr', h'⟩ := h' α hα' (c / 4) (by positivity)
  obtain ⟨s, hs0, hsr, hsr', hsR⟩ : ∃ s : ℝ, 0 < s ∧ 2 * s < r ∧ 2 * s < r' ∧ 2 * s * R < 1 := by
    refine ⟨min (min r r') (1 / R) / 4, by positivity, ?_, ?_, ?_⟩
    · have := (min_le_left (min r r') (1 / R)).trans (min_le_left _ _)
      linarith
    · have := (min_le_left (min r r') (1 / R)).trans (min_le_right _ _)
      linarith
    · have := min_le_right (min r r') (1 / R)
      rw [le_div_iff₀ hR] at this
      linarith
  -- the point `s (e^{iα} + i)` lies in the horodisc, near the direction `α`
  set w : ℂ := s * (Circle.exp α + I) with hw
  have hnorm : ‖w‖ ≤ 2 * s := by
    rw [hw, norm_mul, norm_real, Real.norm_of_nonneg hs0.le]
    have : ‖(Circle.exp α : ℂ) + I‖ ≤ 1 + 1 := by
      simpa using norm_add_le (Circle.exp α : ℂ) I
    nlinarith
  have hexp : (Circle.exp α : ℂ) * Circle.exp (-α) = 1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  have hre : (w * Circle.exp (-α)).re = s * c := by
    rw [hw, mul_assoc, add_mul, hexp, re_ofReal_mul, add_re, one_re, I_mul_re, Circle.coe_exp,
      exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  have hwU : w ∈ {τ : ℂ | R < (-1 / τ).im} := by
    have h1 : w.im = s * c := by
      rw [hw, im_ofReal_mul, add_im, I_im, Circle.coe_exp, exp_ofReal_mul_I_im, add_comm]
    have h2 : normSq w = 2 * s * (s * c) := by
      rw [hw, normSq_mul, normSq_ofReal, normSq_apply, add_re, add_im, I_re, I_im, Circle.coe_exp,
        exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, hc]
      linear_combination s * s * Real.sin_sq_add_cos_sq α
    rw [Set.mem_ofPred_eq, im_neg_one_div, h1, h2, lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hs0 hs]
  have hopen : ∀ᶠ z : ℂ in 𝓝 w, ‖z‖ < r ∧ ‖z‖ < r' ∧ R < (-1 / z).im ∧
      c / 4 * ‖z‖ < (z * (Circle.exp (-α) : ℂ)).re := by
    have hn : ContinuousAt (fun z : ℂ => ‖z‖) w := continuous_norm.continuousAt
    refine (hn.eventually_lt continuousAt_const (hnorm.trans_lt hsr)).and
      ((hn.eventually_lt continuousAt_const (hnorm.trans_lt hsr')).and (.and ?_ ?_))
    · have : {τ : ℂ | R < (-1 / τ).im} ∈ 𝓝 w := by
        rw [horodisc_eq_ball hR] at hwU ⊢
        exact Metric.isOpen_ball.mem_nhds hwU
      exact this
    · refine (continuousAt_const.mul hn).eventually_lt (by fun_prop) ?_
      rw [hre]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm (by positivity)) ?_
      nlinarith [mul_pos hs0 hs]
  have heq : G =ᶠ[𝓝 w] G' := hopen.mono fun z hz =>
    hasBorelSumAlong_unique (h z hz.2.2.1 hz.1 hz.2.2.2.le) (h' z hz.2.2.1 hz.2.1 hz.2.2.2.le)
  rw [horodisc_eq_ball hR] at ha ha' hwU ⊢
  rw [Metric.isOpen_ball.analyticOn_iff_analyticOnNhd] at ha ha'
  exact ha.eqOn_of_preconnected_of_eventuallyEq ha' (convex_ball _ _).isPreconnected hwU heq

/-- The geometric series `∑ (cτ)ⁿ` continues its sums to `1 / (1 - cτ)` off the pole. -/
theorem continuesSumsBelow_geometric (c : ℂ) (θ : ℝ) {U : Set ℂ} (h0 : (0 : ℂ) ∉ U)
    (hc : ∀ τ ∈ U, 1 - c * τ ≠ 0) :
    (geometric c).ContinuesSumsBelow θ U fun τ => 1 / (1 - c * τ) := by
  refine ⟨analyticOn_const.div (analyticOn_const.sub (analyticOn_const.mul analyticOn_id)) hc, 1,
    one_pos, fun α _ η hη => ⟨η / (‖c‖ + 1), by positivity, fun τ hU hτ hre => ?_⟩⟩
  rw [hasBorelSumAlong_geometric_iff _ _ _ _ (hc τ hU)]
  refine ⟨?_, rfl⟩
  have hτ0 : 0 < ‖τ‖ := norm_pos_iff.2 fun h => h0 (h ▸ hU)
  have hcos : η ≤ (Circle.exp (α - τ.arg) : ℂ).re := by
    have h2 : (τ * Circle.exp (-α)).re = ‖τ‖ * (Circle.exp (α - τ.arg) : ℂ).re := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I τ]
      rw [Circle.coe_exp, Circle.coe_exp, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add,
        re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, ← Real.cos_neg]
      congr 2
      ring
    rw [h2, mul_comm] at hre
    exact le_of_mul_le_mul_left hre hτ0
  have h3 : ‖(Circle.exp (α - τ.arg) : ℂ) * (c * τ)‖ < η := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_mul]
    rw [lt_div_iff₀ (by positivity)] at hτ
    nlinarith [norm_nonneg c]
  have h4 := (abs_le.1 (abs_re_le_norm ((Circle.exp (α - τ.arg) : ℂ) * (c * τ)))).2
  rw [mul_sub, mul_one, sub_re]
  linarith

/-- The series `∑ (-i τ)ⁿ` alone, with the exponent `0`; its sum is `1 / (1 + i τ)`. -/
def poleFamily : ExponentialFamily Unit := ⟨fun _ => 0, fun _ => PowerSeries.mk fun n => (-I) ^ n⟩

/-- **The sums are compared near `0` only**: this series jumps by the identity across the upper
half-plane, although its sum has a pole there, at `i`. -/
theorem hasUpperHalfPlaneJump_pole :
    poleFamily.HasUpperHalfPlaneJump fun _ _ n => if n = 0 then 1 else 0 := by
  have h0 : (0 : ℂ) ∉ {τ : ℂ | (1 : ℝ) < (-1 / τ).im} := by simp
  have hc : ∀ τ ∈ {τ : ℂ | (1 : ℝ) < (-1 / τ).im}, 1 - -I * τ ≠ 0 := by
    intro τ hτ h
    have h1 : τ = I := by linear_combination (-I) * h + τ * I_mul_I
    rw [h1, Set.mem_ofPred_eq, im_neg_one_div] at hτ
    simp at hτ
  refine ⟨1, one_pos, fun _ τ => 1 / (1 - -I * τ), fun _ τ => 1 / (1 - -I * τ), fun _ =>
    ⟨continuesSumsBelow_geometric _ _ h0 hc, continuesSumsBelow_geometric _ _ h0 hc⟩,
    fun τ _ _ => ?_⟩
  convert hasSum_single ((), (0 : ℤ)) fun p hp => ?_ using 1
  · simp [singularPoint, poleFamily]
  · have : p.2 ≠ 0 := fun h => hp (Prod.ext rfl h)
    simp [this]

/-- On the whole half-plane the sums of this series do not continue, so it has no jump there. -/
theorem not_hasHalfPlaneJump_pole (M : Unit → Unit → ℤ → ℂ) :
    ¬ poleFamily.HasHalfPlaneJump M 0 {τ | 0 < (-1 / τ).im} := by
  rintro ⟨after, before, h, -⟩
  obtain ⟨ha, δ, hδ, h⟩ := (h ()).1
  obtain ⟨α, hα, hα'⟩ := exists_between (max_lt (sub_lt_self (0 + π) hδ)
    (by linarith [Real.pi_pos] : π / 2 < 0 + π))
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos, (le_max_right _ _).trans_lt hα]) (by simpa using hα')
  obtain ⟨r, hr, h⟩ := h α ⟨(le_max_left _ _).trans_lt hα, hα'⟩ _ hsin
  refine not_analyticOn_upperHalfPlane_of_eq ha (lt_min hr one_pos) fun s hs => ?_
  have h1 := h (s * I) (by
    rw [Set.mem_ofPred_eq, im_neg_one_div]
    simp [hs.1]) (by simpa [abs_of_pos hs.1] using hs.2.trans_le (min_le_left _ _)) (by
    rw [Circle.coe_exp, mul_assoc, re_ofReal_mul, mul_re, exp_ofReal_mul_I_im]
    simp [abs_of_pos hs.1, mul_comm])
  have e : 1 - -I * (s * I) = 1 - (s : ℂ) := by linear_combination (s : ℂ) * I_sq
  have hs1 : (1 : ℂ) - s ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast (hs.2.trans_le (min_le_right _ _)).ne')
  rw [← e] at hs1 ⊢
  exact ((hasBorelSumAlong_geometric_iff _ _ _ _ hs1).1 h1).2

theorem not_hasUpperHalfPlaneJump_zero : ¬ constant.HasUpperHalfPlaneJump 0 := by
  rintro ⟨R, hR, after, before, h, hsum⟩
  obtain ⟨-, δ, hδ, h⟩ := (h ()).1
  set α := max (π - δ / 2) (π / 2) with hα
  have hα1 : α ∈ Set.Ioo (π - δ) π :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith [Real.pi_pos])⟩
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_mem_Ioo ⟨lt_max_of_lt_right (by linarith [Real.pi_pos]), hα1.2⟩
  obtain ⟨r, hr, h⟩ := h α (by simpa using hα1) _ hsin
  set s := min (r / 2) (1 / (R + 1)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hU : (s : ℂ) * I ∈ {τ : ℂ | R < (-1 / τ).im} := by
    have : (-1 / ((s : ℂ) * I)).im = 1 / s := by
      rw [div_mul_eq_div_div, Complex.div_I]; simp [neg_div]
    rw [Set.mem_ofPred_eq, this, lt_div_iff₀ hs0]
    have : s ≤ 1 / (R + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hone : HasBorelSumAlong (1 : PowerSeries ℂ) ((s : ℂ) * I) (α - ((s : ℂ) * I).arg)
      (after () ((s : ℂ) * I)) :=
    h _ hU (by
      have : s ≤ r / 2 := min_le_left _ _
      simp [abs_of_pos hs0]
      linarith) (le_of_eq (by
      rw [Circle.coe_exp, mul_assoc, re_ofReal_mul, mul_re, exp_ofReal_mul_I_im]
      simp [abs_of_pos hs0, mul_comm]))
  have h1 : after () ((s : ℂ) * I) = 1 := by
    have harg : ((s : ℂ) * I).arg = π / 2 := by
      rw [arg_real_mul _ hs0, arg_I]
    rw [harg] at hone
    refine hasBorelSumAlong_unique hone ?_
    simpa using hasBorelSumAlong_linear 1 0 _ _ (by rw [Real.cos_sub_pi_div_two]; exact hsin)
  have h2 := (hsum _ hU ()).unique (hasSum_zero.congr_fun fun p => by simp)
  rw [h1] at h2
  exact one_ne_zero h2

theorem not_hasLowerHalfPlaneJump_zero : ¬ constant.HasLowerHalfPlaneJump 0 := by
  rintro ⟨R, hR, after, before, h, hsum⟩
  obtain ⟨-, δ, hδ, h⟩ := (h ()).1
  set α := max (π + π - δ / 2) (π + π / 2) with hα
  have hα1 : α ∈ Set.Ioo (π + π - δ) (π + π) :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith [Real.pi_pos])⟩
  have hsin : 0 < -Real.sin α := by
    rw [← Real.sin_sub_pi]
    exact Real.sin_pos_of_mem_Ioo
      ⟨by linarith [le_max_right (π + π - δ / 2) (π + π / 2), Real.pi_pos], by linarith [hα1.2]⟩
  obtain ⟨r, hr, h⟩ := h α hα1 _ hsin
  set s := min (r / 2) (1 / (R + 1)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hU : (s : ℂ) * -I ∈ {τ : ℂ | (-1 / τ).im < -R} := by
    have : (-1 / ((s : ℂ) * -I)).im = -(1 / s) := by
      rw [mul_neg, div_neg, div_mul_eq_div_div, Complex.div_I]; simp [neg_div]
    rw [Set.mem_ofPred_eq, this, neg_lt_neg_iff, lt_div_iff₀ hs0]
    have : s ≤ 1 / (R + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hone : HasBorelSumAlong (1 : PowerSeries ℂ) ((s : ℂ) * -I) (α - ((s : ℂ) * -I).arg)
      (after () ((s : ℂ) * -I)) :=
    h _ hU (by
      have : s ≤ r / 2 := min_le_left _ _
      simp [abs_of_pos hs0]
      linarith) (le_of_eq (by
      rw [Circle.coe_exp, mul_assoc, re_ofReal_mul, mul_re, exp_ofReal_mul_I_im]
      simp [abs_of_pos hs0, mul_comm]))
  have h1 : after () ((s : ℂ) * -I) = 1 := by
    have harg : ((s : ℂ) * -I).arg = -(π / 2) := by
      rw [arg_real_mul _ hs0, arg_neg_I]
    rw [harg] at hone
    refine hasBorelSumAlong_unique hone ?_
    simpa using hasBorelSumAlong_linear 1 0 _ _
      (by rw [Real.cos_add_pi_div_two]; exact hsin)
  have h2 := (hsum _ hU ()).unique (hasSum_zero.congr_fun fun p => by simp)
  rw [h1] at h2
  exact one_ne_zero h2

/-- `τ` and the series `∑ (n - 2)! τⁿ`, with exponents `0` and `2 π i`. -/
def logPair : ExponentialFamily (Fin 2) where
  action := pair.action
  series := ![PowerSeries.X,
    PowerSeries.mk fun n => if 2 ≤ n then ((n - 2).factorial : ℂ) else 0]

/-- The continued transform `ζ + (1 - ζ) log (1 - ζ)`. -/
def logTransform (z : ℂ) : ℂ := z + (1 - z) * log (1 - z)

theorem hasFPowerSeriesAt_logTransform :
    HasFPowerSeriesAt logTransform (borelSeries (logPair.series 1)) 0 := by
  refine hasFPowerSeriesAt_borelSeries_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have h := Complex.hasSum_taylorSeries_neg_log (z := z) (by simpa using hz)
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => z ^ n / (n : ℂ)) 1).mpr h
  have h2 := (hasSum_nat_add_iff' (f := fun n : ℕ => z ^ n / (n : ℂ)) 2).mpr h
  simp [Finset.sum_range_succ] at h1 h2
  refine (hasSum_nat_add_iff' 2).mp ?_
  convert ((h1.mul_left z).sub h2).congr_fun fun n => ?_ using 1
  · simp [logPair, Finset.sum_range_succ, logTransform]; ring
  · simp only [logPair, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_mk]
    rw [if_pos (by omega), show n + 2 - 2 = n by omega, Nat.factorial_succ, Nat.factorial_succ]
    have e1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have e2 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
    have e3 := natCast_factorial_ne_zero n
    have e4 : (n : ℂ) + 2 ≠ 0 := by rwa [add_assoc, one_add_one_eq_two] at e2
    push_cast
    field_simp
    ring

theorem analyticAt_logTransform {z : ℂ} (h : 1 - z ∈ slitPlane) : AnalyticAt ℂ logTransform z :=
  analyticAt_id.add ((analyticAt_const.sub analyticAt_id).mul
    ((analyticAt_const.sub analyticAt_id).clog h))

theorem norm_logTransform_le (z : ℂ) : ‖logTransform z‖ ≤ 6 * (1 + ‖z‖) ^ 2 := by
  rw [logTransform]
  have hz := norm_nonneg z
  set r := ‖1 - z‖ with hr
  have hr1 : r ≤ 1 + ‖z‖ := (norm_sub_le _ _).trans (by simp)
  have hr0 : 0 ≤ r := norm_nonneg _
  have hlog : r * |Real.log r| ≤ 1 + r ^ 2 := by
    rcases eq_or_lt_of_le hr0 with h | h
    · simp [← h]
    rcases le_total r 1 with h' | h'
    · have := Real.abs_log_mul_self_lt r h h'
      rw [mul_comm, abs_mul, abs_of_nonneg hr0] at this
      nlinarith [abs_nonneg (Real.log r)]
    · rw [abs_of_nonneg (Real.log_nonneg h')]
      nlinarith [Real.log_le_sub_one_of_pos h]
  have hn : ‖log (1 - z)‖ ≤ |Real.log r| + π := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    exact add_le_add le_rfl (abs_arg_le_pi _)
  calc ‖z + (1 - z) * log (1 - z)‖ ≤ ‖z‖ + r * (|Real.log r| + π) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, ← hr]
        exact mul_le_mul_of_nonneg_left hn hr0
    _ ≤ 6 * (1 + ‖z‖) ^ 2 := by
        nlinarith [Real.pi_lt_four, Real.pi_pos, pow_le_pow_left₀ hr0 hr1 2,
          mul_le_mul hr1 Real.pi_lt_four.le Real.pi_pos.le (by linarith)]

/-- The integrand of the Borel sum in the direction `α`. -/
def integrand (τ : ℂ) (α t : ℝ) : ℂ :=
  (Circle.exp α : ℂ) * exp (-(t * Circle.exp α)) * logTransform (t * Circle.exp α * τ)

theorem measurable_integrand (τ : ℂ) (α : ℝ) : Measurable (integrand τ α) := by
  unfold integrand logTransform
  fun_prop

/-- The dominating function of the integrand. -/
def bound (T t : ℝ) : ℝ := 6 * max 1 (8 * T) ^ 2 * Real.exp (-(1 / 4) * t)

theorem norm_integrand_le {τ : ℂ} {α t : ℝ} (hα : 1 / 2 ≤ Real.cos α) (ht : 0 < t) :
    ‖integrand τ α t‖ ≤ bound ‖τ‖ t := by
  have h1 : ‖exp (-((t : ℂ) * Circle.exp α))‖ ≤ Real.exp (-t / 2) := by
    rw [norm_exp, neg_re, re_ofReal_mul, Circle.coe_exp, exp_ofReal_mul_I_re]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h2 : ‖logTransform (t * Circle.exp α * τ)‖ ≤ 6 * (1 + t * ‖τ‖) ^ 2 := by
    simpa [abs_of_pos ht] using norm_logTransform_le (t * Circle.exp α * τ)
  set M := max 1 (8 * ‖τ‖)
  have h3 : 1 + t * ‖τ‖ ≤ M * Real.exp (t / 8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (le_trans zero_le_one (le_max_left _ _)))
    nlinarith [le_max_left (1 : ℝ) (8 * ‖τ‖), le_max_right (1 : ℝ) (8 * ‖τ‖)]
  calc ‖integrand τ α t‖ ≤ Real.exp (-t / 2) * (6 * (M * Real.exp (t / 8)) ^ 2) := by
        rw [integrand, norm_mul, norm_mul, norm_circle, one_mul]
        exact mul_le_mul h1 (h2.trans (by gcongr)) (norm_nonneg _) (Real.exp_nonneg _)
    _ = bound ‖τ‖ t := by
        have he : Real.exp (-t / 2) * Real.exp (t / 8) ^ 2 = Real.exp (-(1 / 4) * t) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        rw [bound, mul_pow, ← he]; ring

theorem integrableOn_bound (T : ℝ) : IntegrableOn (bound T) (Set.Ioi 0) := by
  show IntegrableOn (fun t => 6 * max 1 (8 * T) ^ 2 * Real.exp (-(1 / 4) * t)) _
  exact (exp_neg_integrableOn_Ioi 0 (by norm_num)).const_mul _

/-- The limits of the integrand on the two sides: `e = ± π i` is taken off the logarithm. -/
theorem hasLateralLimit_log {τ : ℂ} {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝 0) (hsin : ∀ᶠ α in l, (Circle.exp α * τ).im ≠ 0) (lim : ℝ → ℂ)
    (hlim : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun α => integrand τ α t) l (𝓝 (lim t))) :
    HasLateralLimit (logPair.series 1) τ l (∫ t in Set.Ioi 0, lim t) ∧
      IntegrableOn lim (Set.Ioi 0) := by
  have hcos : ∀ᶠ α in l, 1 / 2 ≤ Real.cos α :=
    ((Real.continuous_cos.tendsto 0).eventually
      (eventually_ge_nhds (by simp; norm_num))).filter_mono hl
  have hb : ∀ᶠ α in l, ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ‖integrand τ α t‖ ≤ bound ‖τ‖ t := by
    filter_upwards [hcos] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_integrand_le hα ht
  have hsum : ∀ᶠ α in l, HasBorelSumAlong (logPair.series 1) τ α
      (∫ t in Set.Ioi 0, integrand τ α t) := by
    filter_upwards [hsin, hb] with α hα hbα
    refine ⟨logTransform, hasFPowerSeriesAt_logTransform, fun t ht => ?_, ?_⟩
    · refine analyticAt_logTransform ?_
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · refine mem_slitPlane_iff.mpr (Or.inr ?_)
        rw [sub_im, mul_assoc, im_ofReal_mul]
        simpa using mul_ne_zero ht0 hα
    · exact intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_bound _).mono' (measurable_integrand τ α).aestronglyMeasurable hbα)
        tendsto_id
  have hT := tendsto_integral_filter_of_dominated_convergence (bound ‖τ‖)
    (Eventually.of_forall fun α => (measurable_integrand τ α).aestronglyMeasurable) hb
    (integrableOn_bound _) hlim
  refine ⟨⟨(hsum.mono fun α h => ⟨_, h⟩).frequently, fun ε hε => ?_⟩, ?_⟩
  · filter_upwards [hsum, (tendsto_iff_norm_sub_tendsto_zero.mp hT).eventually
      (eventually_lt_nhds hε)] with α h1 h2 s' hs'
    rwa [hasBorelSumAlong_unique hs' h1]
  · obtain ⟨u, hu⟩ := exists_seq_tendsto l
    refine (integrableOn_bound ‖τ‖).mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (measurable_integrand τ (u n)).aestronglyMeasurable)
      (hlim.mono fun t ht => ht.comp hu)) ?_
    filter_upwards [hlim, ae_restrict_mem measurableSet_Ioi] with t ht htpos
    exact le_of_tendsto ht.norm (hcos.mono fun α hα => norm_integrand_le hα htpos)

theorem eventually_im_ne_zero {τ : ℂ} (hτ : τ ≠ 0) :
    ∀ᶠ α in 𝓝[≠] (0 : ℝ), ((Circle.exp α : ℂ) * τ).im ≠ 0 := by
  by_cases h : τ.im = 0
  · have hre : τ.re ≠ 0 := fun e => hτ (Complex.ext e h)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
      self_mem_nhdsWithin] with α hα hα0
    rw [mul_im, h, mul_zero, zero_add, Circle.coe_exp, exp_ofReal_mul_I_im]
    refine mul_ne_zero (fun hs => hα0 ?_) hre
    exact (Real.sin_eq_zero_iff_of_lt_of_lt hα.1 hα.2).mp hs
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have hc : Continuous fun α : ℝ => ((Circle.exp α : ℂ) * τ).im := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using h)

theorem tendsto_integrand {τ : ℂ} {l : Filter ℝ} (hl : l ≤ 𝓝 0) {t : ℝ} {v : ℂ}
    (h : Tendsto (fun α : ℝ => log (1 - t * Circle.exp α * τ)) l (𝓝 v)) :
    Tendsto (fun α => integrand τ α t) l (𝓝 (exp (-(t : ℂ)) * (t * τ + (1 - t * τ) * v))) := by
  have hu : Tendsto (fun α : ℝ => (Circle.exp α : ℂ)) l (𝓝 1) :=
    ((by fun_prop : Continuous fun α : ℝ => (Circle.exp α : ℂ)).tendsto' 0 1 (by simp)).mono_left hl
  have hz := ((hu.const_mul (t : ℂ)).mul_const τ)
  simpa [integrand, logTransform] using
    (hu.mul ((hu.const_mul (t : ℂ)).neg.cexp)).mul (hz.add ((hz.const_sub 1).mul h))

theorem tendsto_integrand_of_mem_slitPlane {τ : ℂ} {l : Filter ℝ} (hl : l ≤ 𝓝 0) {t : ℝ}
    (h : 1 - (t : ℂ) * τ ∈ slitPlane) :
    Tendsto (fun α => integrand τ α t) l (𝓝 (exp (-(t : ℂ)) * logTransform (t * τ))) := by
  refine tendsto_integrand hl (Tendsto.clog ?_ h)
  exact ((by fun_prop : Continuous fun α : ℝ => 1 - (t : ℂ) * Circle.exp α * τ).tendsto' 0 _
    (by simp)).mono_left hl

/-- Off the cut the two lateral limits agree. -/
theorem hasLateralLimit_log_off {θ s : ℝ} (hs : 0 < s) (hθ : (Circle.exp θ : ℂ) ≠ 1) :
    ∃ v, HasLateralLimit (logPair.series 1) ((s : ℂ) * Circle.exp θ) (𝓝[>] 0) v ∧
      HasLateralLimit (logPair.series 1) ((s : ℂ) * Circle.exp θ) (𝓝[<] 0) v := by
  set τ := (s : ℂ) * Circle.exp θ
  have hτ : τ ≠ 0 := mul_ne_zero (by exact_mod_cast hs.ne') (Circle.coe_ne_zero _)
  have hslit : ∀ t : ℝ, 0 < t → 1 - (t : ℂ) * τ ∈ slitPlane := by
    intro t ht
    have hts : 0 < t * s := mul_pos ht hs
    have he : (t : ℂ) * τ = ((t * s : ℝ) : ℂ) * Circle.exp θ := by simp [τ, mul_assoc]
    rw [mem_slitPlane_iff, he, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, one_re, one_im]
    by_cases him : (Circle.exp θ : ℂ).im = 0
    · refine Or.inl ?_
      have hn := normSq_eq_norm_sq (Circle.exp θ : ℂ)
      rw [norm_circle, normSq_apply, him] at hn
      have : (Circle.exp θ : ℂ).re = -1 := by
        rcases mul_self_eq_one_iff.mp (by simpa using hn) with h | h
        · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) hθ
        · simpa [Circle.coe_exp, exp_ofReal_mul_I_re] using h
      rw [this]; linarith
    · exact Or.inr (by simpa using mul_ne_zero hts.ne' him)
  have hlim : ∀ (l : Filter ℝ), l ≤ 𝓝 0 → ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun α => integrand τ α t) l (𝓝 (exp (-(t : ℂ)) * logTransform (t * τ))) :=
    fun l hl => (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      tendsto_integrand_of_mem_slitPlane hl (hslit t ht)
  exact ⟨_, (hasLateralLimit_log nhdsWithin_le_nhds ((eventually_im_ne_zero hτ).filter_mono
      (nhdsWithin_mono (s := Set.Ioi 0) 0 fun _ h => ne_of_gt h)) _ (hlim _ nhdsWithin_le_nhds)).1,
    (hasLateralLimit_log nhdsWithin_le_nhds ((eventually_im_ne_zero hτ).filter_mono
      (nhdsWithin_mono (s := Set.Iio 0) 0 fun _ h => ne_of_lt h)) _ (hlim _ nhdsWithin_le_nhds)).1⟩

/-- On the cut the upper limit exceeds the lower one by `2 π i τ exp (-1/τ)`. -/
theorem hasLateralLimit_log_cut {s : ℝ} (hs : 0 < s) :
    ∃ a b, HasLateralLimit (logPair.series 1) (s : ℂ) (𝓝[>] 0) a ∧
      HasLateralLimit (logPair.series 1) (s : ℂ) (𝓝[<] 0) b ∧
      a - b = 2 * π * I * s * exp (-1 / (s : ℂ)) := by
  classical
  let side : ℂ → ℝ → ℂ := fun e t => exp (-(t : ℂ)) * ((t : ℂ) * s + (1 - (t : ℂ) * s) *
    if t < 1 / s then log (1 - (t : ℂ) * s) else (Real.log (t * s - 1) : ℂ) + e)
  have hpt : ∀ (e : ℂ) (l : Filter ℝ) (S : Set ℂ), l ≤ 𝓝 0 →
      (∀ᶠ α in l, ∀ t : ℝ, 0 < t → 1 - (t : ℂ) * Circle.exp α * s ∈ S) →
      (∀ z : ℂ, z.re < 0 → z.im = 0 →
        Tendsto log (𝓝[S] z) (𝓝 (Real.log ‖z‖ + e))) →
      ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        Tendsto (fun α => integrand s α t) l (𝓝 (side e t)) := by
    intro e l S hl hS hlog
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      Measure.ae_ne (volume.restrict (Set.Ioi 0)) (1 / s)] with t ht hts
    rcases lt_or_gt_of_ne hts with h | h
    · simp only [side, if_pos h]
      refine tendsto_integrand_of_mem_slitPlane hl (mem_slitPlane_iff.mpr (Or.inl ?_))
      rw [lt_div_iff₀ hs] at h
      simpa using h
    · simp only [side, if_neg h.not_gt]
      rw [div_lt_iff₀ hs] at h
      refine tendsto_integrand hl ?_
      have hw : ‖1 - (t : ℂ) * s‖ = t * s - 1 := by
        rw [← ofReal_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]
        ring
      rw [← hw]
      refine (hlog _ (by simpa using h) (by simp)).comp (tendsto_nhdsWithin_iff.mpr
        ⟨?_, hS.mono fun α hα => hα t ht⟩)
      exact ((by fun_prop : Continuous fun α : ℝ => 1 - (t : ℂ) * Circle.exp α * s).tendsto' 0 _
        (by simp)).mono_left hl
  have him : ∀ (t α : ℝ), (1 - (t : ℂ) * Circle.exp α * s).im = -(t * s * Real.sin α) := by
    intro t α
    rw [sub_im, mul_im, mul_im, Circle.coe_exp, exp_ofReal_mul_I_im]
    simp; ring
  have hτ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hup := hpt (-(π * I)) (𝓝[>] 0) {z : ℂ | z.im < 0} nhdsWithin_le_nhds
    (by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with α hα t ht
      simp only [him]
      exact neg_lt_zero.mpr (mul_pos (mul_pos ht hs) (Real.sin_pos_of_mem_Ioo hα)))
    (fun z h h' => by
      simpa [← sub_eq_add_neg] using tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero h h')
  have hlo := hpt (π * I) (𝓝[<] 0) {z : ℂ | 0 ≤ z.im} nhdsWithin_le_nhds
    (by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with α hα t ht
      simp only [him]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_pos ht hs).le
        (Real.sin_neg_of_neg_of_neg_pi_lt hα.2 hα.1).le))
    (fun z h h' => tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero h h')
  obtain ⟨ha, hai⟩ := hasLateralLimit_log nhdsWithin_le_nhds ((eventually_im_ne_zero hτ).filter_mono
    (nhdsWithin_mono (s := Set.Ioi 0) 0 fun _ h => ne_of_gt h)) _ hup
  obtain ⟨hb, hbi⟩ := hasLateralLimit_log nhdsWithin_le_nhds ((eventually_im_ne_zero hτ).filter_mono
    (nhdsWithin_mono (s := Set.Iio 0) 0 fun _ h => ne_of_lt h)) _ hlo
  refine ⟨_, _, ha, hb, ?_⟩
  rw [← integral_sub hai hbi]
  have hsub : ∀ t : ℝ, side (-(π * I)) t - side (π * I) t = (Set.Ici (1 / s)).indicator
      (fun t : ℝ => 2 * π * I * exp (-(t : ℂ)) * ((t : ℂ) * s - 1)) t := by
    intro t
    by_cases h : t < 1 / s
    · simp only [side, if_pos h, Set.indicator, Set.mem_Ici, not_le.mpr h, if_false]
      ring
    · simp only [side, if_neg h, Set.indicator, Set.mem_Ici, not_lt.mp h, if_true]
      ring
  rw [funext hsub, setIntegral_indicator measurableSet_Ici, Set.inter_eq_self_of_subset_right
    (show Set.Ici (1 / s) ⊆ Set.Ioi 0 from fun x hx => (one_div_pos.mpr hs).trans_le hx),
    integral_Ici_eq_integral_Ioi]
  let P : ℝ → ℂ := fun t => -(2 * π * I) * exp (-(t : ℂ)) * ((t : ℂ) * s - 1 + s)
  have hP : ∀ x ∈ Set.Ici (1 / s),
      HasDerivAt P (2 * π * I * exp (-(x : ℂ)) * ((x : ℂ) * s - 1)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) x := by
      exact ((hasDerivAt_id x).ofReal_comp).neg
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * s - 1 + s) (s : ℂ) x := by
      simpa using ((((hasDerivAt_id x).ofReal_comp).mul_const (s : ℂ)).sub_const 1).add_const
        (s : ℂ)
    refine ((h1.cexp.const_mul (-(2 * π * I))).mul h2).congr_deriv ?_
    ring
  have hint : IntegrableOn (fun t : ℝ => 2 * π * I * exp (-(t : ℂ)) * ((t : ℂ) * s - 1))
      (Set.Ioi (1 / s)) := by
    refine ((hai.sub hbi).congr_fun (fun t _ => hsub t) measurableSet_Ioi).mono_set
      (Set.Ioi_subset_Ioi (one_div_pos.mpr hs).le) |>.congr_fun (fun t ht => ?_) measurableSet_Ioi
    exact Set.indicator_of_mem (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le) _
  have hlimP : Tendsto P atTop (𝓝 0) := by
    have e1 : Tendsto (fun t : ℝ => exp (-(t : ℂ))) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_mul (a := 1) (by simp)
    have e2 : Tendsto (fun t : ℝ => (t : ℂ) * exp (-(t : ℂ))) atTop (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos))
      simpa [Function.comp_def] using this
    have := ((e2.const_mul (s : ℂ)).add (e1.const_mul ((s : ℂ) - 1))).const_mul (-(2 * π * I))
    rw [mul_zero, mul_zero, add_zero, mul_zero] at this
    exact this.congr fun t => by simp only [P]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hP hint hlimP]
  simp only [P]
  push_cast
  rw [show -(1 / (s : ℂ)) = -1 / (s : ℂ) by ring, one_div, inv_mul_cancel₀ hτ]
  ring

theorem continuesOutside_log (Ω : Set ℂ) (hΩ : (1 : ℂ) ∈ Ω) :
    (logPair.series 1).ContinuesOutside Ω := by
  refine ⟨(isGevreyOne_iff_radius_pos _).mp ⟨1, fun n => ?_⟩, fun γ h0 hγ => ?_⟩
  · simp only [logPair, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_mk]
    split_ifs
    · simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le (Nat.sub_le n 2))
    · simp
  have hne : ∀ t, 1 - γ t ≠ 0 := fun t h => by
    rcases eq_or_ne t 0 with rfl | ht
    · simp [h0] at h
    · exact hγ t ht (sub_eq_zero.mp h ▸ hΩ)
  let δ : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨1 - γ t, hne t⟩, by fun_prop⟩
  have hδ : δ 0 = ⟨exp 0, exp_ne_zero 0⟩ := Subtype.ext (by simp [δ, h0])
  let L := isCoveringMap_exp.liftPath δ 0 hδ
  have hL : ∀ t, exp (L t) = 1 - γ t := fun t =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftPath_lifts δ 0 hδ) t)
  have hL0 : L 0 = 0 := isCoveringMap_exp.liftPath_zero δ 0 hδ
  let b : unitInterval → ℂ → ℂ := fun t z => L t + log ((1 - z) / (1 - γ t))
  have hb : ∀ s t, (1 - γ s) / (1 - γ t) ∈ slitPlane → AnalyticAt ℂ (b t) (γ s) := fun s t h =>
    analyticAt_const.add ((analyticAt_const.sub analyticAt_id).div_const.clog h)
  refine ⟨fun t z => z + (1 - z) * b t z, ?_, fun t => ?_, fun t => ?_⟩
  · rw [h0]
    have h := hasFPowerSeriesAt_logTransform
    unfold logTransform at h
    simpa [b, hL0, h0] using h
  · exact analyticAt_id.add ((analyticAt_const.sub analyticAt_id).mul
      (hb t t (by simp [div_self (hne t)])))
  have hin : ∀ᶠ s in 𝓝 t, (1 - γ s) / (1 - γ t) ∈ slitPlane :=
    (((continuous_const.sub γ.continuous).div_const _).tendsto t).eventually_mem
      (isOpen_slitPlane.mem_nhds (by simp [div_self (hne t)]))
  have hsmall : ∀ᶠ s in 𝓝 t, ‖b t (γ s) - L s‖ < 1 := by
    have hc : ContinuousAt (fun s => b t (γ s) - L s) t :=
      ((hb t t (by simp [div_self (hne t)])).continuousAt.comp γ.continuous.continuousAt).sub
        L.continuous.continuousAt
    exact hc.norm.eventually_lt continuousAt_const (by simp [b, div_self (hne t)])
  filter_upwards [hin, hsmall] with s hs hs1
  have hbs : AnalyticAt ℂ (b s) (γ s) := hb s s (by simp [div_self (hne s)])
  have hd := ((hb s t hs).continuousAt.sub hbs.continuousAt).norm.eventually_lt
    (continuousAt_const (y := (1 : ℝ))) (by simpa [b, div_self (hne s)] using hs1)
  have hz1 : ∀ᶠ z in 𝓝 (γ s), 1 - z ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (hne s)
  filter_upwards [hd, hz1] with z hz hz'
  have he : exp (b t z) = exp (b s z) := by
    simp only [b]
    rw [exp_add, exp_add, hL, hL, exp_log (div_ne_zero hz' (hne t)),
      exp_log (div_ne_zero hz' (hne s)), mul_div_cancel₀ _ (hne t), mul_div_cancel₀ _ (hne s)]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hn; simp [hn]
  · exfalso
    simp only [Pi.sub_apply] at hz
    rw [hn, add_sub_cancel_left] at hz
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    simp [abs_of_pos Real.pi_pos, Complex.norm_intCast] at hz
    nlinarith [Real.pi_gt_three]

/-- The Stokes constants of `logPair`: `2 π i` at the point `1` and no others. -/
def logConstants (σ σ' : Fin 2) (k : ℤ) : ℂ :=
  if σ = 1 ∧ σ' = 0 ∧ k = 0 then 2 * π * I else 0

theorem hasLateralLimit_X (τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (PowerSeries.X : PowerSeries ℂ) τ l τ := by
  refine hasLateralLimit_of_eventually (Filter.Eventually.filter_mono hl ?_)
  have hc : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < Real.cos θ :=
    continuous_const.continuousAt.eventually_lt Real.continuous_cos.continuousAt (by simp)
  filter_upwards [hc] with θ hθ
  simpa using hasBorelSumAlong_linear 0 1 τ θ hθ

theorem isStokesData_logPair : logPair.IsStokesData logConstants := by
  have hsp : logPair.singularPoint = pair.singularPoint := rfl
  refine ⟨fun σ => ?_, fun σ σ' k h => ?_, fun θ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · fin_cases σ
    · simpa [logPair] using continuesOutside_linear 0 1 _
    · exact continuesOutside_log _ ⟨0, 0, by simp [hsp, singularPoint_pair]⟩
  · rw [logConstants, if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    simp [hsp, singularPoint_pair] at h
  set τ := (t : ℂ) * Circle.exp θ with hτ
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, HasLateralLimit (logPair.series 1) τ (𝓝[>] 0) a ∧
      HasLateralLimit (logPair.series 1) τ (𝓝[<] 0) b ∧
      a - b = if (Circle.exp θ : ℂ) = 1 then 2 * π * I * τ * exp (-1 / τ) else 0 := by
    split_ifs with h
    · obtain ⟨a, b, h1⟩ := hasLateralLimit_log_cut ht.1
      exact ⟨a, b, by simpa [hτ, h] using h1⟩
    · obtain ⟨v, h1, h2⟩ := hasLateralLimit_log_off ht.1 h
      exact ⟨v, v, h1, h2, sub_self v⟩
  refine ⟨![τ, a], ![τ, b], fun σ => ?_, fun σ => ?_⟩
  · fin_cases σ
    · exact ⟨hasLateralLimit_X _ nhdsWithin_le_nhds, hasLateralLimit_X _ nhdsWithin_le_nhds⟩
    · exact ⟨ha, hb⟩
  fin_cases σ
  · simp [logConstants]
  by_cases h : (Circle.exp θ : ℂ) = 1
  · have hmem : ((0 : Fin 2), (0 : ℤ)) ∈ logPair.onRay 1 θ :=
      ⟨1, one_pos, by simp [hsp, singularPoint_pair, h]⟩
    have hsum := hasSum_single (L := SummationFilter.unconditional _)
      (f := fun p : logPair.onRay 1 θ => logConstants 1 p.1.1 p.1.2 *
        exp (-logPair.singularPoint 1 p.1.1 p.1.2 / τ) * ![τ, b] p.1.1)
      (⟨_, hmem⟩ : logPair.onRay 1 θ) fun p hp => ?_
    · convert hsum using 1
      all_goals first
        | rfl
        | (simp [hab, h, hsp, logConstants, singularPoint_pair]; ring)
    · have : ¬ (p.1.1 = 0 ∧ p.1.2 = 0) := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
      simp [logConstants, this]
  · have hv : a = b := sub_eq_zero.mp (by rw [hab, if_neg h])
    convert hasSum_zero using 2
    · rename_i p
      have : ¬ (p.1.1 = 0 ∧ p.1.2 = 0) := fun e => h <| by
        obtain ⟨⟨q, k⟩, u, hu, hp⟩ := p
        obtain ⟨rfl, rfl⟩ := e
        simp [hsp, singularPoint_pair] at hp
        have hn := congrArg norm hp
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_one, norm_real, Real.norm_eq_abs,
          abs_of_pos hu] at hn
        simpa [← hn] using hp.symm
      simp [logConstants, this]
    · simp [hv]

/-- The opposite sign is wrong. -/
theorem not_isStokesData_logPair_neg : ¬ logPair.IsStokesData (-logConstants) := by
  rintro ⟨-, -, h⟩
  obtain ⟨r, hr, h⟩ := h 0
  obtain ⟨u, l, hul, hsum⟩ := h (r / 2) ⟨by positivity, by linarith⟩
  have hs : (0 : ℝ) < r / 2 := by positivity
  obtain ⟨a, b, ha, hb, hab⟩ := hasLateralLimit_log_cut hs
  have hu : u 1 = a := hasLateralLimit_unique (hul 1).1 (by simpa using ha)
  have hl : l 1 = b := hasLateralLimit_unique (hul 1).2 (by simpa using hb)
  have hl0 : l 0 = ((r / 2 : ℝ) : ℂ) := hasLateralLimit_unique (hul 0).2
    (by simpa [logPair] using hasLateralLimit_X _ nhdsWithin_le_nhds)
  have hsp : logPair.singularPoint = pair.singularPoint := rfl
  have hmem : ((0 : Fin 2), (0 : ℤ)) ∈ logPair.onRay 1 0 :=
    ⟨1, one_pos, by simp [hsp, singularPoint_pair]⟩
  have h1 := (hasSum_single (⟨_, hmem⟩ : logPair.onRay 1 0) fun p hp => ?_).unique (hsum 1)
  · rw [hu, hl, hab] at h1
    simp [hsp, logConstants, singularPoint_pair, hl0] at h1
    have hne : (2 * π * I * ((r / 2 : ℝ) : ℂ) * exp (-1 / ((r / 2 : ℝ) : ℂ))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_pi_I_ne_zero (by exact_mod_cast hs.ne')) (exp_ne_zero _)
    apply hne
    push_cast at h1 ⊢
    linear_combination (-1 / 2 : ℂ) * h1
  · have : ¬ (p.1.1 = 0 ∧ p.1.2 = 0) := fun e => hp (Subtype.ext (Prod.ext e.1 e.2))
    simp [logConstants, this]

/-- The points of a chain. -/
def points {J : Type*} (F : ExponentialFamily J) (a : J) (c : List (J × ℤ)) : List ℂ :=
  List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c

theorem points_cons {J : Type*} (F : ExponentialFamily J) (a : J) (p : J × ℤ) (c : List (J × ℤ)) :
    points F a (p :: c) = F.singularPoint a p.1 p.2 :: points F p.1 c := rfl

theorem im_singularPoint {J : Type*} (F : ExponentialFamily J) (a b : J) (k : ℤ) :
    (F.singularPoint a b k).im = (F.action a / (2 * π * I)).im -
      (F.action b / (2 * π * I)).im + 2 * π * k := by
  simp [singularPoint, sub_div]

theorem sum_im_points {J : Type*} (F : ExponentialFamily J) (a : J) (c : List (J × ℤ)) :
    ((points F a c).map Complex.im).sum = (F.action a / (2 * π * I)).im -
      (F.action ((a :: c.map Prod.fst).getLast (List.cons_ne_nil _ _)) / (2 * π * I)).im +
      2 * π * ((c.map Prod.snd).sum : ℤ) := by
  induction c generalizing a with
  | nil => simp [points]
  | cons p c ih =>
    simp only [points_cons, List.map_cons, List.sum_cons, ih, im_singularPoint,
      List.getLast_cons (List.cons_ne_nil _ _)]
    push_cast
    ring

theorem exists_mem_points {J : Type*} (F : ExponentialFamily J) {a : J} {c : List (J × ℤ)}
    {p : J × ℤ} (hp : p ∈ c) : ∃ x, F.singularPoint x p.1 p.2 ∈ points F a c := by
  induction c generalizing a with
  | nil => simp at hp
  | cons q c ih =>
    rw [points_cons]
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨a, List.mem_cons_self ..⟩
    · obtain ⟨x, hx⟩ := ih h (a := q.1)
      exact ⟨x, List.mem_cons_of_mem _ hx⟩

theorem points_subset {J : Type*} (F : ExponentialFamily J) (a : J) (c : List (J × ℤ)) :
    ∀ z ∈ points F a c, ∃ x, ∃ p ∈ c, F.singularPoint x p.1 p.2 = z := by
  induction c generalizing a with
  | nil => simp [points]
  | cons q c ih =>
    rw [points_cons]
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact ⟨a, q, List.mem_cons_self .., rfl⟩
    · obtain ⟨x, p, hp, h⟩ := ih q.1 z h
      exact ⟨x, p, List.mem_cons_of_mem _ hp, h⟩

/-- With finitely many indices only finitely many chains in a half-plane have a given degree, so
the sums in the Stokes matrices are finite. -/
theorem finite_setOf_isChain {J : Type*} [Finite J] (F : ExponentialFamily J) (a b : J) (n : ℤ) :
    {c | F.IsChain upperHalf a b n c}.Finite ∧ {c | F.IsChain lowerHalf a b n c}.Finite := by
  classical
  cases nonempty_fintype J
  suffices key : ∀ (H : Set ℂ) (e : ℝ), |e| = 1 → (∀ z ∈ H, 0 ≤ e * z.im) →
      {c | F.IsChain H a b n c}.Finite by
    refine ⟨key _ 1 abs_one fun z hz => ?_, key _ (-1) (by simp) fun z hz => ?_⟩
    · rcases hz with h | ⟨h, -⟩ <;> linarith
    · rcases hz with h | ⟨h, -⟩ <;> linarith
  intro H e he hH
  let v : J → ℝ := fun x => (F.action x / (2 * π * I)).im
  set B : ℝ := ∑ x, |v x| with hB
  obtain ⟨N, hN⟩ := exists_nat_gt (|v a - v b + 2 * π * n| + 2 * B)
  let P : Finset (J × ℤ) := Finset.univ ×ˢ Finset.Icc (-(N : ℤ)) N
  let Z : Finset ℂ := ((Finset.univ : Finset J) ×ˢ P).image fun q =>
    F.singularPoint q.1 q.2.1 q.2.2
  have hmem : ∀ c, F.IsChain H a b n c → ∀ p ∈ c, p ∈ P := by
    intro c hc p hp
    obtain ⟨x, hx⟩ := exists_mem_points F hp (a := a)
    have hpos : ∀ y ∈ (points F a c).map (fun z => e * z.im), 0 ≤ y := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hH z (hc.2.2.1 z hz)
    have hle := List.single_le_sum hpos _ (List.mem_map.mpr ⟨_, hx, rfl⟩)
    have hsum : ((points F a c).map fun z => e * z.im).sum = e * (v a - v b + 2 * π * n) := by
      rw [List.sum_map_mul_left, sum_im_points, hc.1, hc.2.1]
    rw [hsum] at hle
    have h0 := hH _ (hc.2.2.1 _ hx)
    have habs : |(F.singularPoint x p.1 p.2).im| ≤ |v a - v b + 2 * π * n| := by
      have := abs_le_abs_of_nonneg h0 hle
      rwa [abs_mul, abs_mul, he, one_mul, one_mul] at this
    rw [im_singularPoint] at habs
    have hbx : |v x| ≤ B := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ x)
    have hbp : |v p.1| ≤ B := Finset.single_le_sum (f := fun x => |v x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ p.1)
    have hk : |(p.2 : ℝ)| ≤ N := by
      have h1 : |2 * π * (p.2 : ℝ)| ≤ |v a - v b + 2 * π * n| + 2 * B := by
        have h2 := abs_le.mp habs
        have h3 := abs_le.mp hbx
        have h4 := abs_le.mp hbp
        exact abs_le.mpr ⟨by simp only [v] at *; linarith, by simp only [v] at *; linarith⟩
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at h1
      nlinarith [abs_nonneg (p.2 : ℝ), Real.pi_gt_three]
    simp only [P, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    have := abs_le.mp hk
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  refine ((List.finite_length_le {p // p ∈ P} Z.card).image (List.map Subtype.val)).subset ?_
  intro c hc
  have hnd : (points F a c).Nodup := hc.2.2.2.imp fun {z w} h he => by
    subst he
    rw [mul_conj, ofReal_im] at h
    exact lt_irrefl _ h
  have hsub : (points F a c).toFinset ⊆ Z := by
    intro z hz
    obtain ⟨x, p, hp, rfl⟩ := points_subset F a c z (List.mem_toFinset.mp hz)
    exact Finset.mem_image.mpr ⟨(x, p), Finset.mem_product.mpr ⟨Finset.mem_univ x, hmem c hc p hp⟩,
      rfl⟩
  have hlen : (points F a c).length = c.length := by simp [points]
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, hlen] at this
  exact ⟨c.attach.map fun p => ⟨p.1, hmem c hc p.1 p.2⟩, by simpa using this,
    by simp [Function.comp_def, List.attach_map_subtype_val]⟩

/-- A continuation along a segment from `0` is a single function, analytic on the segment. -/
theorem exists_analyticAt_of_continuesAlong {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {γ : C(unitInterval, ℂ)} {w : ℂ} (hw : w ≠ 0) (hγ : ∀ t : unitInterval, γ t = (t : ℝ) * w)
    (h : ContinuesAlong p γ) :
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g p 0 ∧ ∀ t : unitInterval, AnalyticAt ℂ g (γ t) := by
  obtain ⟨G, h0, ha, hc⟩ := h
  choose q hq using ha
  let pr : ℂ → unitInterval := fun z => Set.projIcc 0 1 zero_le_one (z / w).re
  have hpr : Continuous pr := continuous_projIcc.comp (by fun_prop)
  have hprγ (t : unitInterval) : pr (γ t) = t := by
    simp [pr, hγ, mul_div_cancel_right₀ _ hw]
  let g : ℂ → ℂ := fun z => (q (pr z)).sum (z - γ (pr z))
  have key (t : unitInterval) : g =ᶠ[𝓝 (γ t)] G t := by
    obtain ⟨r, hr⟩ := hq t
    have ht : Tendsto pr (𝓝 (γ t)) (𝓝 t) := by simpa only [hprγ] using hpr.tendsto (γ t)
    have hγt : Tendsto (fun z => γ (pr z)) (𝓝 (γ t)) (𝓝 (γ t)) := (γ.continuous.tendsto t).comp ht
    have e1 : Tendsto (fun z => (‖γ (pr z) - γ t‖₊ + ‖z - γ (pr z)‖₊ : ENNReal)) (𝓝 (γ t))
        (𝓝 0) := by
      have := ((hγt.sub_const (γ t)).nnnorm.add (tendsto_id.sub hγt).nnnorm)
      simpa using ENNReal.tendsto_coe.mpr this
    filter_upwards [ht.eventually (hc t), e1.eventually (eventually_lt_nhds hr.r_pos)] with z hz hlt
    have h1 : (‖γ (pr z) - γ t‖₊ : ENNReal) < r := lt_of_le_of_lt le_self_add hlt
    have h2 := hr.changeOrigin h1
    rw [add_sub_cancel] at h2
    have h3 : q (pr z) = (q t).changeOrigin (γ (pr z) - γ t) :=
      ((hq (pr z)).congr hz).eq_formalMultilinearSeries h2.hasFPowerSeriesAt
    show (q (pr z)).sum (z - γ (pr z)) = G t z
    rw [h3, ← h2.sum (y := z - γ (pr z)), add_sub_cancel]
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_tsub_iff_left.mpr hlt
  refine ⟨g, ?_, fun t => ⟨q t, (hq t).congr (key t).symm⟩⟩
  have hz : γ 0 = 0 := by simp [hγ]
  exact hz ▸ h0.congr (key 0).symm

/-- In a direction without singular points the Borel transform continues analytically along the
ray, up to any distance. -/
theorem exists_continuation_of_onRay_eq_empty {J : Type} {F : ExponentialFamily J}
    {S : J → J → ℤ → ℂ} (h : F.IsStokesData S) {σ : J} {θ : ℝ} (hθ : F.onRay σ θ = ∅) (R : ℝ) :
    ∃ g : ℂ → ℂ, HasFPowerSeriesAt g (borelSeries (F.series σ)) 0 ∧
      ∀ t ∈ Set.Icc 0 R, AnalyticAt ℂ g (t * Circle.exp θ) := by
  have hR : 0 < |R| + 1 := by positivity
  let γ : C(unitInterval, ℂ) := ⟨fun t => (t : ℝ) * ((|R| + 1 : ℝ) * Circle.exp θ), by fun_prop⟩
  obtain ⟨g, hg, hga⟩ := exists_analyticAt_of_continuesAlong (γ := γ)
    (mul_ne_zero (ofReal_ne_zero.mpr hR.ne') (Circle.coe_ne_zero _)) (fun _ => rfl)
    ((h.1 σ).2 γ (by simp [γ]) fun t ht => by
      rintro ⟨σ', k, hk⟩
      exact (Set.eq_empty_iff_forall_notMem.mp hθ (σ', k)) ⟨t * (|R| + 1),
        mul_pos (lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)) hR, by
          rw [hk]; simp [γ, mul_assoc]⟩)
  refine ⟨g, hg, fun t ht => ?_⟩
  have := hga ⟨t / (|R| + 1), div_nonneg ht.1 hR.le,
    (div_le_one hR).mpr (by linarith [ht.2, le_abs_self R])⟩
  convert this using 1
  show _ = ((t / (|R| + 1) : ℝ) : ℂ) * ((|R| + 1 : ℝ) * Circle.exp θ)
  rw [← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hR.ne']

end Resurgence.StokesSanity

namespace Resurgence.StokesSanity.Branch

open PowerSeries PowerSeries.BorelSummationSanity PowerSeries.LogLaplace ExponentialFamily
open Resurgence.StokesSanity Set

/-! ### Jumps across half-planes for a branch point at `-1` -/

theorem singularPoint_branch_self {J : Type*} (F : ExponentialFamily J) (a : J) (k : ℤ) :
    F.singularPoint a a k = 2 * π * I * k := by
  simp [singularPoint]

/-- The series with Borel transform `log (1 + ζ)` and the series `1`, with prefactors
`exp (-1/τ)` and `1`. -/
def branchFamily : ExponentialFamily (Fin 2) where
  action := ![-(2 * π * I), 0]
  series := ![logSeries, 1]

/-- A single non-zero constant. -/
def single {J : Type*} [DecidableEq J] (a b : J) (k : ℤ) (c : ℂ) : J → J → ℤ → ℂ :=
  fun a' b' k' => if a' = a ∧ b' = b ∧ k' = k then c else 0

/-- The constants of the example. -/
def branchConstants : Fin 2 → Fin 2 → ℤ → ℂ := single 0 1 0 (-(2 * π * I))

theorem singularPoint_branchFamily (a b : Fin 2) (k : ℤ) :
    branchFamily.singularPoint a b k = (![-1, 0] a - ![-1, 0] b : ℂ) + 2 * π * I * k := by
  fin_cases a <;> fin_cases b <;> simp [branchFamily, singularPoint]

/-- The first series is singular at `-1`. -/
theorem singularPoint_zero_one : branchFamily.singularPoint 0 1 0 = -1 := by
  simp [singularPoint_branchFamily]

theorem mem_slitPlane_ray {t θ : ℝ} (ht : 0 < t) (h : (Circle.exp θ : ℂ) ≠ -1) :
    (t : ℂ) * Circle.exp θ ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rw [re_ofReal_mul, im_ofReal_mul, re_circle, im_circle]
  by_cases him : Real.sin θ = 0
  · refine .inl (mul_pos ht ?_)
    have hsq : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases sq_eq_one_iff.mp hsq with hr | hr
    · rw [hr]; exact one_pos
    · exact absurd (Complex.ext (by rw [re_circle, hr]; simp) (by rw [im_circle, him]; simp)) h
  · exact .inr (mul_ne_zero ht.ne' him)

theorem circle_exp_pi : (Circle.exp π : ℂ) = -1 := by simp [Circle.coe_exp]

theorem mem_onRay_iff {θ : ℝ} (hexp : (Circle.exp θ : ℂ) = -1) (p : Fin 2 × ℤ) :
    p ∈ branchFamily.onRay 0 θ ↔ p = (1, 0) := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [singularPoint_branchFamily, hexp] at h
    obtain ⟨j, k⟩ := p
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    fin_cases j
    · simp at h1; linarith
    · simp [Real.pi_ne_zero] at h2
      simp [h2]
  · rintro rfl
    exact ⟨1, one_pos, by rw [hexp, singularPoint_zero_one]; simp⟩

theorem hasSum_onRay {θ : ℝ} (hexp : (Circle.exp θ : ℂ) = -1) (S : Fin 2 → Fin 2 → ℤ → ℂ)
    (τ : ℂ) (lower : Fin 2 → ℂ) :
    HasSum (fun p : branchFamily.onRay 0 θ => S 0 p.1.1 p.1.2 *
      cexp (-branchFamily.singularPoint 0 p.1.1 p.1.2 / τ) * lower p.1.1)
      (S 0 1 0 * cexp (1 / τ) * lower 1) := by
  have h := hasSum_single (f := fun p : branchFamily.onRay 0 θ => S 0 p.1.1 p.1.2 *
      cexp (-branchFamily.singularPoint 0 p.1.1 p.1.2 / τ) * lower p.1.1)
    ⟨(1, 0), (mem_onRay_iff hexp _).mpr rfl⟩
    (fun p hp => absurd (Subtype.ext ((mem_onRay_iff hexp _).mp p.2)) hp)
  simpa [singularPoint_zero_one] using h

theorem lateralLimits_one (τ : ℂ) :
    HasLateralLimit (1 : PowerSeries ℂ) τ (𝓝[>] 0) 1 ∧
      HasLateralLimit (1 : PowerSeries ℂ) τ (𝓝[<] 0) 1 :=
  ⟨hasLateralLimit_one τ nhdsWithin_le_nhds, hasLateralLimit_one τ nhdsWithin_le_nhds⟩

/-- `-2πi` at `-1` is Stokes data of the example: on the negative axis the upper sum of the
first series exceeds the lower one by `-2πi exp (1/τ)` times the second. -/
theorem isStokesData_branchFamily : branchFamily.IsStokesData branchConstants := by
  refine ⟨fun σ => ?_, fun a b k h => ?_, fun θ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · fin_cases σ
    · refine ⟨(isResurgent_eulerLog.1 : 0 < (borelSeries logSeries).radius), fun γ h0 hγ =>
        continuesAlong_logSeries h0 fun t hc => ?_⟩
      rcases eq_or_ne t 0 with rfl | ht
      · simp [h0] at hc
      · exact hγ t ht ⟨1, 0, by simp [singularPoint_zero_one]; linear_combination -hc⟩
    · show (1 : PowerSeries ℂ).ContinuesOutside _
      simpa using continuesOutside_linear 1 0 _
  · simp only [branchConstants, single]
    rw [if_neg]
    rintro ⟨rfl, rfl, rfl⟩
    simp [singularPoint_zero_one] at h
  have hone := lateralLimits_one ((t : ℂ) * Circle.exp θ)
  have hzero : ∀ (σ : Fin 2) (lower : Fin 2 → ℂ),
      (σ = 1 ∨ (Circle.exp θ : ℂ) ≠ -1) → HasSum
        (fun p : branchFamily.onRay σ θ => branchConstants σ p.1.1 p.1.2 *
          cexp (-branchFamily.singularPoint σ p.1.1 p.1.2 / ((t : ℂ) * Circle.exp θ)) *
          lower p.1.1) 0 := by
    intro σ lower hσ
    refine hasSum_zero.congr_fun fun p => ?_
    rw [show branchConstants σ p.1.1 p.1.2 = 0 from ?_, zero_mul, zero_mul]
    simp only [branchConstants, single]
    rw [if_neg]
    rintro ⟨rfl, h1, h2⟩
    obtain ⟨s, hs, hp⟩ := p.2
    rw [h1, h2, singularPoint_zero_one] at hp
    have hs1 : s = 1 := by
      have := congrArg norm hp
      simpa [abs_of_pos hs, eq_comm] using this
    exact hσ.elim (by simp) fun h => h (by simpa [hs1] using hp.symm)
  by_cases hπ : (Circle.exp θ : ℂ) = -1
  · have hτ : (t : ℂ) * Circle.exp θ = (-t : ℂ) := by rw [hπ]; ring
    obtain ⟨a, b, ha, hb, hab⟩ := LogLaplace.exists_lateralBorelSums ht.1
    refine ⟨![a, 1], ![b, 1], fun σ => ?_, fun σ => ?_⟩
    · fin_cases σ
      · rw [hτ]
        exact ⟨hasLateralLimit_of_eventually ha, hasLateralLimit_of_eventually hb⟩
      · exact hone
    · fin_cases σ
      · show HasSum _ (a - b)
        rw [hτ, hab]
        simpa [branchConstants, single, mul_assoc] using
          hasSum_onRay hπ branchConstants (-t) ![b, 1]
      · show HasSum _ ((1 : ℂ) - 1)
        rw [sub_self]; exact hzero 1 _ (.inl rfl)
  · have h := eventually_hasBorelSumAlong (mem_slitPlane_ray ht.1 hπ)
    refine ⟨![laplace 1 ((t : ℂ) * Circle.exp θ), 1], ![laplace 1 ((t : ℂ) * Circle.exp θ), 1],
      fun σ => ?_, fun σ => ?_⟩
    · fin_cases σ
      · exact ⟨hasLateralLimit_of_eventually (h.filter_mono nhdsWithin_le_nhds),
          hasLateralLimit_of_eventually (h.filter_mono nhdsWithin_le_nhds)⟩
      · exact hone
    · rw [sub_self]; exact hzero σ _ (.inr hπ)

/-- Every Stokes data of the example has `-2πi` at `-1`: the larger argument is the plus side. -/
theorem stokesData_branchFamily_eq {S : Fin 2 → Fin 2 → ℤ → ℂ} (h : branchFamily.IsStokesData S) :
    S 0 1 0 = -(2 * π * I) := by
  obtain ⟨r, hr, hS⟩ := h.2.2 π
  obtain ⟨upper, lower, hlat, hsum⟩ := hS (r / 2) ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨a, b, ha, hb, hab⟩ := LogLaplace.exists_lateralBorelSums (half_pos hr)
  have hτ : ((r / 2 : ℝ) : ℂ) * Circle.exp π = (-((r / 2 : ℝ) : ℂ)) := by simp [Circle.coe_exp]
  rw [hτ] at hlat hsum
  have h0 := hlat 0
  have h1 := hlat 1
  have hu := hasLateralLimit_unique h0.1 (hasLateralLimit_of_eventually ha)
  have hl := hasLateralLimit_unique h0.2 (hasLateralLimit_of_eventually hb)
  have hl1 : lower 1 = 1 := hasLateralLimit_unique h1.2 (lateralLimits_one _).2
  have := (hasSum_onRay circle_exp_pi S _ lower).unique (hsum 0)
  rw [hu, hl, hab, hl1, mul_one, ← neg_mul] at this
  exact mul_right_cancel₀ (exp_ne_zero _) this

/-- The series with transform `log (1 + ζ)` has no Stokes data by itself: `-1` is not on its
lattice. -/
theorem not_isStokesData_logSeries_alone (S : Unit → Unit → ℤ → ℂ) :
    ¬ (⟨fun _ => 0, fun _ => logSeries⟩ : ExponentialFamily Unit).IsStokesData S := by
  intro h
  obtain ⟨r, hr, hS⟩ := h.2.2 π
  obtain ⟨upper, lower, hlat, hsum⟩ := hS (r / 2) ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨a, b, ha, hb, hab⟩ := LogLaplace.exists_lateralBorelSums (half_pos hr)
  have hτ : ((r / 2 : ℝ) : ℂ) * Circle.exp π = (-((r / 2 : ℝ) : ℂ)) := by simp [Circle.coe_exp]
  rw [hτ] at hlat hsum
  have hu := hasLateralLimit_unique (hlat ()).1 (hasLateralLimit_of_eventually ha)
  have hl := hasLateralLimit_unique (hlat ()).2 (hasLateralLimit_of_eventually hb)
  have h0 : (⟨fun _ => 0, fun _ => logSeries⟩ : ExponentialFamily Unit).onRay () π = ∅ := by
    refine eq_empty_of_forall_notMem fun p ⟨s, hs, hp⟩ => ?_
    have := congrArg Complex.re hp
    simp [singularPoint, Circle.coe_exp] at this
    linarith
  have : IsEmpty ((⟨fun _ => 0, fun _ => logSeries⟩ : ExponentialFamily Unit).onRay () π) := by
    rw [h0]; infer_instance
  have := (hsum ()).unique hasSum_empty
  rw [hu, hl, hab] at this
  simp [Real.pi_ne_zero, exp_ne_zero] at this

theorem chain_nil {J : Type*} (F : ExponentialFamily J) (H : Set ℂ) (a b : J) (n : ℤ) :
    F.IsChain H a b n [] ↔ a = b ∧ n = 0 := by
  simp [ExponentialFamily.IsChain, eq_comm]

theorem chain_singleton {J : Type*} (F : ExponentialFamily J) (H : Set ℂ) (a b : J) (n : ℤ)
    (p : J × ℤ) :
    F.IsChain H a b n [p] ↔ p.1 = b ∧ p.2 = n ∧ F.singularPoint a p.1 p.2 ∈ H := by
  simp [ExponentialFamily.IsChain]

open Classical in
theorem stokesMatrix_single {J : Type*} [DecidableEq J] (F : ExponentialFamily J) (H : Set ℂ)
    {a b : J} (hab : a ≠ b) (k : ℤ) (c : ℂ) (a' b' : J) (n : ℤ) :
    F.stokesMatrix (single a b k c) H a' b' n =
      (if a' = b' ∧ n = 0 then 1 else 0) +
        if a' = a ∧ b' = b ∧ n = k ∧ F.singularPoint a b k ∈ H then c else 0 := by
  have key : ∀ l, F.IsChain H a' b' n l → chainProduct (single a b k c) a' l ≠ 0 →
      l = [] ∨ a' = a ∧ l = [(b, k)] := by
    intro l _ hne
    rcases l with - | ⟨⟨x, i⟩, l⟩
    · exact .inl rfl
    simp only [chainProduct, mul_ne_zero_iff, single] at hne
    obtain ⟨h1, h2⟩ := hne
    split_ifs at h1 with h
    · obtain ⟨ha, hx, hi⟩ := h
      subst x; subst i
      rcases l with - | ⟨q, l⟩
      · exact .inr ⟨ha, rfl⟩
      · simp [chainProduct, single, hab.symm] at h2
    · simp at h1
  rw [stokesMatrix]
  by_cases h0 : a' = b' ∧ n = 0
  · have hnot : ¬ (a' = a ∧ b' = b ∧ n = k ∧ F.singularPoint a b k ∈ H) := fun h =>
      hab (h.1.symm.trans (h0.1.trans h.2.1))
    rw [if_pos h0, if_neg hnot, add_zero, finsum_eq_single _ []]
    · simp [(chain_nil F H a' b' n).mpr h0, chainProduct]
    · intro l hl
      by_cases hmem : l ∈ {l | F.IsChain H a' b' n l}
      · rw [finsum_eq_if, if_pos hmem]
        by_contra hne
        rcases key l hmem hne with h | ⟨rfl, rfl⟩
        · exact hl h
        · have := ((chain_singleton F H a' b' n _).mp hmem).1
          exact hab (h0.1.trans this.symm)
      · rw [finsum_eq_if, if_neg hmem]
  · rw [if_neg h0, zero_add, finsum_eq_single _ [(b, k)]]
    · rw [finsum_eq_if]
      split_ifs with h h' h'
      · simp [chainProduct, single, h'.1]
      · simp only [mem_ofPred_eq, chain_singleton] at h
        simp only [chainProduct, mul_one, single]
        rw [if_neg]
        rintro ⟨hh, -, -⟩
        exact h' ⟨hh, h.1.symm, h.2.1.symm, hh ▸ h.2.2⟩
      · exact absurd ((chain_singleton F H a' b' n _).mpr
          ⟨h'.2.1.symm, h'.2.2.1.symm, h'.1.symm ▸ h'.2.2.2⟩) h
      · rfl
    · intro l hl
      by_cases hmem : l ∈ {l | F.IsChain H a' b' n l}
      · rw [finsum_eq_if, if_pos hmem]
        by_contra hne
        rcases key l hmem hne with rfl | ⟨-, h⟩
        · exact h0 ((chain_nil F H a' b' n).mp hmem)
        · exact hl h
      · rw [finsum_eq_if, if_neg hmem]

/-- In the example `S⁺` is the identity and `S⁻` has the single further entry `-2πi`. -/
theorem stokesMatrices_branchFamily :
    (∀ a b n, branchFamily.upperStokesMatrix branchConstants a b n =
        if a = b ∧ n = 0 then 1 else 0) ∧
      ∀ a b n, branchFamily.lowerStokesMatrix branchConstants a b n =
        (if a = b ∧ n = 0 then 1 else 0) +
          if a = 0 ∧ b = 1 ∧ n = 0 then -(2 * π * I) else 0 := by
  constructor <;> intro a b n <;>
    simp [upperStokesMatrix, lowerStokesMatrix, branchConstants, stokesMatrix_single,
      singularPoint_zero_one, upperHalf, lowerHalf]

theorem hasSum_branch_identity {M : Fin 2 → Fin 2 → ℤ → ℂ} (σ : Fin 2)
    (hM : ∀ b n, M σ b n = if σ = b ∧ n = 0 then 1 else 0) (τ : ℂ) (G : Fin 2 → ℂ → ℂ) :
    HasSum (fun p : Fin 2 × ℤ => M σ p.1 p.2 *
      cexp (-branchFamily.singularPoint σ p.1 p.2 / τ) * G p.1 τ) (G σ τ) := by
  have h := hasSum_single (f := fun p : Fin 2 × ℤ => M σ p.1 p.2 *
      cexp (-branchFamily.singularPoint σ p.1 p.2 / τ) * G p.1 τ) (σ, 0) fun p hp => by
    have : ¬ (σ = p.1 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1.symm h.2)
    simp [hM, this]
  simpa [hM, singularPoint_branch_self] using h

/-- The upper matrix of the example connects its sums across the upper half-plane. -/
theorem hasUpperHalfPlaneJump_branchFamily :
    branchFamily.HasUpperHalfPlaneJump (branchFamily.upperStokesMatrix branchConstants) := by
  refine ⟨1, one_pos, ![fun τ => laplace 1 τ, fun _ => 1], ![fun τ => laplace 1 τ, fun _ => 1],
    fun σ => ?_, fun τ _ σ => hasSum_branch_identity σ (stokesMatrices_branchFamily.1 σ) τ _⟩
  have him : ∀ τ ∈ {τ : ℂ | 1 < (-1 / τ).im}, 0 < τ.im := fun τ h => im_pos_of_upper one_pos h
  have hne : ∀ τ ∈ {τ : ℂ | 1 < (-1 / τ).im}, τ ≠ 0 := fun τ h h0 => by
    simpa [h0] using him τ h
  have hV : AnalyticOn ℂ (fun τ => laplace 1 τ) {τ : ℂ | 1 < (-1 / τ).im} :=
    analyticOn_laplace_one.mono fun τ h => mem_slitPlane_iff.mpr (.inr (him τ h).ne')
  fin_cases σ
  · refine ⟨⟨hV, π / 2, by positivity, fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩,
      ⟨hV, π / 2, by positivity, fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩⟩
    · have hsin : 0 < Real.sin α :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
      refine hasBorelSumAlong_same_side (d := -I) (fun z => mem_slitPlane_of_re_mul_neg_I_pos)
        (by simpa using him τ hτ) (cos_pos_of_le (hne τ hτ) hη h) ?_
      rw [mul_neg, neg_re, mul_I_re, neg_neg, im_dir]
      exact mul_pos (norm_pos_iff.mpr (hne τ hτ)) hsin
    · have hα1 : -(π / 2) < α := by linarith [hα.1]
      have hcos : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨hα1, by linarith [hα.2, Real.pi_pos]⟩
      have hsin : Real.sin α < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hα.2 (by linarith [Real.pi_pos])
      have hre : 0 < τ.re := by
        have h0 := lt_of_lt_of_le (mul_pos hη (norm_pos_iff.mpr (hne τ hτ))) h
        rw [re_mul_circle_neg'] at h0
        nlinarith [him τ hτ]
      refine hasBorelSumAlong_same_side (d := 1) (fun z => mem_slitPlane_of_re_pos)
        (by simpa using hre) (cos_pos_of_le (hne τ hτ) hη h) ?_
      rw [mul_one, re_dir]
      exact mul_pos (norm_pos_iff.mpr (hne τ hτ)) hcos
  · exact ⟨continuesSumsBelow_one _ fun h => hne 0 h rfl,
      continuesSumsBelow_one _ fun h => hne 0 h rfl⟩

/-- The lower matrix of the example connects its sums across the lower half-plane. -/
theorem hasLowerHalfPlaneJump_branchFamily :
    branchFamily.HasLowerHalfPlaneJump (branchFamily.lowerStokesMatrix branchConstants) := by
  refine ⟨1, one_pos, ![fun τ => laplace 1 τ, fun _ => 1],
    ![fun τ => laplace 1 τ + 2 * π * I * cexp (1 / τ), fun _ => 1], fun σ => ?_,
    fun τ hτ σ => ?_⟩
  swap
  · fin_cases σ
    · have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
        (f := fun p : Fin 2 × ℤ => branchFamily.lowerStokesMatrix branchConstants 0 p.1 p.2 *
          cexp (-branchFamily.singularPoint 0 p.1 p.2 / τ) *
          ![fun τ => laplace 1 τ + 2 * π * I * cexp (1 / τ), fun _ => 1] p.1 τ)
        (s := {((0 : Fin 2), (0 : ℤ)), (1, 0)}) fun p hp => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          have h1 : ¬ ((0 : Fin 2) = p.1 ∧ p.2 = 0) := fun h => hp.1 (Prod.ext h.1.symm h.2)
          have h2 : ¬ (p.1 = 1 ∧ p.2 = 0) := fun h => hp.2 (Prod.ext h.1 h.2)
          simp [stokesMatrices_branchFamily.2, h1, h2]
      rw [Finset.sum_pair (by simp)] at h
      simpa [stokesMatrices_branchFamily.2, singularPoint_branch_self, singularPoint_zero_one,
        add_sub_cancel_right] using h
    · exact hasSum_branch_identity 1 (fun b n => by simp [stokesMatrices_branchFamily.2]) τ _
  have him : ∀ τ ∈ {τ : ℂ | (-1 / τ).im < -1}, τ.im < 0 := fun τ h => im_neg_of_lower one_pos h
  have hne : ∀ τ ∈ {τ : ℂ | (-1 / τ).im < -1}, τ ≠ 0 := fun τ h h0 => by
    simpa [h0] using him τ h
  have hV : AnalyticOn ℂ (fun τ => laplace 1 τ) {τ : ℂ | (-1 / τ).im < -1} :=
    analyticOn_laplace_one.mono fun τ h => mem_slitPlane_iff.mpr (.inr (him τ h).ne)
  fin_cases σ
  · refine ⟨⟨hV, π / 2, by positivity, fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩,
      ⟨hV.add (AnalyticOnNhd.analyticOn fun τ hτ => ?_), π / 2, by positivity,
        fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩⟩
    · have hsin : Real.sin α < 0 := by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2])
          (by linarith [hα.1, Real.pi_pos])
      refine hasBorelSumAlong_same_side (d := I) (fun z => mem_slitPlane_of_re_mul_I_pos)
        (by simpa using him τ hτ) (cos_pos_of_le (hne τ hτ) hη h) ?_
      rw [mul_I_re, im_dir, neg_pos]
      exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (hne τ hτ)) hsin
    · exact analyticAt_const.mul ((analyticAt_const.div analyticAt_id (hne τ hτ)).cexp)
    · have hsin : 0 < Real.sin α :=
        Real.sin_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
      have hcos : Real.cos α < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
      have hre : τ.re < 0 := by
        have h0 := lt_of_lt_of_le (mul_pos hη (norm_pos_iff.mpr (hne τ hτ))) h
        rw [re_mul_circle_neg'] at h0
        nlinarith [him τ hτ]
      refine hasBorelSumAlong_crossed hre (him τ hτ) (cos_pos_of_le (hne τ hτ) hη h) ?_
      rw [im_dir]
      exact mul_pos (norm_pos_iff.mpr (hne τ hτ)) hsin
  · exact ⟨continuesSumsBelow_one _ fun h => hne 0 h rfl,
      continuesSumsBelow_one _ fun h => hne 0 h rfl⟩

/-- The identity does not connect the sums of the example across the lower half-plane. -/
theorem not_hasLowerHalfPlaneJump_identity :
    ¬ branchFamily.HasLowerHalfPlaneJump fun i j n => if i = j ∧ n = 0 then 1 else 0 := by
  rintro ⟨R, hR, after, before, hG, hsum⟩
  obtain ⟨-, δ₁, hδ₁, h₁⟩ := (hG 0).1
  obtain ⟨-, δ₂, hδ₂, h₂⟩ := (hG 0).2
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 4 ∧ 2 * a < δ₁ ∧ a < δ₂ := by
    obtain ⟨a, h1, h2⟩ :=
      exists_between (lt_min (lt_min (half_pos hδ₁) hδ₂) (by norm_num : (0 : ℝ) < 1 / 4))
    exact ⟨a, h1, h2.le.trans (min_le_right _ _),
      by linarith [h2.trans_le ((min_le_left _ _).trans (min_le_left _ _))],
      h2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hπ := Real.pi_gt_three
  have hη : 0 < Real.sin (a / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨r₁, hr₁, hs₁⟩ := h₁ (π + π - 2 * a) ⟨by linarith, by linarith⟩ _ hη
  obtain ⟨r₂, hr₂, hs₂⟩ := h₂ (π - a) ⟨by linarith [ha2.2], by linarith⟩ _ hη
  obtain ⟨τ, hτ, hre, him, hn₁, hn₂, hreA, hreB⟩ := exists_point ha0 ha1 hR hr₁ hr₂
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hre
  have hA := hasBorelSumAlong_unique (hs₁ τ hτ hn₁ hreA) (hasBorelSumAlong_same_side (d := I)
    (fun z => mem_slitPlane_of_re_mul_I_pos) (by simpa using him)
    (cos_pos_of_le hτ0 hη hreA) (by
      rw [mul_I_re, im_dir, show π + π - 2 * a = -(2 * a) + 2 * π by ring, Real.sin_add_two_pi,
        Real.sin_neg, mul_neg, neg_neg]
      exact mul_pos (norm_pos_iff.mpr hτ0)
        (Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)))
  have hB := hasBorelSumAlong_unique (hs₂ τ hτ hn₂ hreB) (hasBorelSumAlong_crossed hre him
    (cos_pos_of_le hτ0 hη hreB) (by
      rw [im_dir, Real.sin_pi_sub]
      exact mul_pos (norm_pos_iff.mpr hτ0) (Real.sin_pos_of_mem_Ioo ⟨ha0, by linarith⟩)))
  have hid := hasSum_branch_identity (M := fun i j n => if i = j ∧ n = 0 then 1 else 0) 0
    (fun b n => rfl) τ before
  have := HasSum.unique (hsum τ hτ 0) hid
  rw [hA, hB] at this
  simp [Real.pi_ne_zero, exp_ne_zero] at this

/-- In particular the sums of the example are equal across the upper half-plane. -/
theorem hasUpperHalfPlaneJump_identity :
    branchFamily.HasUpperHalfPlaneJump fun i j n => if i = j ∧ n = 0 then 1 else 0 := by
  have h : branchFamily.upperStokesMatrix branchConstants =
      fun i j n => if i = j ∧ n = 0 then 1 else 0 :=
    funext fun i => funext fun j => funext fun n => stokesMatrices_branchFamily.1 i j n
  exact h ▸ hasUpperHalfPlaneJump_branchFamily

/-- Across the lower half-plane the sums below `2π` are those below `π` less
`2πi exp (1/τ)`. -/
theorem hasLowerHalfPlaneJump_entry :
    branchFamily.HasLowerHalfPlaneJump fun i j n => (if i = j ∧ n = 0 then 1 else 0) +
      if i = 0 ∧ j = 1 ∧ n = 0 then -(2 * π * I) else 0 := by
  have h : branchFamily.lowerStokesMatrix branchConstants =
      fun i j n => (if i = j ∧ n = 0 then 1 else 0) +
        if i = 0 ∧ j = 1 ∧ n = 0 then -(2 * π * I) else 0 :=
    funext fun i => funext fun j => funext fun n => stokesMatrices_branchFamily.2 i j n
  exact h ▸ hasLowerHalfPlaneJump_branchFamily

/-- A family seen in the variable `-τ`. -/
def reflect {J : Type*} (F : ExponentialFamily J) : ExponentialFamily J where
  action a := -F.action a
  series a := rescale (-1) (F.series a)

theorem reflect_reflect {J : Type*} (F : ExponentialFamily J) : reflect (reflect F) = F := by
  simp [reflect, rescale_rescale]

/-- Reflection negates the singular points and the powers of `q̃`. -/
theorem singularPoint_reflect {J : Type*} (F : ExponentialFamily J) (a b : J) (k : ℤ) :
    (reflect F).singularPoint a b k = -F.singularPoint a b (-k) := by
  simp [reflect, singularPoint]
  ring

theorem continuesSumsBelow_reflect {f : PowerSeries ℂ} {θ s : ℝ} {U : Set ℂ} {G : ℂ → ℂ}
    (hs : (Circle.exp s : ℂ) = -1) (h0 : (0 : ℂ) ∉ U) (h : f.ContinuesSumsBelow (θ + s) U G) :
    (rescale (-1) f).ContinuesSumsBelow θ {τ | -τ ∈ U} fun τ => G (-τ) := by
  obtain ⟨hG, δ, hδ, h⟩ := h
  refine ⟨hG.comp analyticOn_id.neg fun τ hτ => hτ, δ, hδ, fun α hα η hη => ?_⟩
  obtain ⟨r, hr, hr'⟩ := h (α + s) ⟨by linarith [hα.1], by linarith [hα.2]⟩ η hη
  refine ⟨r, hr, fun τ hτ hn hre => sum_rescale_neg
    (circle_half_turn (fun h => h0 (by simpa [h] using hτ)) hs α)
    (hr' (-τ) hτ (by rwa [norm_neg]) ?_)⟩
  rwa [norm_neg, re_half_turn τ hs]

theorem hasHalfPlaneJump_reflect {J : Type*} (F : ExponentialFamily J) (M : J → J → ℤ → ℂ)
    {θ s : ℝ} {U : Set ℂ} (hs : (Circle.exp s : ℂ) = -1) (h0 : (0 : ℂ) ∉ U)
    (h : F.HasHalfPlaneJump M (θ + s) U) :
    (reflect F).HasHalfPlaneJump (fun a b n => M a b (-n)) θ {τ | -τ ∈ U} := by
  obtain ⟨after, before, hG, hsum⟩ := h
  refine ⟨fun a τ => after a (-τ), fun a τ => before a (-τ), fun σ => ⟨?_, ?_⟩, fun τ hτ σ => ?_⟩
  · refine continuesSumsBelow_reflect hs h0 ?_
    rw [add_right_comm]
    exact (hG σ).1
  · exact continuesSumsBelow_reflect hs h0 (hG σ).2
  · refine (((Equiv.refl J).prodCongr (Equiv.neg ℤ)).hasSum_iff.mpr (hsum (-τ) hτ σ)).congr_fun
      fun p => ?_
    simp [singularPoint_reflect, div_neg, neg_div]

/-- Reflection exchanges the two half-plane connection formulas. -/
theorem halfPlaneJump_reflect {J : Type*} (F : ExponentialFamily J) (M : J → J → ℤ → ℂ) :
    (F.HasLowerHalfPlaneJump M → (reflect F).HasUpperHalfPlaneJump fun a b n => M a b (-n)) ∧
      (F.HasUpperHalfPlaneJump M → (reflect F).HasLowerHalfPlaneJump fun a b n => M a b (-n)) := by
  refine ⟨fun ⟨R, hR, h⟩ => ⟨R, hR, ?_⟩, fun ⟨R, hR, h⟩ => ⟨R, hR, ?_⟩⟩
  · have := hasHalfPlaneJump_reflect F M (θ := 0) (s := π) (U := {σ : ℂ | (-1 / σ).im < -R})
      (by simp [Circle.coe_exp]) (by simp; linarith) (by simpa using h)
    have e : {τ : ℂ | -τ ∈ {σ : ℂ | (-1 / σ).im < -R}} = {τ : ℂ | R < (-1 / τ).im} :=
      Set.ext fun τ => by simp [neg_div]
    rwa [e] at this
  · have := hasHalfPlaneJump_reflect F M (θ := π) (s := -π) (U := {σ : ℂ | R < (-1 / σ).im})
      (by simp [Circle.coe_exp]) (by simp; linarith) (by simpa using h)
    have e : {τ : ℂ | -τ ∈ {σ : ℂ | R < (-1 / σ).im}} = {τ : ℂ | (-1 / τ).im < -R} :=
      Set.ext fun τ => by simp [neg_div, lt_neg]
    rwa [e] at this

/-- The example seen in `-τ`: its branch point is `+1`. -/
def mirror : ExponentialFamily (Fin 2) := reflect branchFamily

/-- A branch point on the positive axis: across the upper half-plane the sums below `π` are those
below `0` less `2πi exp (-1/τ)`. -/
theorem hasUpperHalfPlaneJump_mirror :
    mirror.HasUpperHalfPlaneJump fun i j n => (if i = j ∧ n = 0 then 1 else 0) +
      if i = 0 ∧ j = 1 ∧ n = 0 then -(2 * π * I) else 0 := by
  have h := (halfPlaneJump_reflect branchFamily _).1 hasLowerHalfPlaneJump_entry
  simpa [mirror] using h

/-- These coefficients are the matrix `S⁺` of the mirrored example. -/
theorem upperStokesMatrix_mirror (i j : Fin 2) (n : ℤ) :
    mirror.upperStokesMatrix branchConstants i j n = (if i = j ∧ n = 0 then 1 else 0) +
      if i = 0 ∧ j = 1 ∧ n = 0 then -(2 * π * I) else 0 := by
  simp [upperStokesMatrix, branchConstants, stokesMatrix_single, mirror, singularPoint_reflect,
    singularPoint_zero_one, upperHalf]

/-- The identity does not connect the sums of the mirrored example across the upper half-plane. -/
theorem not_hasUpperHalfPlaneJump_mirror_identity :
    ¬ mirror.HasUpperHalfPlaneJump fun i j n => if i = j ∧ n = 0 then 1 else 0 := fun h => by
  have h' := (halfPlaneJump_reflect mirror _).2 h
  rw [mirror, reflect_reflect] at h'
  exact not_hasLowerHalfPlaneJump_identity (by simpa using h')

/-- The Stokes constant `2πi` at the point `1` of the series with transform `(1 - ζ) log (1 - ζ)`
is the entry of its matrix `S⁺`, and `S⁻` is the identity. -/
theorem stokesMatrices_logPair :
    logPair.IsStokesData logConstants ∧ ∀ i j n,
      logPair.upperStokesMatrix logConstants i j n = (if i = j ∧ n = 0 then 1 else 0) +
        (if i = 1 ∧ j = 0 ∧ n = 0 then 2 * π * I else 0) ∧
      logPair.lowerStokesMatrix logConstants i j n = if i = j ∧ n = 0 then 1 else 0 := by
  refine ⟨isStokesData_logPair, fun i j n => ?_⟩
  have hS : logConstants = single 1 0 0 (2 * π * I) := by
    funext a b k
    simp [logConstants, single]
  have h1 : logPair.singularPoint 1 0 0 = 1 := by
    show pair.singularPoint 1 0 0 = 1
    simpa using (singularPoint_pair 0).2.1
  simp [hS, upperStokesMatrix, lowerStokesMatrix, stokesMatrix_single, h1, upperHalf, lowerHalf]

/-- The series `1`, `φ` and `φ²`, where `φ` has the Borel transform `log (1 + ζ)`, with prefactors
`1`, `exp (-1/τ)` and `exp (-2/τ)`. -/
def powerFamily : ExponentialFamily (Fin 3) where
  action := ![0, -(2 * π * I), -(4 * π * I)]
  series := ![1, logSeries, logSeries ^ 2]

/-- The constants of the powers: with `c = -2πi` on the negative axis `φ` jumps by `c exp (1/τ)`,
so `φ²` jumps by `2 c exp (1/τ) φ + c² exp (2/τ)`. -/
def powerConstants (a b : Fin 3) (k : ℤ) : ℂ :=
  if k = 0 then
    !![0, 0, 0; -(2 * π * I), 0, 0; (-(2 * π * I)) ^ 2, 2 * -(2 * π * I), 0] a b
  else 0

theorem singularPoint_powerFamily (a b : Fin 3) :
    powerFamily.singularPoint a b 0 = (b : ℕ) - (a : ℕ) := by
  have h : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  fin_cases a <;> fin_cases b <;> simp [powerFamily, singularPoint] <;> field_simp <;> norm_num

theorem powerConstants_ne {a b : Fin 3} {k : ℤ} (h : powerConstants a b k ≠ 0) :
    k = 0 ∧ b < a := by
  rw [powerConstants] at h
  split_ifs at h with hk
  · refine ⟨hk, ?_⟩
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  · exact absurd rfl h

theorem chain_powerFamily {c : List (Fin 3 × ℤ)} (h : chainProduct powerConstants 2 c ≠ 0) :
    c = [] ∨ c = [(1, 0)] ∨ c = [(0, 0)] ∨ c = [(1, 0), (0, 0)] := by
  have hzero : ∀ c, chainProduct powerConstants 0 c ≠ 0 → c = [] := by
    rintro (- | ⟨p, c⟩) h
    · rfl
    · exact absurd (powerConstants_ne (left_ne_zero_of_mul h)).2 (Fin.not_lt_zero _)
  rcases c with - | ⟨⟨a, k⟩, c⟩
  · exact .inl rfl
  obtain ⟨rfl, ha⟩ := powerConstants_ne (left_ne_zero_of_mul h)
  have hc := right_ne_zero_of_mul h
  fin_cases a
  · simp [hzero c hc]
  · rcases c with - | ⟨⟨b, k⟩, c⟩
    · simp
    obtain ⟨rfl, hb⟩ := powerConstants_ne (left_ne_zero_of_mul hc)
    obtain rfl : b = 0 := by simpa using hb
    simp [hzero c (right_ne_zero_of_mul hc)]
  · simp at ha

/-- Two points on the same ray form no chain: the entry of `S⁻` from `φ²` to `1` is the constant
`c²` alone, without the product of the constants from `φ²` to `φ` and from `φ` to `1`. -/
theorem lowerStokesMatrix_powerFamily :
    powerFamily.lowerStokesMatrix powerConstants 2 0 0 = (-(2 * π * I)) ^ 2 := by
  have h0 : powerFamily.IsChain lowerHalf 2 0 0 [(0, 0)] := by
    simp [chain_singleton, singularPoint_powerFamily, lowerHalf]
  rw [lowerStokesMatrix, stokesMatrix, finsum_mem_eq_sum_of_inter_support_eq (t := {[(0, 0)]}) _ ?_]
  · simp [chainProduct, powerConstants]
  ext c
  simp only [Finset.coe_singleton, Set.mem_inter_iff, Set.mem_singleton_iff,
    Function.mem_support, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hc, hp⟩ => ⟨?_, hp⟩, fun ⟨hc, hp⟩ => ⟨hc ▸ h0, hp⟩⟩
  rcases chain_powerFamily hp with rfl | rfl | rfl | rfl
  · simp [ExponentialFamily.IsChain] at hc
  · simp [ExponentialFamily.IsChain] at hc
  · rfl
  · simp [ExponentialFamily.IsChain, singularPoint_powerFamily] at hc

theorem continuesOutside_powerFamily (σ : Fin 3) : (powerFamily.series σ).ContinuesOutside
    {ι | ∃ σ' k, powerFamily.singularPoint σ σ' k = ι} := by
  have hne : ∀ {γ : C(unitInterval, ℂ)} (n : ℂ), n ≠ 0 → γ 0 = 0 →
      (∀ t, t ≠ 0 → γ t ∉ {ι | ∃ σ' k, powerFamily.singularPoint σ σ' k = ι}) →
      (∃ σ', powerFamily.singularPoint σ σ' 0 = -n) → ∀ t, n + γ t ≠ 0 := by
    rintro γ n hn h0 hγ ⟨σ', hσ⟩ t hc
    rcases eq_or_ne t 0 with rfl | ht
    · exact hn (by simpa [h0] using hc)
    · exact hγ t ht ⟨σ', 0, by rw [hσ]; linear_combination -hc⟩
  fin_cases σ
  · show (1 : PowerSeries ℂ).ContinuesOutside _
    simpa using continuesOutside_linear 1 0 _
  · refine ⟨(isResurgent_eulerLog.1 : 0 < (borelSeries logSeries).radius), fun γ h0 hγ =>
      continuesAlong_logSeries h0 (hne 1 one_ne_zero h0 hγ ⟨0, ?_⟩)⟩
    simp [singularPoint_powerFamily]
  · obtain ⟨g, -, ⟨ρ, hρ⟩, -⟩ := exists_transform_sq one_mem_slitPlane
    refine ⟨hρ.r_pos.trans_le hρ.r_le, fun γ h0 hγ => continuesAlong_sq_logSeries h0
      (hne 1 one_ne_zero h0 hγ ⟨1, ?_⟩) (hne 2 two_ne_zero h0 hγ ⟨0, ?_⟩)⟩ <;>
    norm_num [singularPoint_powerFamily]

/-- Where `φ` has a sum on one side, `φ²` has its square. -/
theorem hasLateralLimit_sq {τ s : ℂ} (hτ : τ ≠ 0) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] 0)
    (h : ∀ᶠ α in l, HasBorelSumAlong logSeries τ α s) :
    HasLateralLimit (logSeries ^ 2) τ l (s ^ 2) := by
  have hc : ∀ᶠ α in 𝓝[≠] (0 : ℝ), 0 < Real.cos α :=
    (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp))).filter_mono
      nhdsWithin_le_nhds
  refine hasLateralLimit_of_eventually ?_
  filter_upwards [h, hc.filter_mono hl, (eventually_im_ne_zero hτ).filter_mono hl] with α h1 h2 h3
  exact hasBorelSumAlong_sq h2 (mem_slitPlane_iff.mpr (.inr h3)) h1

/-- On the negative axis the sum over the ray is a sum over the members. -/
theorem hasSum_powerFamily {θ : ℝ} (hexp : (Circle.exp θ : ℂ) = -1) (σ : Fin 3) (τ : ℂ)
    (lower : Fin 3 → ℂ) :
    HasSum (fun p : powerFamily.onRay σ θ => powerConstants σ p.1.1 p.1.2 *
      cexp (-powerFamily.singularPoint σ p.1.1 p.1.2 / τ) * lower p.1.1)
      (∑ j, powerConstants σ j 0 * cexp (-powerFamily.singularPoint σ j 0 / τ) * lower j) := by
  let f : Fin 3 × ℤ → ℂ := fun p => powerConstants σ p.1 p.2 *
    cexp (-powerFamily.singularPoint σ p.1 p.2 / τ) * lower p.1
  have hS : ∀ p ∈ Function.support f, p.2 = 0 ∧ p.1 < σ := fun p hp =>
    powerConstants_ne (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
  have hray : Function.support f ⊆ powerFamily.onRay σ θ := by
    rintro ⟨j, k⟩ hp
    obtain ⟨hk, hj⟩ := hS _ hp
    obtain rfl : k = 0 := hk
    refine ⟨(σ : ℕ) - (j : ℕ), sub_pos.mpr (by exact_mod_cast hj), ?_⟩
    rw [singularPoint_powerFamily, hexp]
    push_cast
    ring
  refine (hasSum_subtype_iff_of_support_subset hray).mpr ?_
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _) (f := f)
    (s := Finset.univ.map ⟨fun j : Fin 3 => (j, (0 : ℤ)), fun _ _ h => congrArg Prod.fst h⟩)
    fun p hp => by
      by_contra hne
      exact hp (Finset.mem_map.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl (hS p hne).1.symm⟩)
  rw [Finset.sum_map] at h
  exact h

/-- **Stokes constants of the powers of a series.**  The sums of `φ²` are the squares of those of
`φ`, so its jump is `2 c exp (1/τ)` times the lower sum of `φ`, plus `c² exp (2/τ)`. -/
theorem isStokesData_powerFamily : powerFamily.IsStokesData powerConstants := by
  refine ⟨continuesOutside_powerFamily, fun a b k h => ?_, fun θ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · by_contra hne
    obtain ⟨rfl, hlt⟩ := powerConstants_ne hne
    rw [singularPoint_powerFamily, sub_eq_zero] at h
    exact hlt.ne (Fin.ext (by exact_mod_cast h))
  set τ : ℂ := (t : ℂ) * Circle.exp θ with hτ
  have hτ0 : τ ≠ 0 := mul_ne_zero (by exact_mod_cast ht.1.ne') (Circle.coe_ne_zero _)
  have hright : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ h => ne_of_gt h
  have hleft : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ h => ne_of_lt h
  have hlim : ∀ a b : ℂ, (∀ᶠ α in 𝓝[>] (0 : ℝ), HasBorelSumAlong logSeries τ α a) →
      (∀ᶠ α in 𝓝[<] (0 : ℝ), HasBorelSumAlong logSeries τ α b) → ∀ σ,
      (powerFamily.series σ).HasLateralLimit τ (𝓝[>] 0) (![1, a, a ^ 2] σ) ∧
        (powerFamily.series σ).HasLateralLimit τ (𝓝[<] 0) (![1, b, b ^ 2] σ) := by
    intro a b ha hb σ
    fin_cases σ
    · exact lateralLimits_one τ
    · exact ⟨hasLateralLimit_of_eventually ha, hasLateralLimit_of_eventually hb⟩
    · exact ⟨hasLateralLimit_sq hτ0 hright ha, hasLateralLimit_sq hτ0 hleft hb⟩
  by_cases hπ : (Circle.exp θ : ℂ) = -1
  · obtain ⟨a, b, ha, hb, hab⟩ := LogLaplace.exists_lateralBorelSums ht.1
    have hτt : (-t : ℂ) = τ := by rw [hτ, hπ]; ring
    rw [hτt] at ha hb hab
    refine ⟨![1, a, a ^ 2], ![1, b, b ^ 2], hlim a b ha hb, fun σ => ?_⟩
    have h2 : cexp (2 / τ) = cexp (1 / τ) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have ha' : a = b - 2 * π * I * cexp (1 / τ) := by linear_combination hab
    convert hasSum_powerFamily hπ σ τ ![1, b, b ^ 2] using 1
    fin_cases σ <;>
      simp [Fin.sum_univ_three, powerConstants, singularPoint_powerFamily, h2, ha']
    ring_nf
  · have h := eventually_hasBorelSumAlong (mem_slitPlane_ray ht.1 hπ)
    refine ⟨_, _, hlim _ _ (h.filter_mono nhdsWithin_le_nhds) (h.filter_mono nhdsWithin_le_nhds),
      fun σ => ?_⟩
    rw [sub_self]
    refine hasSum_zero.congr_fun fun p => ?_
    rw [mul_assoc, mul_eq_zero]
    refine .inl ?_
    by_contra hne
    obtain ⟨hk, hlt⟩ := powerConstants_ne hne
    obtain ⟨s, hs, hp⟩ := p.2
    rw [hk, singularPoint_powerFamily] at hp
    have hpos : (0 : ℝ) < (σ : ℕ) - (p.1.1 : ℕ) := sub_pos.mpr (by exact_mod_cast hlt)
    have hn : s = (σ : ℕ) - (p.1.1 : ℕ) := by
      have := congrArg norm hp
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_sub, norm_real, norm_mul, norm_real,
        norm_circle, Real.norm_of_nonneg hs.le, norm_sub_rev, Real.norm_of_nonneg hpos.le] at this
      linarith
    refine hπ (mul_left_cancel₀ (ofReal_ne_zero.mpr hs.ne') ?_)
    rw [← hp, hn]
    push_cast
    ring

/-! ### Multiplication by powers of `q̃` -/

/-- The family in which each member `Φ_σ` is multiplied by `q̃ ^ m_σ`. -/
def twist {J : Type*} (F : ExponentialFamily J) (m : J → ℤ) : ExponentialFamily J where
  action a := F.action a + 4 * π ^ 2 * m a
  series := F.series

theorem singularPoint_twist {J : Type*} (F : ExponentialFamily J) (m : J → ℤ) (a b : J) (k : ℤ) :
    (twist F m).singularPoint a b k = F.singularPoint a b (k - m a + m b) :=
  Supplements.TwistedExponents.point_eq _ _ _ _ _

/-- **Powers of `q̃` shift the Stokes constants.**  The jump `∑ S^(k) q̃^k s₋(Φ_σ')` of `Φ_σ` becomes
the jump of `q̃ ^ m_σ Φ_σ`, in which `q̃ ^ m_σ' Φ_σ'` has the constant of `k - m_σ + m_σ'`. -/
theorem isStokesData_twist {J : Type*} {F : ExponentialFamily J} {S : J → J → ℤ → ℂ} (m : J → ℤ)
    (h : F.IsStokesData S) :
    (twist F m).IsStokesData fun a b k => S a b (k - m a + m b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun σ => ?_, fun a b k hk => h2 a b _ (singularPoint_twist F m a b k ▸ hk), fun θ => ?_⟩
  · have he : {ι | ∃ σ' k, (twist F m).singularPoint σ σ' k = ι} =
        {ι | ∃ σ' k, F.singularPoint σ σ' k = ι} := Set.ext fun ι =>
      exists_congr fun σ' => ⟨fun ⟨k, hk⟩ => ⟨_, (singularPoint_twist F m σ σ' k).symm.trans hk⟩,
        fun ⟨k, hk⟩ => ⟨k + m σ - m σ', by rw [singularPoint_twist, ← hk]; congr 1; ring⟩⟩
    exact he ▸ h1 σ
  · obtain ⟨r, hr, h3⟩ := h3 θ
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨u, l, hul, hs⟩ := h3 t ht
    refine ⟨u, l, hul, fun σ => ?_⟩
    have := (Supplements.TwistedExponents.hasSum_iff m (m σ) (A := (twist F m).onRay σ θ)
      (B := F.onRay σ θ) (fun p => by simp only [onRay, singularPoint_twist]; rfl)
      (fun p => S σ p.1 p.2 * cexp (-F.singularPoint σ p.1 p.2 / ((t : ℂ) * Circle.exp θ)) *
        l p.1) _).2 (hs σ)
    simpa only [singularPoint_twist] using this

/-- The example with its first member multiplied by `q̃` has the constant `-2πi` at `k = 1`. -/
theorem isStokesData_twist_branchFamily :
    (twist branchFamily ![1, 0]).IsStokesData (single 0 1 1 (-(2 * π * I))) := by
  have h := isStokesData_twist ![1, 0] isStokesData_branchFamily
  convert h using 1
  funext a b k
  fin_cases a <;> fin_cases b <;> simp [branchConstants, single, sub_eq_zero]

/-! ### Infinitely many singular points on a ray -/

/-- Stirling's series `∑ B_(n+1) / (n (n+1)) τⁿ` and the series `1`, both with the exponent `0`. -/
def stirlingFamily : ExponentialFamily (Fin 2) where
  action _ := 0
  series := ![PowerSeries.mk fun n => (bernoulli (n + 1) : ℂ) / (n * (n + 1)), 1]

/-- The constants `-1/k` from the first series to the second. -/
def stirlingConstants (i j : Fin 2) (k : ℤ) : ℂ := if i = 0 ∧ j = 1 then -(1 / k) else 0

/-- **The Stokes constants of Stirling's series** are `-1/k` at the points `2πik`, for all `k ≠ 0`:
two rays have infinitely many singular points. -/
theorem isStokesData_stirlingFamily : stirlingFamily.IsStokesData stirlingConstants :=
  ComplementaryLemmas.StirlingStokes.isStokesData_constants

/-- Their Stokes matrices have the entries `log (1 - q̃)` and `-log (1 - q̃⁻¹)`. -/
theorem stokesMatrices_stirlingFamily (n : ℤ) :
    stirlingFamily.upperStokesMatrix stirlingConstants 0 1 n =
        (if 0 < n then -(1 / n : ℂ) else 0) ∧
      stirlingFamily.lowerStokesMatrix stirlingConstants 0 1 n =
        if n < 0 then -(1 / n : ℂ) else 0 :=
  ⟨(ComplementaryLemmas.StirlingStokes.upperStokesMatrix_constants 0 1 n).trans
      (by simp [ComplementaryLemmas.StirlingStokes.constants]),
    (ComplementaryLemmas.StirlingStokes.lowerStokesMatrix_constants 0 1 n).trans
      (by simp [ComplementaryLemmas.StirlingStokes.constants])⟩

/-- These matrices connect the Borel sums across the half-planes. -/
theorem halfPlaneJumps_stirlingFamily :
    stirlingFamily.HasUpperHalfPlaneJump (stirlingFamily.upperStokesMatrix stirlingConstants) ∧
      stirlingFamily.HasLowerHalfPlaneJump (stirlingFamily.lowerStokesMatrix stirlingConstants) :=
  ⟨ComplementaryLemmas.StirlingStokes.hasUpperHalfPlaneJump_stokesMatrix,
    ComplementaryLemmas.StirlingStokes.hasLowerHalfPlaneJump_stokesMatrix⟩

end Resurgence.StokesSanity.Branch

end
