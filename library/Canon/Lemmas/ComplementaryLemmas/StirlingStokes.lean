import Canon.KnotResurgence.Stokes
import Canon.Lemmas.ComplementaryLemmas.StirlingSeries

/-!
# The Stokes constants of Stirling's series

Stirling's series and the series `1`, both with the exponent `0`.  The singular points are the
numbers `2πik`, and the Stokes constants `-1/k` from the first series to the second are not zero for
any `k ≠ 0`: on the rays through `i` and `-i` the lateral sums differ by a series in
`q̃ = exp (-2πi/τ)`, namely by `log (1 - q̃)` and `-log (1 - q̃⁻¹)`.

## Main results

* `ComplementaryLemmas.StirlingStokes.isStokesData_constants`: the Stokes constants.
* `ComplementaryLemmas.StirlingStokes.upperStokesMatrix_constants`, `lowerStokesMatrix_constants`: the
  Stokes matrices.
* `ComplementaryLemmas.StirlingStokes.hasUpperHalfPlaneJump_stokesMatrix`,
  `hasLowerHalfPlaneJump_stokesMatrix`: they connect the sums across the two half-planes.
-/

noncomputable section

open Complex Filter Set PowerSeries PowerSeries.LogLaplace Resurgence ExponentialFamily

open scoped Real Topology

namespace ComplementaryLemmas.StirlingStokes

/-- Stirling's series and the series `1`, both with the exponent `0`. -/
def family : ExponentialFamily (Fin 2) := ⟨0, ![StirlingSeries.series, 1]⟩

/-- The constants `-1/k` from the first series to the second, for all integers `k ≠ 0`. -/
def constants (a b : Fin 2) (k : ℤ) : ℂ := if a = 0 ∧ b = 1 then -(1 / k) else 0

theorem singularPoint_family (a b : Fin 2) (k : ℤ) :
    family.singularPoint a b k = 2 * π * I * k := by
  simp [family, singularPoint]

theorem hasLateralLimit_of_eventually {f : PowerSeries ℂ} {τ s : ℂ} {l : Filter ℝ} [l.NeBot]
    (h : ∀ᶠ θ in l, HasBorelSumAlong f τ θ s) : HasLateralLimit f τ l s :=
  ⟨(h.mono fun _ hθ => ⟨s, hθ⟩).frequently, fun ε hε => h.mono fun θ hθ s' hs' => by
    rwa [sum_unique hs' hθ, sub_self, norm_zero]⟩

theorem eventually_cos_pos {l : Filter ℝ} (hl : l ≤ 𝓝 0) : ∀ᶠ θ in l, 0 < Real.cos θ :=
  hl (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp)))

theorem hasLateralLimit_one (τ : ℂ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0) :
    HasLateralLimit (1 : PowerSeries ℂ) τ l 1 :=
  hasLateralLimit_of_eventually ((eventually_cos_pos hl).mono fun _ => sum_one τ)

theorem continuesOutside_one (Ω : Set ℂ) : (1 : PowerSeries ℂ).ContinuesOutside Ω := by
  have h : HasFPowerSeriesAt (fun _ => (1 : ℂ)) (borelSeries (1 : PowerSeries ℂ)) 0 :=
    hasFPowerSeriesAt_iff_hasSum.2 (Eventually.of_forall fun z => by
      simpa using hasSum_single
        (f := fun n => coeff n (1 : PowerSeries ℂ) / (n.factorial : ℂ) * z ^ n) 0
        fun n hn => by simp [coeff_one, hn])
  exact ⟨h.radius_pos, fun γ h0 _ => ⟨fun _ _ => 1, h0 ▸ h, fun _ => analyticAt_const,
    fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩

theorem continuesOutside_family (σ : Fin 2) :
    (family.series σ).ContinuesOutside {ι | ∃ σ' k, family.singularPoint σ σ' k = ι} := by
  fin_cases σ
  · refine ⟨StirlingSeries.hasFPowerSeriesAt_transform.radius_pos, fun γ h0 hγ =>
      StirlingSeries.continuesAlong_series h0 fun t k h => ?_⟩
    have hk : k ≠ 0 := fun hk => by simp [hk, StirlingSeries.slope] at h
    refine hγ t (fun ht => by simp [ht, h0] at h) ⟨0, k, ?_⟩
    rw [singularPoint_family]
    have h1 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    rw [StirlingSeries.slope] at h
    field_simp at h
    linear_combination I * h - γ t * I_sq
  · exact continuesOutside_one _

/-- The sum over a ray with constants that vanish there. -/
theorem hasSum_zero_ray {σ : Fin 2} {θ : ℝ} (h : σ = 1 ∨ Real.cos θ ≠ 0) (τ : ℂ)
    (lower : Fin 2 → ℂ) :
    HasSum (fun p : family.onRay σ θ => constants σ p.1.1 p.1.2 *
      cexp (-family.singularPoint σ p.1.1 p.1.2 / τ) * lower p.1.1) 0 := by
  refine hasSum_zero.congr_fun fun p => ?_
  rw [show constants σ p.1.1 p.1.2 = 0 from ?_, zero_mul, zero_mul]
  rcases h with rfl | h
  · simp [constants]
  · obtain ⟨s, hs, hp⟩ := p.2
    rw [singularPoint_family] at hp
    have h1 := congrArg re hp
    rw [re_ofReal_mul, re_circle] at h1
    exact absurd h1.symm (by simpa using ⟨hs.ne', h⟩)

/-- A sum over the members and the powers of `q̃` with the constants is a sum over the powers. -/
theorem hasSum_ray {θ : ℝ} (h : Real.cos θ = 0) {τ s : ℂ} {lower : Fin 2 → ℂ} (hl : lower 1 = 1)
    (hs : HasSum (fun k : ℤ => if 0 < Real.sin θ * k then
      -(1 / k : ℂ) * cexp (-(2 * π * I * k) / τ) else 0) s) :
    HasSum (fun p : family.onRay 0 θ => constants 0 p.1.1 p.1.2 *
      cexp (-family.singularPoint 0 p.1.1 p.1.2 / τ) * lower p.1.1) s := by
  have hsin : Real.sin θ * Real.sin θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hray (k : ℤ) : ((1 : Fin 2), k) ∈ family.onRay 0 θ ↔ 0 < Real.sin θ * k := by
    have he (t : ℝ) :
        family.singularPoint 0 1 k = t * Circle.exp θ ↔ 2 * π * k = t * Real.sin θ := by
      rw [singularPoint_family, Circle.coe_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin, h,
        ofReal_zero, zero_add, mul_right_comm, ← mul_assoc, mul_left_inj' I_ne_zero]
      exact_mod_cast Iff.rfl
    refine (exists_congr fun t => and_congr_right fun _ => he t).trans ⟨?_, fun hk =>
      ⟨2 * π * (Real.sin θ * k), by positivity, by linear_combination -(2 * π * k) * hsin⟩⟩
    rintro ⟨t, ht, h1⟩
    have h2 : 2 * π * (Real.sin θ * k) = t := by linear_combination Real.sin θ * h1 + t * hsin
    exact pos_of_mul_pos_right (h2 ▸ ht) (by positivity)
  refine hasSum_subtype_iff_indicator (f := fun p : Fin 2 × ℤ => constants 0 p.1 p.2 *
      cexp (-family.singularPoint 0 p.1 p.2 / τ) * lower p.1).2 ?_
  refine (Function.Injective.hasSum_iff (g := fun k : ℤ => ((1 : Fin 2), k))
    (fun k k' h => congrArg Prod.snd h) fun p hp => ?_).1 (hs.congr_fun fun k => ?_)
  · obtain ⟨j, k⟩ := p
    fin_cases j
    · simp [indicator, constants]
    · exact absurd ⟨k, rfl⟩ hp
  · rw [Function.comp_apply, indicator]
    simp only [hray, singularPoint_family, constants, hl]
    simp

/-- **The Stokes constants of Stirling's series**: `-1/k` at the point `2πik`, for all `k ≠ 0`. -/
theorem isStokesData_constants : family.IsStokesData constants := by
  refine ⟨continuesOutside_family, fun a b k h => ?_, fun θ => ⟨1, one_pos, fun t ht => ?_⟩⟩
  · rw [singularPoint_family] at h
    have : k = 0 := by simpa [Real.pi_ne_zero] using h
    simp [constants, this]
  have h1 := hasLateralLimit_one ((t : ℂ) * Circle.exp θ) (l := 𝓝[>] 0) nhdsWithin_le_nhds
  have h2 := hasLateralLimit_one ((t : ℂ) * Circle.exp θ) (l := 𝓝[<] 0) nhdsWithin_le_nhds
  by_cases hθ : Real.cos θ = 0
  · set τ : ℂ := (t : ℂ) * Circle.exp θ with hτ
    have hsin : Real.sin θ * Real.sin θ = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have him : Real.sin θ * τ.im = t := by
      rw [hτ, im_ofReal_mul, im_circle]
      linear_combination t * hsin
    have hre (α : ℝ) : Real.sin θ * ((Circle.exp α : ℂ) * τ).re = -(t * Real.sin α) := by
      rw [mul_re, im_circle, hτ, re_ofReal_mul, re_circle, re_circle, hθ, im_ofReal_mul, im_circle]
      linear_combination -(t * Real.sin α) * hsin
    have hpos {α : ℝ} (h : 0 < α) (h' : α < π / 2) : 0 < t * Real.sin α :=
      mul_pos ht.1 (Real.sin_pos_of_mem_Ioo ⟨h, by linarith [Real.pi_pos]⟩)
    have hcos {α : ℝ} (h : -(π / 2) < α) (h' : α < π / 2) : 0 < (Circle.exp α : ℂ).re := by
      rw [re_circle]
      exact Real.cos_pos_of_mem_Ioo ⟨h, h'⟩
    have hπ : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
    refine ⟨![StirlingSeries.borelSum (Circle.exp 1) τ, 1],
      ![StirlingSeries.borelSum (Circle.exp (-1)) τ, 1], fun σ => ?_, fun σ => ?_⟩
    · fin_cases σ
      · constructor
        · refine hasLateralLimit_of_eventually ?_
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one.trans hπ)] with α hα
          have h3 := hre α
          have h4 := hpos hα.1 hα.2
          have hα' := hcos (by linarith [hα.1]) hα.2
          rw [show StirlingSeries.borelSum (Circle.exp 1) τ =
            StirlingSeries.borelSum (Circle.exp α) τ from StirlingSeries.borelSum_congr
              (hcos (by linarith) hπ) hα' (ε := -Real.sin θ)
              (by rw [neg_mul, hre, neg_neg]; exact hpos one_pos hπ)
              (by rw [neg_mul, h3, neg_neg]; exact h4)]
          refine StirlingSeries.hasBorelSumAlong_series (re_circle α ▸ hα') fun h5 => ?_
          rw [h5, mul_zero] at h3
          linarith
        · refine hasLateralLimit_of_eventually ?_
          filter_upwards [Ioo_mem_nhdsLT (by linarith : -(π / 2) < (0 : ℝ))] with α hα
          have h3 := hre α
          have h4 := hpos (α := -α) (by linarith [hα.2]) (by linarith [hα.1])
          have hα' := hcos hα.1 (by linarith [hα.2])
          rw [Real.sin_neg, mul_neg] at h4
          rw [show StirlingSeries.borelSum (Circle.exp (-1)) τ =
            StirlingSeries.borelSum (Circle.exp α) τ from StirlingSeries.borelSum_congr
              (hcos (by linarith) (by linarith)) hα' (ε := Real.sin θ)
              (by rw [hre, Real.sin_neg, mul_neg, neg_neg]; exact hpos one_pos hπ) (by rwa [h3])]
          refine StirlingSeries.hasBorelSumAlong_series (re_circle α ▸ hα') fun h5 => ?_
          rw [h5, mul_zero] at h3
          linarith
      · exact ⟨h1, h2⟩
    · fin_cases σ
      · refine hasSum_ray hθ rfl (StirlingSeries.hasSum_jump (hcos (by linarith) hπ)
          (hcos (by linarith) (by linarith)) (him ▸ ht.1) ?_ ?_)
        · rw [hre, neg_lt_zero]
          exact hpos one_pos hπ
        · rw [hre, Real.sin_neg, mul_neg, neg_neg]
          exact hpos one_pos hπ
      · show HasSum _ ((1 : ℂ) - 1)
        rw [sub_self]
        exact hasSum_zero_ray (.inl rfl) _ _
  · have hre : ((t : ℂ) * Circle.exp θ).re ≠ 0 := by
      rw [re_ofReal_mul, re_circle]
      exact mul_ne_zero ht.1.ne' hθ
    have h3 : ∀ᶠ α in 𝓝 0, HasBorelSumAlong StirlingSeries.series ((t : ℂ) * Circle.exp θ) α
        (StirlingSeries.borelSum 1 (t * Circle.exp θ)) := by
      have hc : Continuous fun α : ℝ => ((t : ℂ) * Circle.exp θ).re *
        ((Circle.exp α : ℂ) * (t * Circle.exp θ)).re := by fun_prop
      filter_upwards [eventually_cos_pos le_rfl, hc.continuousAt.eventually (lt_mem_nhds
        (show (0 : ℝ) < _ by simpa using mul_self_pos.2 hre))] with α h4 h5
      rw [← StirlingSeries.borelSum_congr (u := Circle.exp α) (by rwa [re_circle]) (by simp) h5
        (by simpa using mul_self_pos.2 hre)]
      exact StirlingSeries.hasBorelSumAlong_series h4 fun h6 => by
        rw [h6, mul_zero] at h5
        exact h5.false
    refine ⟨![StirlingSeries.borelSum 1 (t * Circle.exp θ), 1],
      ![StirlingSeries.borelSum 1 (t * Circle.exp θ), 1], fun σ => ?_, fun σ => ?_⟩
    · fin_cases σ
      · exact ⟨hasLateralLimit_of_eventually (h3.filter_mono nhdsWithin_le_nhds),
          hasLateralLimit_of_eventually (h3.filter_mono nhdsWithin_le_nhds)⟩
      · exact ⟨h1, h2⟩
    · rw [sub_self]
      exact hasSum_zero_ray (.inr hθ) _ _

/-! ### The Stokes matrices -/

theorem eq_of_chainProduct_ne_zero {a : Fin 2} {c : List (Fin 2 × ℤ)}
    (h : chainProduct constants a c ≠ 0) : c = [] ∨ a = 0 ∧ ∃ k, c = [(1, k)] := by
  rcases c with - | ⟨⟨b, k⟩, c⟩
  · exact .inl rfl
  · have h1 : a = 0 ∧ b = 1 := by
      by_contra h2
      simp [chainProduct, constants, h2] at h
    obtain ⟨rfl, rfl⟩ := h1
    rcases c with - | ⟨q, c⟩
    · exact .inr ⟨rfl, k, rfl⟩
    · simp [chainProduct, constants] at h

open Classical in
/-- As the constants lead from the first series to the second alone, no chain has two steps. -/
theorem stokesMatrix_constants (H : Set ℂ) (a b : Fin 2) (n : ℤ) :
    family.stokesMatrix constants H a b n = if a = b ∧ n = 0 then 1 else
      if 2 * π * I * n ∈ H then constants a b n else 0 := by
  have h1 : family.IsChain H a b n [] ↔ a = b ∧ n = 0 := by
    simp [ExponentialFamily.IsChain, eq_comm]
  have h2 (k : ℤ) : family.IsChain H a b n [(1, k)] ↔ b = 1 ∧ k = n ∧ 2 * π * I * k ∈ H := by
    simp [ExponentialFamily.IsChain, singularPoint_family, eq_comm]
  rw [stokesMatrix, finsum_mem_def]
  by_cases h0 : a = b ∧ n = 0
  · rw [if_pos h0, finsum_eq_single _ [] fun c hc => ?_,
      indicator_of_mem (show [] ∈ {c | family.IsChain H a b n c} from h1.2 h0)]
    · rfl
    · by_contra h3
      obtain ⟨h4, h5⟩ := indicator_apply_ne_zero.1 h3
      obtain h6 | ⟨h6, k, rfl⟩ := eq_of_chainProduct_ne_zero h5
      · exact hc h6
      · have := ((h2 k).1 h4).1
        simp [h6, this] at h0
  · rw [if_neg h0, finsum_eq_single _ [(1, n)] fun c hc => ?_, indicator_apply]
    · simp only [mem_ofPred_eq, h2]
      by_cases hb : b = 1
      · simp [hb, chainProduct]
      · simp [hb, constants]
    · by_contra h3
      obtain ⟨h4, h5⟩ := indicator_apply_ne_zero.1 h3
      obtain rfl | ⟨h6, k, rfl⟩ := eq_of_chainProduct_ne_zero h5
      · exact h0 (h1.1 h4)
      · exact hc (by rw [((h2 k).1 h4).2.1])

/-- The upper Stokes matrix has the entry `-∑ q̃ⁿ / n = log (1 - q̃)`, over the integers `n > 0`. -/
theorem upperStokesMatrix_constants (a b : Fin 2) (n : ℤ) :
    family.upperStokesMatrix constants a b n =
      if a = b ∧ n = 0 then 1 else if 0 < n then constants a b n else 0 := by
  rw [upperStokesMatrix, stokesMatrix_constants]
  simp [upperHalf, Real.pi_pos]

/-- The lower Stokes matrix has the entry `-∑ q̃ⁿ / n = -log (1 - q̃⁻¹)`, over the integers `n < 0`.
-/
theorem lowerStokesMatrix_constants (a b : Fin 2) (n : ℤ) :
    family.lowerStokesMatrix constants a b n =
      if a = b ∧ n = 0 then 1 else if n < 0 then constants a b n else 0 := by
  have h : 2 * π * n < 0 ↔ n < 0 := by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left Real.two_pi_pos, neg_pos, Int.cast_lt_zero]
  rw [lowerStokesMatrix, stokesMatrix_constants]
  simp [lowerHalf, h]

/-! ### The connection formulas -/

/-- A ray on the side `s = 1` or `s = -1` of the imaginary axis, for `τ` in the upper half-plane
(`ε = 1`) or in the lower one (`ε = -1`). -/
def direction (ε s : ℝ) (τ : ℂ) : ℂ := ⟨ε * τ.im, ε * τ.re - s⟩

theorem re_direction_mul (ε s : ℝ) (τ : ℂ) : (direction ε s τ * τ).re = s * τ.im := by
  simp only [direction, mul_re]
  ring

/-- The Borel sums of Stirling's series in the directions just below `θ` continue to every region
on one side of the real axis, if no singular direction is near. -/
theorem continuesSumsBelow_series {U : Set ℂ} {ε s θ : ℝ} (hU : ∀ τ ∈ U, 0 < ε * τ.im)
    (hs : ∀ α ∈ Ioo (θ - π / 2) θ, 0 < s * (ε * Real.cos α)) :
    StirlingSeries.series.ContinuesSumsBelow θ U
      fun τ => StirlingSeries.borelSum (direction ε s τ) τ := by
  have hs0 : s ≠ 0 := fun h => by
    have := hs (θ - π / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simp [h] at this
  have him {τ : ℂ} (hτ : τ ∈ U) : s * τ.im ≠ 0 :=
    mul_ne_zero hs0 fun h => by simpa [h] using hU τ hτ
  refine ⟨fun τ hτ => AnalyticAt.analyticWithinAt ?_, π / 2, by positivity, fun α hα η hη =>
    ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩
  · have hu : 0 < (direction ε s τ).re := hU τ hτ
    have hq := mul_self_pos.2 (him hτ)
    have c1 : Continuous fun z : ℂ => s * τ.im * (direction ε s τ * z).re := by fun_prop
    have c2 : Continuous fun z : ℂ => s * τ.im * (s * z.im) := by fun_prop
    have c3 : Continuous fun z : ℂ => ε * z.im := by fun_prop
    refine (StirlingSeries.analyticAt_borelSum (u := direction ε s τ) hu
      (by rw [re_direction_mul]; exact him hτ)).congr ?_
    have hq' : 0 < s * τ.im * (direction ε s τ * τ).re := by rwa [re_direction_mul]
    filter_upwards [c1.continuousAt.eventually (lt_mem_nhds hq'),
      c2.continuousAt.eventually (lt_mem_nhds hq), c3.continuousAt.eventually (lt_mem_nhds hu)]
      with z h1 h2 h3
    exact StirlingSeries.borelSum_congr hu h3 h1 (by rwa [re_direction_mul])
  · have hτ0 : τ ≠ 0 := fun h0 => by simpa [h0] using hU τ hτ
    have hcos := cos_pos_of_le hτ0 hη h
    have h1 : 0 < s * τ.im * ((Circle.exp (α - τ.arg) : ℂ) * τ).re := by
      have h2 : s * τ.im * (‖τ‖ * Real.cos α) * (ε * ε) =
          ‖τ‖ * (s * (ε * Real.cos α) * (ε * τ.im)) := by ring
      rw [re_dir]
      exact pos_of_mul_pos_left (h2 ▸ mul_pos (norm_pos_iff.2 hτ0) (mul_pos (hs α hα) (hU τ hτ)))
        (mul_self_nonneg ε)
    have h2 : StirlingSeries.borelSum (Circle.exp (α - τ.arg)) τ =
        StirlingSeries.borelSum (direction ε s τ) τ :=
      StirlingSeries.borelSum_congr (by rwa [re_circle]) (hU τ hτ) h1
        (by rw [re_direction_mul]; exact mul_self_pos.2 (him hτ))
    have h3 := StirlingSeries.hasBorelSumAlong_series hcos fun h4 => by
      rw [h4, mul_zero] at h1
      exact h1.false
    rw [h2] at h3
    exact h3

theorem continuesSumsBelow_one (θ : ℝ) {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) :
    (1 : PowerSeries ℂ).ContinuesSumsBelow θ U fun _ => 1 :=
  ⟨analyticOn_const, 1, one_pos, fun _ _ _ hη => ⟨1, one_pos, fun _ hU _ h =>
    sum_one _ (cos_pos_of_le (ne_of_mem_of_not_mem hU h0) hη h)⟩⟩

/-- The connection formula for both half-planes. -/
theorem hasHalfPlaneJump {U : Set ℂ} {ε θ : ℝ} (hU : ∀ τ ∈ U, 0 < ε * τ.im)
    (h : ∀ α ∈ Ioo (θ - π / 2) θ, 0 < ε * Real.cos α)
    (h' : ∀ α ∈ Ioo (θ + π - π / 2) (θ + π), ε * Real.cos α < 0) {M : Fin 2 → Fin 2 → ℤ → ℂ}
    (hM : ∀ a b n,
      M a b n = if a = b ∧ n = 0 then 1 else if 0 < ε * n then constants a b n else 0) :
    family.HasHalfPlaneJump M θ U := by
  have h0 : (0 : ℂ) ∉ U := fun h0 => by simpa using hU 0 h0
  refine ⟨![fun τ => StirlingSeries.borelSum (direction ε (-1) τ) τ, fun _ => 1],
    ![fun τ => StirlingSeries.borelSum (direction ε 1 τ) τ, fun _ => 1], fun σ => ?_,
    fun τ hτ σ => ?_⟩
  · fin_cases σ
    · exact ⟨continuesSumsBelow_series hU fun α hα => by linarith [h' α hα],
        continuesSumsBelow_series hU fun α hα => by linarith [h α hα]⟩
    · exact ⟨continuesSumsBelow_one _ h0, continuesSumsBelow_one _ h0⟩
  · fin_cases σ
    · have h1 := StirlingSeries.hasSum_jump (u := direction ε (-1) τ) (v := direction ε 1 τ)
        (hU τ hτ) (hU τ hτ) (hU τ hτ) (by rw [re_direction_mul]; linarith [hU τ hτ])
        (by rw [re_direction_mul]; linarith [hU τ hτ])
      have h2 : HasSum (fun p : Fin 2 × ℤ => if p.1 = 1 then (if 0 < ε * p.2 then
          -(1 / p.2 : ℂ) * cexp (-(2 * π * I * p.2) / τ) else 0) else 0)
          (StirlingSeries.borelSum (direction ε (-1) τ) τ -
            StirlingSeries.borelSum (direction ε 1 τ) τ) := by
        refine (Function.Injective.hasSum_iff (g := fun k : ℤ => ((1 : Fin 2), k))
          (fun k k' h => congrArg Prod.snd h) fun p hp => if_neg fun h3 =>
            hp ⟨p.2, Prod.ext h3.symm rfl⟩).1 (h1.congr_fun fun k => ?_)
        simp
      have h3 := (hasSum_ite_eq ((0 : Fin 2), (0 : ℤ))
        (StirlingSeries.borelSum (direction ε 1 τ) τ)).add h2
      rw [add_sub_cancel] at h3
      refine h3.congr_fun fun p => ?_
      obtain ⟨j, n⟩ := p
      fin_cases j
      · by_cases hn : n = 0 <;> simp [hM, constants, singularPoint_family, hn]
      · by_cases hn : 0 < ε * n <;> simp [hM, constants, singularPoint_family, hn]
    · have h1 := hasSum_ite_eq ((1 : Fin 2), (0 : ℤ)) (1 : ℂ)
      refine h1.congr_fun fun p => ?_
      obtain ⟨j, n⟩ := p
      fin_cases j
      · by_cases hn : n = 0 <;> simp [hM, constants, singularPoint_family, hn]
      · by_cases hn : n = 0 <;> simp [hM, constants, singularPoint_family, hn]

/-- **The upper Stokes matrix connects the Borel sums across the upper half-plane**, although its
entry has infinitely many coefficients. -/
theorem hasUpperHalfPlaneJump_stokesMatrix :
    family.HasUpperHalfPlaneJump (family.upperStokesMatrix constants) := by
  refine ⟨1, one_pos, hasHalfPlaneJump (ε := 1) (fun τ hτ => ?_) (fun α hα => ?_) (fun α hα => ?_)
    fun a b n => ?_⟩
  · rw [one_mul]
    exact im_pos_of_upper one_pos hτ
  · rw [one_mul]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
  · rw [one_mul]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  · simp [upperStokesMatrix_constants]

/-- **The lower Stokes matrix connects the Borel sums across the lower half-plane.** -/
theorem hasLowerHalfPlaneJump_stokesMatrix :
    family.HasLowerHalfPlaneJump (family.lowerStokesMatrix constants) := by
  refine ⟨1, one_pos, hasHalfPlaneJump (ε := -1) (fun τ hτ => ?_) (fun α hα => ?_) (fun α hα => ?_)
    fun a b n => ?_⟩
  · have := im_neg_of_lower one_pos hτ
    linarith
  · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := α) (by linarith [hα.1])
      (by linarith [hα.2, Real.pi_pos])
    linarith
  · have := Real.cos_pos_of_mem_Ioo (x := α - 2 * π)
      ⟨by linarith [hα.1], by linarith [hα.2, Real.pi_pos]⟩
    rw [Real.cos_sub_two_pi] at this
    linarith
  · simp [lowerStokesMatrix_constants]

end ComplementaryLemmas.StirlingStokes
