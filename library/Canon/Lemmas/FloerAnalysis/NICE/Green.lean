/-
The Green function of a domain of a Riemann surface with barriers at its boundary points.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Perron
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The Green function of a domain

Let `U` be a connected relatively compact domain of a Riemann surface, with a barrier at each
point of its boundary.  For every point `p` of `U` there is a positive harmonic function on
`U \ {p}` with a logarithmic pole at `p` that tends to zero at the boundary, and it is at most
`-log |G|` for every holomorphic function `G` of modulus less than one vanishing at `p`.
-/

open Complex InnerProductSpace Metric Topology Filter Set
open scoped Manifold

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A holomorphic function read in any preferred chart is analytic. -/
theorem analyticAt_comp_chartAt_symm {G : S → ℂ} {U : Set S} (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U)
    (hU : IsOpen U) (y : S) {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hzU : (chartAt ℂ y).symm z ∈ U) :
    AnalyticAt ℂ (fun w => G ((chartAt ℂ y).symm w)) z := by
  have h1 : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w => G ((chartAt ℂ y).symm w))
      ((chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' U) :=
    hG.comp ((mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ y)).mono inter_subset_left)
      inter_subset_right
  exact (mdifferentiableOn_iff_differentiableOn.1 h1).analyticAt
    (((chartAt ℂ y).isOpen_inter_preimage_symm hU).mem_nhds ⟨hz, hzU⟩)

/-- The logarithm of the modulus of a non-vanishing holomorphic function is harmonic. -/
theorem harmonicInCharts_log_norm {G : S → ℂ} {U : Set S}
    (hG : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U) (hU : IsOpen U) (hne : ∀ x ∈ U, G x ≠ 0) :
    HarmonicInCharts (fun x => Real.log ‖G x‖) U := by
  intro x hx
  have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  exact (analyticAt_comp_chartAt_symm hG hU x (mem_chart_target ℂ x) (by rwa [hxx]))
    |>.harmonicAt_log_norm (by rw [hxx]; exact hne x hx)

/-- The logarithm of the distance to the centre in a chart is harmonic off the centre. -/
theorem harmonicInCharts_log_chartAt (y : S) (z₀ : ℂ) :
    HarmonicInCharts (fun x => Real.log ‖chartAt ℂ y x - z₀‖)
      ((chartAt ℂ y).source ∩ {x | chartAt ℂ y x ≠ z₀}) := by
  refine HarmonicInCharts.of_chart (y := y) inter_subset_left fun x hx => ?_
  have h : HarmonicAt (fun w => Real.log ‖w - z₀‖) (chartAt ℂ y x) :=
    (show AnalyticAt ℂ (fun w : ℂ => w - z₀) (chartAt ℂ y x) by fun_prop).harmonicAt_log_norm
      (sub_ne_zero.2 hx.2)
  refine (harmonicAt_congr_nhds ?_).1 h
  filter_upwards [(chartAt ℂ y).open_target.mem_nhds ((chartAt ℂ y).map_source hx.1)] with w hw
  rw [(chartAt ℂ y).right_inv hw]

/-- A bounded harmonic function on a punctured disk extends harmonically to the centre. -/
theorem exists_harmonicAt_of_bounded {d : ℂ → ℝ} {c : ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : ∀ z ∈ closedBall c r, z ≠ c → HarmonicAt d z)
    (hB : ∀ z ∈ closedBall c r, z ≠ c → |d z| ≤ B) :
    ∃ h : ℂ → ℝ, HarmonicAt h c ∧ ∀ᶠ z in 𝓝[≠] c, d z = h z := by
  have hsc : ContinuousOn d (sphere c r) := fun z hz =>
    (hd z (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr.ne')).1.continuousAt.continuousWithinAt
  obtain ⟨h, hc, hh, he⟩ := exists_harmonicOnNhd_eqOn_sphere hr hsc
  refine ⟨h, hh c (mem_ball_self hr), ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hc
  have key : ∀ z ∈ ball c r, z ≠ c → ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ ε > 0,
      s * (d z - h z) + ε * (Real.log ‖z - c‖ - Real.log r) ≤ 0 := by
    intro z hz hzc s hs ε hε
    set f := fun w => s * (d w - h w) + ε * (Real.log ‖w - c‖ - Real.log r) with hf
    -- an inner radius below which `f` is negative
    obtain ⟨ρ, hρ, hρz, hρr, hρf⟩ : ∃ ρ > 0, ρ < ‖z - c‖ ∧ ρ < r ∧
        ∀ w ∈ closedBall c r, ‖w - c‖ = ρ → f w ≤ 0 := by
      set ρ₁ := Real.exp (Real.log r - (|B| + C) / ε)
      have hzn : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
      refine ⟨min (min ρ₁ (‖z - c‖ / 2)) (r / 2), by positivity, ?_, ?_, fun w hw hwρ => ?_⟩
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hwc : w ≠ c := by
        rintro rfl
        rw [sub_self, norm_zero] at hwρ
        have : 0 < min (min ρ₁ (‖z - w‖ / 2)) (r / 2) := by positivity
        linarith
      have h1 : ‖w - c‖ ≤ ρ₁ := hwρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : Real.log ‖w - c‖ ≤ Real.log r - (|B| + C) / ε := by
        have := Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hwc)) h1
        rwa [Real.log_exp] at this
      have h3 : |s * (d w - h w)| ≤ |B| + C := by
        have e1 := hB w hw hwc
        have e2 := hC w hw
        rw [Real.norm_eq_abs] at e2
        have e3 := abs_sub (d w) (h w)
        have e4 := le_abs_self B
        rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;> linarith
      have h4 : ε * (Real.log ‖w - c‖ - Real.log r) ≤ -(|B| + C) := by
        have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 (Real.log r)) hε.le
        refine this.trans_eq ?_
        field_simp
        ring
      simp only [hf]
      linarith [le_abs_self (s * (d w - h w))]
    set V : Set ℂ := ball c r \ closedBall c ρ with hV
    have hVo : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
    have hcl : closure V ⊆ closedBall c r \ ball c ρ := by
      refine closure_minimal (fun w hw => ⟨ball_subset_closedBall hw.1, fun h =>
        hw.2 (ball_subset_closedBall h)⟩) (isClosed_closedBall.sdiff isOpen_ball)
    have hne : ∀ w ∈ closure V, w ≠ c := by
      rintro w hw rfl; exact (hcl hw).2 (mem_ball_self hρ)
    have hfh : ∀ w ∈ V, HarmonicAt f w := by
      intro w hw
      have hwc := hne w (subset_closure hw)
      have h1 := (((hd w (ball_subset_closedBall hw.1) hwc).sub (hh w hw.1)).const_smul (c := s))
      have h2 := ((((show AnalyticAt ℂ (fun w : ℂ => w - c) w by fun_prop).harmonicAt_log_norm
        (sub_ne_zero.2 hwc)).sub (harmonicAt_const (Real.log r)))).const_smul (c := ε)
      exact h1.add h2
    have hfc : ContinuousOn f (closure V) := by
      intro w hw
      have hwc := hne w hw
      have e1 : ContinuousWithinAt d (closure V) w :=
        (hd w (hcl hw).1 hwc).1.continuousAt.continuousWithinAt
      have e2 : ContinuousWithinAt h (closure V) w := (hc.mono fun v hv => (hcl hv).1) w hw
      have e3 : ContinuousWithinAt (fun w => Real.log ‖w - c‖) (closure V) w :=
        ContinuousAt.continuousWithinAt (ContinuousAt.log (f := fun w => ‖w - c‖) (by fun_prop)
          (norm_ne_zero_iff.2 (sub_ne_zero.2 hwc)))
      exact (continuousWithinAt_const.mul (e1.sub e2)).add
        (continuousWithinAt_const.mul (e3.sub continuousWithinAt_const))
    have hzV : z ∈ V := ⟨hz, by rw [mem_closedBall, dist_eq_norm]; linarith⟩
    refine nonpos_of_eventuallyEq_of_isLocalMax hVo
      ((isCompact_closedBall c r).of_isClosed_subset isClosed_closure fun w hw => (hcl hw).1)
      (fun e => ?_) hfc (fun w hw => ?_)
      (fun w hw hl => harmonicAt_eventuallyEq_of_isLocalMax (hfh w hw) hl) z hzV
    · exact (hcl (e ▸ mem_univ c : c ∈ closure V)).2 (mem_ball_self hρ)
    · rw [hVo.frontier_eq] at hw
      obtain ⟨h1, h2⟩ := hcl hw.1
      rw [mem_ball, not_lt, dist_eq_norm] at h2
      by_cases h3 : w ∈ ball c r
      · refine hρf w h1 (le_antisymm ?_ h2)
        by_contra h4
        rw [not_le] at h4
        exact hw.2 ⟨h3, by rw [mem_closedBall, dist_eq_norm]; linarith⟩
      · have h5 : w ∈ sphere c r := le_antisymm h1 (not_lt.1 h3)
        have h6 : ‖w - c‖ = r := by simpa [dist_eq_norm] using h5
        simp [hf, he h5, h6]
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c hr), self_mem_nhdsWithin] with z hz hzc
  have hk : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * (d z - h z) ≤ 0 := by
    intro s hs
    refine le_of_tendsto' (f := fun n : ℕ => s * (d z - h z))
      (x := atTop) tendsto_const_nhds fun n => ?_
    have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
    by_contra hpos
    rw [not_le] at hpos
    set L := Real.log r - Real.log ‖z - c‖
    have := key z hz hzc s hs (s * (d z - h z) / (2 * (|L| + 1))) (by positivity)
    have h1 : s * (d z - h z) / (2 * (|L| + 1)) * L ≤ s * (d z - h z) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self L]
    have h2 : s * (d z - h z) / (2 * (|L| + 1)) * (Real.log ‖z - c‖ - Real.log r) =
        -(s * (d z - h z) / (2 * (|L| + 1)) * L) := by ring
    linarith
  linarith [hk 1 (Or.inl rfl), hk (-1) (Or.inr rfl)]

omit [RiemannSurface S] in
/-- Non-negative multiples of functions below harmonic ones are below harmonic ones. -/
theorem BelowHarmonic.const_mul {O : Set S} {v : S → ℝ} (hv : BelowHarmonic O v) {c : ℝ}
    (hc : 0 < c) : BelowHarmonic O fun x => c * v x := by
  refine ⟨continuousOn_const.mul hv.1, fun V h hV hVc hVO hhc hh hfr y hy => ?_⟩
  have := hv.2 V (fun x => c⁻¹ * h x) hV hVc hVO (continuousOn_const.mul hhc) (hh.const_mul _)
    (fun z hz => by rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact hfr z hz) y hy
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm] at this
  exact this

omit [RiemannSurface S] in
/-- Non-negative multiples of functions supported from above are supported from above. -/
theorem SupportedAbove.const_mul {V : Set S} {B : S → ℝ} (hB : SupportedAbove V B) {c : ℝ}
    (hc : 0 ≤ c) : SupportedAbove V fun x => c * B x := fun x hx => by
  obtain ⟨u, h1, h2, h3⟩ := hB x hx
  exact ⟨fun y => c * u y, h1.mono fun y hy => hy.const_mul c,
    h2.mono fun y hy => mul_le_mul_of_nonneg_left hy hc, by simp [h3]⟩

variable [PreconnectedSpace S]

/-- A function below harmonic ones on `U` outside a closed set, vanishing outside a compact
subset of `U`, is at most a positive function supported from above by harmonic ones there. -/
theorem le_of_compactSupport {U E : Set S} {v B : S → ℝ} (hU : IsOpen U) (hUne : U ≠ univ)
    (hE : IsClosed E) {E' : Set S} (hE' : IsClosed E') (hEE' : E' ⊆ interior E)
    (hv : BelowHarmonic (U \ E') v) {K : Set S} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv0 : ∀ x, x ∉ K → v x = 0) (hB : SupportedAbove (U \ E) B) (hBc : ContinuousOn B U)
    (hB0 : ∀ x ∈ U, 0 ≤ B x) (hfr : ∀ x ∈ U, x ∈ frontier E → v x ≤ B x) :
    ∀ x ∈ U \ E, v x ≤ B x := by
  intro x hx
  by_cases hxK : x ∈ K
  swap
  · rw [hv0 x hxK]; exact hB0 x hx.1
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨L, hLo, hKL, hLU, hLc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have hcl : closure (L \ E) ⊆ U \ E' := fun z hz => by
    refine ⟨hLU (closure_mono sdiff_subset hz), fun hzE => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ isOpen_interior (hEE' hzE)
    exact hw2.2 (interior_subset hw1)
  refine hv.le_of_frontier (hU.sdiff hE') (hLo.sdiff hE)
    (hLc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) hcl
    (fun e => hUne (univ_subset_iff.1 (e ▸ hcl.trans sdiff_subset)))
    (fun z hz => hB z ⟨hLU (subset_closure hz.1), hz.2⟩) (hBc.mono (hcl.trans sdiff_subset))
    (fun z hz => ?_) x ⟨hKL hxK, hx.2⟩
  rw [(hLo.sdiff hE).frontier_eq] at hz
  have hzU : z ∈ U := (hcl hz.1).1
  by_cases hzE : z ∈ E
  · refine hfr z hzU ⟨subset_closure hzE, fun hzi => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz.1 _ isOpen_interior hzi
    exact hw2.2 (interior_subset hw1)
  · rw [hv0 z fun h => hz.2 ⟨hKL h, hzE⟩]; exact hB0 z hzU

/-- In a domain with barriers, a family of functions below harmonic ones outside a chart disk,
at most one and vanishing outside compact subsets, is uniformly less than one on a larger
circle. -/
theorem exists_lt_one_on_sphere {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUne : closure U ≠ univ)
    (hbar : ∀ ζ ∈ frontier U, ∃ b : S → ℝ, ContinuousOn b U ∧ (∀ x ∈ U, 0 < b x) ∧
      SupportedAbove U b ∧ Tendsto b (𝓝[U] ζ) (𝓝 0))
    {p : S} {z₀ : ℂ} {r R R' : ℝ} (hr : 0 < r) (hrR : r < R) (hRR' : R < R')
    (hsub : closedBall z₀ R' ⊆ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' U) :
    ∃ θ < (1 : ℝ), ∀ (v : S → ℝ) (K : Set S),
      BelowHarmonic (U \ (chartAt ℂ p).symm '' closedBall z₀ r) v →
      (∀ x ∈ U \ (chartAt ℂ p).symm '' closedBall z₀ r, v x ≤ 1) → IsCompact K → K ⊆ U →
      (∀ x, x ∉ K → v x = 0) → ∀ x ∈ (chartAt ℂ p).symm '' sphere z₀ R, v x ≤ θ := by
  classical
  set φ := chartAt ℂ p
  have hR : 0 < R := hr.trans hrR
  have hs : ∀ {t : ℝ}, t ≤ R' → closedBall z₀ t ⊆ φ.target := fun ht z hz =>
    (hsub (closedBall_subset_closedBall ht hz)).1
  set E := φ.symm '' closedBall z₀ r
  set E₁ := φ.symm '' closedBall z₀ R
  obtain ⟨hDo, -, hEc, -⟩ := chartDisk hr (hs (hrR.le.trans hRR'.le))
  obtain ⟨hD₁o, -, hE₁c, -⟩ := chartDisk hR (hs hRR'.le)
  obtain ⟨hD'o, -, -, -⟩ := chartDisk (hR.trans hRR') (hs le_rfl)
  have hEU : φ.symm '' closedBall z₀ R' ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).2
  have hE₁U : E₁ ⊆ U := (image_mono (closedBall_subset_closedBall hRR'.le)).trans hEU
  have hEi : E ⊆ interior E₁ :=
    (image_mono (closedBall_subset_ball hrR)).trans
      (interior_maximal (image_mono ball_subset_closedBall) hD₁o)
  set O := U \ E
  have hOo : IsOpen O := hU.sdiff hEc.isClosed
  have hOne : O ≠ univ := fun e =>
    hUne (univ_subset_iff.1 ((e ▸ sdiff_subset : univ ⊆ U).trans subset_closure))
  set Q : (S → ℝ) → Prop := fun v => BelowHarmonic O v ∧ (∀ x ∈ O, v x ≤ 1) ∧
    ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x, x ∉ K → v x = 0
  set ω := fun x => sSup {t | ∃ v, Q v ∧ v x = t}
  have h0 : Q fun _ => 0 :=
    ⟨belowHarmonic_of_supported hOne continuousOn_const fun x hx => ⟨fun _ => 0,
      Eventually.of_forall fun _ => harmonicInCharts_const 0, by simp, by simp⟩,
      fun _ _ => zero_le_one, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  have hω : HarmonicInCharts ω O := by
    refine harmonicInCharts_sSup hOo hOne (fun v hv => hv.1) ⟨_, h0⟩ ?_ ?_ ?_
    · rintro u v ⟨h1, h2, K, hK, hKU, h3⟩ ⟨h1', h2', K', hK', hKU', h3'⟩
      exact ⟨h1.max h1', fun x hx => max_le (h2 x hx) (h2' x hx), K ∪ K', hK.union hK',
        union_subset hKU hKU', fun x hx => by
          rw [mem_union, not_or] at hx; simp [h3 x hx.1, h3' x hx.2]⟩
    · rintro v w ⟨h1, h2, K', hK', hKU', h3⟩ hw K hK hKO hwv
      have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
      refine ⟨hw, fun x hx => ?_, K' ∪ K, hK'.union hK, union_subset hKU' (hKO.trans sdiff_subset),
        fun x hx => by rw [mem_union, not_or] at hx; rw [hwv hx.2, h3 x hx.1]⟩
      by_cases hxK : x ∈ K
      · obtain ⟨L, hLo, hKL, hLO, hLc⟩ := exists_open_between_and_isCompact_closure hK hOo hKO
        refine hw.2 L (fun _ => 1) hLo hLc hLO continuousOn_const (harmonicInCharts_const 1)
          (fun z hz => ?_) x (hKL hxK)
        rw [hLo.frontier_eq] at hz
        rw [hwv fun h => hz.2 (hKL h)]
        exact h2 z (hLO hz.1)
      · rw [hwv hxK]; exact h2 x hx
    · exact fun x hx => ⟨O, hOo.mem_nhds hx, 1, fun v hv y hy => hv.2.1 y hy⟩
  have hω1 : ∀ x ∈ O, ω x ≤ 1 := fun x hx =>
    csSup_le ⟨0, _, h0, rfl⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hv.2.1 x hx)
  have hsO : φ.symm '' sphere z₀ R ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hE₁U ⟨z, sphere_subset_closedBall hz, rfl⟩, ?_⟩
    rintro ⟨z', hz', he⟩
    have : z' = z := φ.symm.injOn (hs (hrR.le.trans hRR'.le) hz')
      (hs hRR'.le (sphere_subset_closedBall hz)) he
    subst this
    linarith [mem_closedBall.1 hz', mem_sphere.1 hz]
  obtain ⟨x₁, hx₁, hmax⟩ := ((isCompact_sphere z₀ R).image_of_continuousOn
    (φ.continuousOn_symm.mono (sphere_subset_closedBall.trans (hs hRR'.le)))).exists_isMaxOn
    ((NormedSpace.sphere_nonempty.2 hR.le).image _)
    (fun x hx => (hω.continuousAt (hsO hx)).continuousWithinAt)
  refine ⟨ω x₁, lt_of_le_of_ne (hω1 x₁ (hsO hx₁)) fun h1 => ?_,
    fun v K hv hv1 hK hKU hv0 x hx => ?_⟩
  swap
  · have hbd : BddAbove {t | ∃ u, Q u ∧ u x = t} :=
      ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact hu.2.1 x (hsO hx)⟩
    exact (le_csSup hbd ⟨v, ⟨hv, hv1, K, hK, hKU, hv0⟩, rfl⟩).trans (hmax hx)
  -- if `ω` were one somewhere on the circle it would be one up to the boundary of `U`
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set C := connectedComponentIn O x₁
  have hCo : IsOpen C := hOo.connectedComponentIn
  have hC1 : ∀ x ∈ C, ω x = 1 := by
    intro x hx
    by_contra hne
    have hAo : IsOpen {y ∈ C | ω y = 1} := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hyO := connectedComponentIn_subset _ _ hy.1
      have hloc : IsLocalMax ω y := by
        filter_upwards [hOo.mem_nhds hyO] with z hz
        rw [hy.2]; exact hω1 z hz
      filter_upwards [hω.eventuallyEq_of_isLocalMax hyO hloc, hCo.mem_nhds hy.1] with z e1 e2
      exact ⟨e2, e1.trans hy.2⟩
    have hBo : IsOpen {y ∈ C | ω y ≠ 1} :=
      ContinuousOn.isOpen_inter_preimage (fun y hy => (hω.continuousAt
        (connectedComponentIn_subset _ _ hy)).continuousWithinAt) hCo isOpen_compl_singleton
    obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_connectedComponentIn _ _ hAo hBo
      (fun y hy => (em (ω y = 1)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩))
      ⟨x₁, mem_connectedComponentIn (hsO hx₁), mem_connectedComponentIn (hsO hx₁), h1⟩
      ⟨x, hx, hx, hne⟩
    exact hyB.2 hyA.2
  -- the component contains the annulus, so with the small disk it is all of `U`
  have hann : φ.symm '' (ball z₀ R' \ closedBall z₀ r) ⊆ C := by
    have hpc : IsPreconnected (φ.symm '' (ball z₀ R' \ closedBall z₀ r)) := by
      refine IsPreconnected.image ?_ _ (φ.continuousOn_symm.mono fun z hz =>
        hs le_rfl (ball_subset_closedBall hz.1))
      have hball : ball z₀ R' \ closedBall z₀ r =
          (fun q : ℝ × ℝ => z₀ + q.1 * Complex.exp (q.2 * Complex.I)) '' (Ioo r R' ×ˢ univ) := by
        ext z
        simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le, mem_image,
          mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨‖z - z₀‖, Complex.arg (z - z₀), ⟨h2, h1⟩, by
            rw [Complex.norm_mul_exp_arg_mul_I]; ring⟩
        · rintro ⟨a, t, ⟨h1, h2⟩, rfl⟩
          have : ‖z₀ + (a : ℂ) * Complex.exp (t * Complex.I) - z₀‖ = a := by
            simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos (hr.trans h1)]
          rw [this]; exact ⟨h2, h1⟩
      rw [hball]
      exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
    refine hpc.subset_connectedComponentIn ?_ ?_
    · obtain ⟨z, hz, rfl⟩ := hx₁
      refine ⟨z, ⟨mem_ball.2 (lt_of_le_of_lt (le_of_eq hz) hRR'), fun h => ?_⟩, rfl⟩
      linarith [mem_closedBall.1 h, mem_sphere.1 hz]
    · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨hEU ⟨z, ball_subset_closedBall hz1, rfl⟩, ?_⟩
      rintro ⟨z', hz', he⟩
      exact hz2 (φ.symm.injOn (hs (hrR.le.trans hRR'.le) hz') (hs le_rfl (ball_subset_closedBall
        hz1)) he ▸ hz')
  have hCcl : ∀ y ∈ O, y ∈ closure C → y ∈ C := by
    intro y hy hyC
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hyC _ (hOo.connectedComponentIn (x := y))
      (mem_connectedComponentIn hy)
    have e : connectedComponentIn O x₁ = connectedComponentIn O y :=
      (connectedComponentIn_eq hw2).trans (connectedComponentIn_eq hw1).symm
    show y ∈ connectedComponentIn O x₁
    rw [e]
    exact mem_connectedComponentIn hy
  have hCU : ∀ x ∈ U, x ∈ C ∪ E := by
    have hWo : IsOpen (C ∪ φ.symm '' ball z₀ R') := hCo.union hD'o
    have hrest : IsOpen (U \ closure (C ∪ E)) := hU.sdiff isClosed_closure
    intro x hx
    by_contra hne
    have hsplit : U ⊆ (C ∪ φ.symm '' ball z₀ R') ∪ (U \ closure (C ∪ E)) := by
      intro y hy
      by_cases hyc : y ∈ closure (C ∪ E)
      · left
        rw [closure_union, hEc.isClosed.closure_eq] at hyc
        rcases hyc with hyC | hyE
        · by_cases hyE : y ∈ E
          · exact Or.inr (image_mono (closedBall_subset_ball (hrR.trans hRR')) hyE)
          · exact Or.inl (hCcl y ⟨hy, hyE⟩ hyC)
        · exact Or.inr (image_mono (closedBall_subset_ball (hrR.trans hRR')) hyE)
      · exact Or.inr ⟨hy, hyc⟩
    obtain ⟨w, -, hwW, hwR⟩ := hUc _ _ hWo hrest hsplit
      ⟨x₁, (hsO hx₁).1, Or.inl (mem_connectedComponentIn (hsO hx₁))⟩
      ⟨x, hx, hx, fun hxc => by
        rw [closure_union, hEc.isClosed.closure_eq] at hxc
        rcases hxc with hxC | hxE
        · exact hne (Or.inl (hCcl x ⟨hx, fun h => hne (Or.inr h)⟩ hxC))
        · exact hne (Or.inr hxE)⟩
    rcases hwW with h | ⟨z, hz, rfl⟩
    · exact hwR.2 (subset_closure (Or.inl h))
    · refine hwR.2 (subset_closure ?_)
      by_cases hzr : z ∈ closedBall z₀ r
      · exact Or.inr ⟨z, hzr, rfl⟩
      · exact Or.inl (hann ⟨z, ⟨hz, hzr⟩, rfl⟩)
  obtain ⟨ζ, hζ⟩ : (frontier U).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨x₁, (hsO hx₁).1⟩, fun e => hUne (by rw [e, closure_univ])⟩
  obtain ⟨b, hbc, hbp, hbs, hbt⟩ := hbar ζ hζ
  obtain ⟨y₁, hy₁, hmin⟩ := hE₁c.exists_isMinOn ⟨φ.symm z₀, z₀, mem_closedBall_self hR.le, rfl⟩
    (hbc.mono hE₁U)
  have hm : 0 < b y₁ := hbp y₁ (hE₁U hy₁)
  have hωb : ∀ x ∈ U \ E₁, ω x ≤ (b y₁)⁻¹ * b x := by
    intro x hx
    refine csSup_le ⟨0, _, h0, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, hv1, K, hK, hKU, hv0⟩, rfl⟩
    refine le_of_compactSupport hU (fun e => hUne (by rw [e, closure_univ])) hE₁c.isClosed
      hEc.isClosed hEi hv hK hKU hv0 (fun z hz => (hbs.const_mul (inv_nonneg.2 hm.le)) z hz.1)
      (continuousOn_const.mul hbc) (fun z hz => by have := hbp z hz; positivity)
      (fun z hzU hz => ?_) x hx
    have hzE : z ∈ E₁ := hE₁c.isClosed.frontier_subset hz
    refine (hv1 z ⟨hzU, fun h => hz.2 (hEi h)⟩).trans ?_
    rw [← div_eq_inv_mul, le_div_iff₀ hm, one_mul]
    exact hmin hzE
  have hev : ∀ᶠ x in 𝓝[U] ζ, x ∉ E₁ ∧ (b y₁)⁻¹ * b x < 1 := by
    refine Filter.Eventually.and ?_ ?_
    · exact nhdsWithin_le_nhds (hE₁c.isClosed.isOpen_compl.mem_nhds fun h =>
        (hU.frontier_eq ▸ hζ).2 (hE₁U h))
    · have h := hbt.const_mul (b y₁)⁻¹
      rw [mul_zero] at h
      exact h.eventually (eventually_lt_nhds zero_lt_one)
  have : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hζ)
  obtain ⟨x, ⟨hxE, hxb⟩, hxU⟩ := (hev.and self_mem_nhdsWithin).exists
  have hxC : x ∈ C := by
    rcases hCU x hxU with h | h
    · exact h
    · exact absurd (image_mono (closedBall_subset_closedBall hrR.le) h) hxE
  linarith [hC1 x hxC, hωb x ⟨hxU, hxE⟩]

/-- **The Green function**: in a connected domain with barriers at its boundary points there is
for every point `p` a positive harmonic function off `p` with a logarithmic pole at `p`, tending
to zero at the boundary, and at most `-log |G|` for every holomorphic `G` of modulus less than one
vanishing at `p`. -/
theorem exists_green {U : Set S} (hU : IsOpen U) (hUc : IsPreconnected U) (hUne : closure U ≠ univ)
    (hbar : ∀ ζ ∈ frontier U, ∃ b : S → ℝ, ContinuousOn b U ∧ (∀ x ∈ U, 0 < b x) ∧
      SupportedAbove U b ∧ Tendsto b (𝓝[U] ζ) (𝓝 0))
    {p : S} (hp : p ∈ U) :
    ∃ g : S → ℝ, HarmonicInCharts g (U \ {p}) ∧ (∀ x ∈ U \ {p}, 0 < g x) ∧
      (∃ h : ℂ → ℝ, HarmonicAt h (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        g ((chartAt ℂ p).symm z) = h z - Real.log ‖z - chartAt ℂ p p‖) ∧
      (∀ ζ ∈ frontier U, Tendsto g (𝓝[U] ζ) (𝓝 0)) ∧
      ∀ G : S → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G U → G p = 0 → (∀ x ∈ U, ‖G x‖ < 1) →
        ∀ x ∈ U, G x ≠ 0 → g x ≤ -Real.log ‖G x‖ := by
  classical
  set φ := chartAt ℂ p
  set z₀ := φ p
  have hpp : φ.symm z₀ = p := φ.left_inv (mem_chart_source ℂ p)
  obtain ⟨R', hR', hsub⟩ := exists_closedBall_subset hU hp
  set R := R' / 2 with hRd
  set r := R' / 4 with hrd
  have hr : 0 < r := by positivity
  have hrR : r < R := by linarith
  have hRR' : R < R' := by linarith
  have hR : 0 < R := hr.trans hrR
  have hs : ∀ {t : ℝ}, t ≤ R' → closedBall z₀ t ⊆ φ.target := fun ht z hz =>
    (hsub (closedBall_subset_closedBall ht hz)).1
  have hEU : ∀ z ∈ closedBall z₀ R', φ.symm z ∈ U := fun z hz => (hsub hz).2
  have hinj : ∀ z ∈ closedBall z₀ R', φ.symm z = p → z = z₀ := fun z hz e =>
    φ.symm.injOn (hs le_rfl hz) (mem_chart_target ℂ p) (e.trans hpp.symm)
  have hUne' : U ≠ univ := fun e => hUne (by rw [e, closure_univ])
  set O := U \ {p}
  have hOo : IsOpen O := hU.sdiff isClosed_singleton
  have hOne : O ≠ univ := fun e => (e ▸ mem_univ p : p ∈ O).2 rfl
  set Pf : (S → ℝ) → Prop := fun v => BelowHarmonic O v ∧
    (∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x, x ∉ K → v x = 0) ∧
    ∃ C, ∀ᶠ x in 𝓝[≠] p, v x + Real.log ‖φ x - z₀‖ ≤ C
  obtain ⟨θ', hθ', hθv'⟩ := exists_lt_one_on_sphere hU hUc hUne hbar hr hrR hRR' hsub
  set θ := max θ' 0
  have hθ : θ < 1 := max_lt hθ' one_pos
  have hθ0 : 0 ≤ θ := le_max_right _ _
  set M₀ := Real.log (R / r) / (1 - θ)
  set E := φ.symm '' closedBall z₀ r
  set E₁ := φ.symm '' closedBall z₀ R
  obtain ⟨hDo, -, hEc, -⟩ := chartDisk hr (hs (hrR.le.trans hRR'.le))
  obtain ⟨hD₁o, -, hE₁c, hfr₁⟩ := chartDisk hR (hs hRR'.le)
  have hE₁U : E₁ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; exact hEU z (closedBall_subset_closedBall hRR'.le hz)
  have hEi : E ⊆ interior E₁ :=
    (image_mono (closedBall_subset_ball hrR)).trans
      (interior_maximal (image_mono ball_subset_closedBall) hD₁o)
  have hpE : p ∈ interior E := interior_maximal (image_mono ball_subset_closedBall) hDo
    ⟨z₀, mem_ball_self hr, hpp⟩
  -- the bound at the circle of radius `r` and the logarithmic bound inside
  have hbound : ∀ v, Pf v → (∀ x ∈ U \ E, v x ≤ M₀) ∧
      ∀ z ∈ closedBall z₀ R, z ≠ z₀ →
        v (φ.symm z) ≤ M₀ + Real.log R - Real.log ‖z - z₀‖ := by
    rintro v ⟨hv, ⟨K, hK, hKU, hv0⟩, C, hC⟩
    have hsphO : ∀ z ∈ closedBall z₀ R', z ≠ z₀ → φ.symm z ∈ O := fun z hz hne =>
      ⟨hEU z hz, fun e => hne (hinj z hz e)⟩
    have hsph : ∀ {t}, 0 < t → t ≤ R' → φ.symm '' sphere z₀ t ⊆ O := by
      rintro t ht htR _ ⟨z, hz, rfl⟩
      exact hsphO z (closedBall_subset_closedBall htR (sphere_subset_closedBall hz))
        (ne_of_mem_sphere hz ht.ne')
    obtain ⟨xM, hxM, hmaxM⟩ := ((isCompact_sphere z₀ r).image_of_continuousOn
      (φ.continuousOn_symm.mono (sphere_subset_closedBall.trans (hs (hrR.le.trans hRR'.le)))))
      |>.exists_isMaxOn ((NormedSpace.sphere_nonempty.2 hr.le).image _)
      (hv.1.mono (hsph hr (hrR.le.trans hRR'.le)))
    set M := max (v xM) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    -- outside the small disk `v ≤ M`
    have hout : ∀ x ∈ U \ E, v x ≤ M := by
      have hp' : ({p} : Set S) ⊆ interior E := singleton_subset_iff.2 hpE
      refine le_of_compactSupport (B := fun _ => M) hU hUne' hEc.isClosed isClosed_singleton hp'
        hv hK hKU hv0 (fun z _ => ⟨fun _ => M, Eventually.of_forall fun _ =>
          harmonicInCharts_const M, by simp, rfl⟩) continuousOn_const (fun _ _ => hM0) ?_
      intro z _ hz
      have hz' : z ∈ φ.symm '' sphere z₀ r := by
        obtain ⟨w, hw, rfl⟩ := hEc.isClosed.frontier_subset hz
        refine ⟨w, ?_, rfl⟩
        rcases eq_or_lt_of_le (mem_closedBall.1 hw) with h | h
        · exact h
        · exact absurd (interior_maximal (image_mono ball_subset_closedBall) hDo ⟨w, h, rfl⟩) hz.2
      exact (hmaxM hz').trans (le_max_left _ _)
    -- hence `v ≤ θ M` on the circle of radius `R`
    have hθM : ∀ z ∈ sphere z₀ R, v (φ.symm z) ≤ θ * M := by
      intro z hz
      have key : ∀ n : ℕ, v (φ.symm z) ≤ θ * (M + 1 / (n + 1)) := fun n => by
        have hc : 0 < M + 1 / ((n : ℝ) + 1) := add_pos_of_nonneg_of_pos hM0 (by positivity)
        have := hθv' (fun x => (M + 1 / ((n : ℝ) + 1))⁻¹ * v x) K ?_ ?_ hK hKU
          (fun x hx => by simp [hv0 x hx]) _ ⟨z, hz, rfl⟩
        · rw [← div_eq_inv_mul, div_le_iff₀ hc] at this
          exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc.le)
        · refine BelowHarmonic.const_mul ⟨hv.1.mono ?_, fun V h h1 h2 h3 => hv.2 V h h1 h2
            (h3.trans ?_)⟩ (inv_pos.2 hc) <;>
          exact fun x hx => ⟨hx.1, fun e => hx.2 (interior_subset (e ▸ hpE))⟩
        · intro x hx
          rw [← div_eq_inv_mul, div_le_one hc]
          linarith [hout x hx, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add M).const_mul θ
      rw [add_zero] at hlim
      exact ge_of_tendsto' hlim key
    -- the logarithmic bound
    set m := θ * M
    have hin : ∀ z ∈ ball z₀ R, z ≠ z₀ →
        v (φ.symm z) ≤ m + Real.log R - Real.log ‖z - z₀‖ := by
      intro z hz hzne
      have hzn : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzne)
      have key : ∀ n : ℕ, v (φ.symm z) ≤
          m + (1 + 1 / ((n : ℝ) + 1)) * (Real.log R - Real.log ‖z - z₀‖) := by
        intro n
        set ε := 1 / ((n : ℝ) + 1)
        have hε : 0 < ε := by positivity
        -- near the pole `v` is below the comparison function
        have hev : ∀ᶠ x in 𝓝[≠] p,
            v x ≤ m + (1 + ε) * (Real.log R - Real.log ‖φ x - z₀‖) := by
          have h1 : Tendsto (fun x => ‖φ x - z₀‖) (𝓝[≠] p) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : ContinuousAt (fun x => ‖φ x - z₀‖) p :=
                ((φ.continuousAt (mem_chart_source ℂ p)).sub continuousAt_const).norm
              have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
              simpa [z₀] using h
            · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
                (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with x hx hxs
              exact norm_pos_iff.2 (sub_ne_zero.2 fun e => hx (φ.injOn hxs (mem_chart_source ℂ p) e))
          filter_upwards [hC, (Real.tendsto_log_nhdsGT_zero.comp h1).eventually
            (eventually_le_atBot (((1 + ε) * Real.log R + m - C) / ε))] with x hx1 hx2
          simp only [Function.comp_apply] at hx2
          rw [le_div_iff₀ hε] at hx2
          nlinarith
        obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
        have hc0 : ContinuousAt φ.symm z₀ :=
          φ.symm.continuousAt (mem_chart_target ℂ p)
        obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1
          (hc0.preimage_mem_nhds (hNo.mem_nhds (by rw [hpp]; exact hpN)))
        set ρ' := min (ρ / 2) (‖z - z₀‖ / 2) with hρ'
        have hρ'0 : 0 < ρ' := by positivity
        have hρ'z : ρ' < ‖z - z₀‖ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        set D := φ.symm '' (ball z₀ R \ closedBall z₀ ρ')
        have hDop : IsOpen D := φ.isOpen_image_symm_of_subset_target
          (isOpen_ball.sdiff isClosed_closedBall)
          (sdiff_subset.trans (ball_subset_closedBall.trans (hs hRR'.le)))
        have hclD : closure D ⊆ φ.symm '' (closedBall z₀ R \ ball z₀ ρ') :=
          closure_minimal (image_mono fun w hw =>
            ⟨ball_subset_closedBall hw.1, fun h => hw.2 (ball_subset_closedBall h)⟩)
            (((isCompact_closedBall z₀ R).diff isOpen_ball).image_of_continuousOn
              (φ.continuousOn_symm.mono (sdiff_subset.trans (hs hRR'.le)))).isClosed
        have hclO : closure D ⊆ O := fun x hx => by
          obtain ⟨w, hw, rfl⟩ := hclD hx
          refine hsphO w (closedBall_subset_closedBall hRR'.le hw.1) fun e => ?_
          exact hw.2 (e ▸ mem_ball_self hρ'0)
        have hclS : closure D ⊆ φ.source ∩ {x | φ x ≠ z₀} := fun x hx => by
          obtain ⟨w, hw, rfl⟩ := hclD hx
          refine ⟨φ.map_target (hs hRR'.le hw.1), ?_⟩
          show φ (φ.symm w) ≠ z₀
          rw [φ.right_inv (hs hRR'.le hw.1)]
          rintro rfl
          exact hw.2 (mem_ball_self hρ'0)
        have hh : HarmonicInCharts
            (fun x => (m + (1 + ε) * Real.log R) - (1 + ε) * Real.log ‖φ x - z₀‖)
            (φ.source ∩ {x | φ x ≠ z₀}) :=
          (harmonicInCharts_const _).sub ((harmonicInCharts_log_chartAt p z₀).const_mul _)
        have := hv.2 D _ hDop ((((isCompact_closedBall z₀ R).diff isOpen_ball).image_of_continuousOn
            (φ.continuousOn_symm.mono (sdiff_subset.trans (hs hRR'.le)))).of_isClosed_subset
              isClosed_closure hclD) hclO
            (fun x hx => (hh.continuousAt (hclS hx)).continuousWithinAt)
            (hh.mono (subset_closure.trans hclS)) (fun x hx => ?_) (φ.symm z)
            ⟨z, ⟨hz, by rw [mem_closedBall, dist_eq_norm]; linarith⟩, rfl⟩
        · rw [φ.right_inv (hs hRR'.le (ball_subset_closedBall hz))] at this
          linarith
        · rw [hDop.frontier_eq] at hx
          obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hclD hx.1
          rw [φ.right_inv (hs hRR'.le hw1)]
          by_cases hwR : w ∈ ball z₀ R
          · have hwρ : w ∈ closedBall z₀ ρ' := by
              by_contra h; exact hx.2 ⟨w, ⟨hwR, h⟩, rfl⟩
            have hwne : φ.symm w ≠ p := fun e => by
              have := hinj w (closedBall_subset_closedBall hRR'.le hw1) e
              exact hw2 (this ▸ mem_ball_self hρ'0)
            have := hN (φ.symm w) (hρN (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hwρ)
              (lt_of_le_of_lt (min_le_left _ _) (by linarith))))) hwne
            rw [φ.right_inv (hs hRR'.le hw1)] at this
            linarith
          · have hwS : w ∈ sphere z₀ R := le_antisymm hw1 (not_lt.1 hwR)
            have hn : ‖w - z₀‖ = R := by simpa [dist_eq_norm] using hwS
            rw [hn]
            linarith [hθM w hwS]
      have hlim := ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const
        (Real.log R - Real.log ‖z - z₀‖))).const_add m
      rw [add_zero, one_mul] at hlim
      have := ge_of_tendsto' hlim key
      linarith
    -- the two bounds close up
    have hM : M ≤ M₀ := by
      rw [le_div_iff₀ (sub_pos.2 hθ)]
      have hlog : 0 < Real.log (R / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
      rcases le_or_gt M 0 with h | h
      · nlinarith
      · obtain ⟨w, hw, hwx⟩ := hxM
        have hwne := ne_of_mem_sphere hw hr.ne'
        have h1 := hin w (mem_ball.2 (lt_of_le_of_lt (le_of_eq hw) hrR)) hwne
        have hn : ‖w - z₀‖ = r := by simpa [dist_eq_norm] using hw
        rw [hwx, hn] at h1
        have hM' : M = v xM := max_eq_left (le_of_lt (by
          by_contra h'; rw [not_lt] at h'
          exact absurd (max_eq_right h') h.ne'))
        rw [Real.log_div hR.ne' hr.ne'] at hlog ⊢
        simp only [m] at h1
        nlinarith
    have hm : m ≤ M₀ := (mul_le_of_le_one_left hM0 hθ.le).trans hM
    refine ⟨fun x hx => (hout x hx).trans hM, fun z hz hzne => ?_⟩
    rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h | h
    · have hn : ‖z - z₀‖ = R := by simpa [dist_eq_norm] using h
      rw [hn]
      linarith [hθM z h]
    · linarith [hin z h hzne]
  -- two members of the family
  have h0 : Pf fun _ => 0 :=
    ⟨belowHarmonic_of_supported hOne continuousOn_const fun x _ => ⟨fun _ => 0,
      Eventually.of_forall fun _ => harmonicInCharts_const 0, by simp, by simp⟩,
      ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩, 0, by
      filter_upwards [nhdsWithin_le_nhds ((φ.continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds
        (ball_mem_nhds z₀ one_pos))] with x hx
      rw [zero_add]
      exact Real.log_nonpos (norm_nonneg _) (by
        have : ‖φ x - z₀‖ < 1 := by simpa [dist_eq_norm] using hx
        exact this.le)⟩
  set v₀ : S → ℝ := E₁.piecewise (fun x => Real.log R - Real.log ‖φ x - z₀‖) fun _ => 0
  have hv₀in : ∀ x ∈ E₁, v₀ x = Real.log R - Real.log ‖φ x - z₀‖ := fun x hx =>
    piecewise_eq_of_mem _ _ _ hx
  have hv₀out : ∀ x, x ∉ E₁ → v₀ x = 0 := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hv₀ : Pf v₀ := by
    have hsrc : E₁ ⊆ φ.source := by
      rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hs hRR'.le hz)
    have hdist : ∀ x ∈ E₁, ‖φ x - z₀‖ ≤ R := by
      rintro _ ⟨z, hz, rfl⟩
      rw [φ.right_inv (hs hRR'.le hz), ← dist_eq_norm]; exact hz
    have hne₀ : ∀ x ∈ E₁, x ≠ p → φ x ≠ z₀ := fun x hx hxp e =>
      hxp (φ.injOn (hsrc hx) (mem_chart_source ℂ p) e)
    have hL := (harmonicInCharts_log_chartAt p z₀)
    have hh : HarmonicInCharts (fun x => Real.log R - Real.log ‖φ x - z₀‖)
        (φ.source ∩ {x | φ x ≠ z₀}) := (harmonicInCharts_const _).sub hL
    have hnn : ∀ x ∈ O, 0 ≤ v₀ x := by
      intro x hx
      by_cases hxE : x ∈ E₁
      · rw [hv₀in x hxE, sub_nonneg]
        exact Real.log_le_log (norm_pos_iff.2 (sub_ne_zero.2 (hne₀ x hxE hx.2))) (hdist x hxE)
      · rw [hv₀out x hxE]
    have hbdy : ∀ x ∈ E₁, x ∉ φ.symm '' ball z₀ R → v₀ x = 0 := by
      rintro _ ⟨z, hz, rfl⟩ hn
      rw [hv₀in _ ⟨z, hz, rfl⟩, φ.right_inv (hs hRR'.le hz)]
      have : ‖z - z₀‖ = R := by
        rw [← dist_eq_norm]
        exact le_antisymm hz (not_lt.1 fun h => hn ⟨z, h, rfl⟩)
      rw [this, sub_self]
    refine ⟨belowHarmonic_of_supported hOne ?_ ?_, ⟨E₁, hE₁c, hE₁U, fun x hx =>
      piecewise_eq_of_notMem _ _ _ hx⟩, Real.log R, ?_⟩
    · intro x hx
      have h1 : ContinuousWithinAt v₀ E₁ x := by
        by_cases hxE : x ∈ E₁
        · exact (hh.continuousAt ⟨hsrc hxE, hne₀ x hxE hx.2⟩).continuousWithinAt.congr
            (fun y hy => piecewise_eq_of_mem _ _ _ hy) (piecewise_eq_of_mem _ _ _ hxE)
        · exact continuousWithinAt_of_notMem_closure (by rwa [hE₁c.isClosed.closure_eq])
      have h2 : ContinuousWithinAt v₀ (φ.symm '' ball z₀ R)ᶜ x := by
        by_cases hxD : x ∈ φ.symm '' ball z₀ R
        · exact continuousWithinAt_of_notMem_closure (by
            rw [hD₁o.isClosed_compl.closure_eq]; exact fun h => h hxD)
        · have e : EqOn v₀ (fun _ => (0 : ℝ)) (φ.symm '' ball z₀ R)ᶜ := fun y hy => by
            by_cases hyE : y ∈ E₁
            · exact hbdy y hyE hy
            · exact piecewise_eq_of_notMem _ _ _ hyE
          exact continuousWithinAt_const.congr e (e hxD)
      refine (h1.union h2).mono fun y _ => ?_
      by_cases hy : y ∈ φ.symm '' ball z₀ R
      · exact Or.inl (image_mono ball_subset_closedBall hy)
      · exact Or.inr hy
    · intro x hx
      by_cases hxD : x ∈ φ.symm '' ball z₀ R
      · refine ⟨fun y => (-1) * (Real.log R - Real.log ‖φ y - z₀‖), ?_, ?_, ?_⟩
        · have hxs : x ∈ φ.source ∩ {x | φ x ≠ z₀} :=
            ⟨hsrc (image_mono ball_subset_closedBall hxD),
              hne₀ x (image_mono ball_subset_closedBall hxD) hx.2⟩
          have ho : IsOpen (φ.source ∩ {x | φ x ≠ z₀}) :=
            φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_compl_singleton
          exact eventually_of_mem (ho.mem_nhds hxs) fun y hy =>
            ((hh.mono (singleton_subset_iff.2 hy)).const_mul (-1))
        · filter_upwards [hD₁o.mem_nhds hxD] with y hy
          rw [hv₀in y (image_mono ball_subset_closedBall hy)]
          linarith
        · simp only [hv₀in x (image_mono ball_subset_closedBall hxD)]
          ring
      · refine ⟨fun _ => 0, Eventually.of_forall fun _ => harmonicInCharts_const 0, ?_, ?_⟩
        · filter_upwards [hOo.mem_nhds hx] with y hy
          linarith [hnn y hy]
        · by_cases hxE : x ∈ E₁
          · simp [hbdy x hxE hxD]
          · simp [hv₀out x hxE]
    · filter_upwards [nhdsWithin_le_nhds (hD₁o.mem_nhds ⟨z₀, mem_ball_self hR, hpp⟩)] with x hx
      rw [hv₀in x (image_mono ball_subset_closedBall hx)]
      linarith
  -- the supremum
  set g := fun x => sSup {t | ∃ v, Pf v ∧ v x = t}
  have hpt : ∀ x ∈ O, ∃ N ∈ 𝓝 x, ∃ M : ℝ, ∀ v, Pf v → ∀ y ∈ N, v y ≤ M := by
    intro x hx
    by_cases hxE : x ∈ E
    · obtain ⟨z, hz, rfl⟩ := hxE
      have hzne : z ≠ z₀ := fun e => hx.2 (by rw [e, hpp]; rfl)
      have hzn : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hzne)
      have hzt : z ∈ φ.target := hs (hrR.le.trans hRR'.le) hz
      refine ⟨φ.symm '' (ball z₀ R \ closedBall z₀ (‖z - z₀‖ / 2)),
        (φ.isOpen_image_symm_of_subset_target (isOpen_ball.sdiff isClosed_closedBall)
          (sdiff_subset.trans (ball_subset_closedBall.trans (hs hRR'.le)))).mem_nhds
          ⟨z, ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) hrR), by
            rw [mem_closedBall, dist_eq_norm]; linarith⟩, rfl⟩,
        M₀ + Real.log R - Real.log (‖z - z₀‖ / 2), fun v hv y hy => ?_⟩
      obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hy
      rw [mem_closedBall, not_le, dist_eq_norm] at hw2
      have hwne : w ≠ z₀ := by rintro rfl; simp at hw2; linarith
      have := (hbound v hv).2 w (ball_subset_closedBall hw1) hwne
      linarith [Real.log_le_log (by positivity) hw2.le]
    · exact ⟨U \ E, (hU.sdiff hEc.isClosed).mem_nhds ⟨hx.1, hxE⟩, M₀,
        fun v hv y hy => (hbound v hv).1 y hy⟩
  have hgH : HarmonicInCharts g O := by
    refine harmonicInCharts_sSup hOo hOne (fun v hv => hv.1) ⟨_, h0⟩ ?_ ?_ hpt
    · rintro u v ⟨h1, ⟨K, hK, hKU, h2⟩, C, h3⟩ ⟨h1', ⟨K', hK', hKU', h2'⟩, C', h3'⟩
      refine ⟨h1.max h1', ⟨K ∪ K', hK.union hK', union_subset hKU hKU', fun x hx => by
        rw [mem_union, not_or] at hx; simp [h2 x hx.1, h2' x hx.2]⟩, max C C', ?_⟩
      filter_upwards [h3, h3'] with x e e'
      rcases max_cases (u x) (v x) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]; exact e.trans (le_max_left _ _)
      · rw [h]; exact e'.trans (le_max_right _ _)
    · rintro v w ⟨h1, ⟨K', hK', hKU', h2⟩, C, h3⟩ hw K hK hKO hwv
      refine ⟨hw, ⟨K' ∪ K, hK'.union hK, union_subset hKU' (hKO.trans sdiff_subset), fun x hx =>
        by rw [mem_union, not_or] at hx; rw [hwv hx.2, h2 x hx.1]⟩, C, ?_⟩
      filter_upwards [h3, nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds
        fun h => (hKO h).2 rfl)] with x e hx
      rwa [hwv hx]
  have hbdd : ∀ x ∈ O, BddAbove {t | ∃ v, Pf v ∧ v x = t} := fun x hx => by
    obtain ⟨N, hN, M, hM⟩ := hpt x hx
    exact ⟨M, by rintro _ ⟨v, hv, rfl⟩; exact hM v hv x (mem_of_mem_nhds hN)⟩
  have hgle : ∀ v, Pf v → ∀ x ∈ O, v x ≤ g x := fun v hv x hx =>
    le_csSup (hbdd x hx) ⟨v, hv, rfl⟩
  have hg0 : ∀ x ∈ O, 0 ≤ g x := fun x hx => hgle _ h0 x hx
  refine ⟨g, hgH, ?_, ?_, ?_, ?_⟩
  · -- positivity
    intro x hx
    by_contra hne
    rw [not_lt] at hne
    set A := {y ∈ O | g y = 0}
    have hAo : IsOpen A := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hloc : IsLocalMax (fun w => (-1) * g w) y := by
        filter_upwards [hOo.mem_nhds hy.1] with w hw
        rw [hy.2]; linarith [hg0 w hw]
      filter_upwards [(hgH.const_mul (-1)).eventuallyEq_of_isLocalMax hy.1 hloc,
        hOo.mem_nhds hy.1] with w e1 e2
      exact ⟨e2, by simp [hy.2] at e1; exact e1⟩
    have hv₀pos : ∀ y ∈ φ.symm '' ball z₀ R, y ≠ p → 0 < g y := by
      rintro _ ⟨z, hz, rfl⟩ hy
      refine lt_of_lt_of_le ?_ (hgle v₀ hv₀ _ ⟨hEU z (closedBall_subset_closedBall hRR'.le
        (ball_subset_closedBall hz)), hy⟩)
      rw [hv₀in _ ⟨z, ball_subset_closedBall hz, rfl⟩,
        φ.right_inv (hs hRR'.le (ball_subset_closedBall hz)), sub_pos, ← dist_eq_norm]
      exact Real.log_lt_log (dist_pos.2 fun e => hy (by rw [e, hpp])) hz
    have hBo : IsOpen ({y ∈ O | g y ≠ 0} ∪ φ.symm '' ball z₀ R) :=
      ((ContinuousOn.isOpen_inter_preimage (fun y hy => (hgH.continuousAt hy).continuousWithinAt)
        hOo isOpen_compl_singleton).union hD₁o)
    obtain ⟨w, -, hwA, hwB⟩ := hUc _ _ hAo hBo (fun y hy => by
        by_cases hyp : y = p
        · exact Or.inr (Or.inr ⟨z₀, mem_ball_self hR, hpp.trans hyp.symm⟩)
        · exact (em (g y = 0)).imp (fun h => ⟨⟨hy, hyp⟩, h⟩) (fun h => Or.inl ⟨⟨hy, hyp⟩, h⟩))
      ⟨x, hx.1, hx, le_antisymm hne (hg0 x hx)⟩
      ⟨p, hp, Or.inr ⟨z₀, mem_ball_self hR, hpp⟩⟩
    rcases hwB with h | h
    · exact h.2 hwA.2
    · exact (hv₀pos w h hwA.1.2).ne' hwA.2
  · -- the pole
    have hrt : closedBall z₀ r ⊆ φ.target := hs (hrR.le.trans hRR'.le)
    set d := fun z => g (φ.symm z) + Real.log ‖z - z₀‖
    have hzO : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → φ.symm z ∈ O := fun z hz hne =>
      ⟨hEU z (closedBall_subset_closedBall (hrR.le.trans hRR'.le) hz),
        fun e => hne (hinj z (closedBall_subset_closedBall (hrR.le.trans hRR'.le) hz) e)⟩
    have hd : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → HarmonicAt d z := fun z hz hne =>
      (hgH.harmonicAt p (hrt hz) (hzO z hz hne)).add
        ((show AnalyticAt ℂ (fun w : ℂ => w - z₀) z by fun_prop).harmonicAt_log_norm
          (sub_ne_zero.2 hne))
    have hdB : ∀ z ∈ closedBall z₀ r, z ≠ z₀ → |d z| ≤ |M₀ + Real.log R| + |Real.log R| := by
      intro z hz hne
      have hzR : z ∈ closedBall z₀ R := closedBall_subset_closedBall hrR.le hz
      have h1 : g (φ.symm z) ≤ M₀ + Real.log R - Real.log ‖z - z₀‖ :=
        csSup_le ⟨0, _, h0, rfl⟩ (by
          rintro _ ⟨v, hv, rfl⟩; exact (hbound v hv).2 z hzR hne)
      have h2 := hgle v₀ hv₀ _ (hzO z hz hne)
      rw [hv₀in _ ⟨z, hzR, rfl⟩, φ.right_inv (hs hRR'.le hzR)] at h2
      simp only [d, abs_le]
      constructor <;> linarith [le_abs_self (M₀ + Real.log R), neg_abs_le (M₀ + Real.log R),
        le_abs_self (Real.log R), neg_abs_le (Real.log R)]
    obtain ⟨h, hh, he⟩ := exists_harmonicAt_of_bounded hr hd hdB
    exact ⟨h, hh, he.mono fun z hz => by simp only [d] at hz; linarith⟩
  · -- the boundary
    intro ζ hζ
    obtain ⟨b, hbc, hbp, hbs, hbt⟩ := hbar ζ hζ
    obtain ⟨y₁, hy₁, hmin⟩ := hE₁c.exists_isMinOn ⟨p, z₀, mem_closedBall_self hR.le, hpp⟩
      (hbc.mono hE₁U)
    have hm : 0 < b y₁ := hbp y₁ (hE₁U hy₁)
    have hM₀ : 0 ≤ M₀ := div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))
      (sub_nonneg.2 hθ.le)
    have hgb : ∀ x ∈ U \ E₁, g x ≤ M₀ * (b y₁)⁻¹ * b x := by
      intro x hx
      refine csSup_le ⟨0, _, h0, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨K, hK, hKU, hv0⟩ := hv.2.1
      refine le_of_compactSupport hU hUne' hE₁c.isClosed isClosed_singleton
        (singleton_subset_iff.2 ((interior_mono (image_mono (closedBall_subset_closedBall hrR.le)))
          hpE)) hv.1 hK hKU hv0
        (fun z hz => (hbs.const_mul (mul_nonneg hM₀ (inv_nonneg.2 hm.le))) z hz.1)
        (continuousOn_const.mul hbc) (fun z hz => by have := hbp z hz; positivity)
        (fun z hzU hz => ?_) x hx
      have hzE : z ∈ E₁ := hE₁c.isClosed.frontier_subset hz
      refine ((hbound v hv).1 z ⟨hzU, fun h => hz.2 (hEi h)⟩).trans ?_
      rw [mul_assoc, ← div_eq_inv_mul]
      exact le_mul_of_one_le_right hM₀ (by rw [le_div_iff₀ hm, one_mul]; exact hmin hzE)
    have hev : ∀ᶠ x in 𝓝[U] ζ, x ∈ U \ E₁ ∧ x ≠ p := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (hE₁c.isClosed.isOpen_compl.mem_nhds fun h => (hU.frontier_eq ▸ hζ).2 (hE₁U h))]
        with x h1 h2
      exact ⟨⟨h1, h2⟩, fun e => h2 ⟨z₀, mem_closedBall_self hR.le, hpp.trans e.symm⟩⟩
    have hlim := hbt.const_mul (M₀ * (b y₁)⁻¹)
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hev.mono fun x hx => hg0 x ⟨hx.1.1, hx.2⟩) (hev.mono fun x hx => hgb x hx.1)
  · -- minimality
    intro G hG hG0 hG1 x hxU hGx
    have hxp : x ≠ p := fun e => hGx (e ▸ hG0)
    refine csSup_le ⟨0, _, h0, rfl⟩ ?_
    rintro _ ⟨v, ⟨hv, ⟨K, hK, hKU, hv0⟩, C, hC⟩, rfl⟩
    have hlogneg : ∀ y ∈ U, G y ≠ 0 → Real.log ‖G y‖ < 0 := fun y hy hne =>
      Real.log_neg (norm_pos_iff.2 hne) (hG1 y hy)
    have key : ∀ n : ℕ, v x ≤ (1 + 1 / ((n : ℝ) + 1)) * (-Real.log ‖G x‖) := by
      intro n
      set ε := 1 / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      set f := fun y => v y + (1 + ε) * Real.log ‖G y‖ with hf
      set W := {y ∈ O | G y ≠ 0} with hW
      have hGc : ContinuousOn G U := hG.continuousOn
      have hWo : IsOpen W :=
        (hGc.mono sdiff_subset).isOpen_inter_preimage hOo isOpen_compl_singleton
      have hlogh : HarmonicInCharts (fun y => (-(1 + ε)) * Real.log ‖G y‖) W :=
        ((harmonicInCharts_log_norm (hG.mono fun y hy => hy.1.1) hWo fun y hy => hy.2).const_mul _)
      have hfc : ContinuousOn f W := fun y hy => by
        have h1 : ContinuousWithinAt v W y := (hv.1.mono fun _ h => h.1) y hy
        have h2 : ContinuousWithinAt (fun y => (-(1 + ε)) * Real.log ‖G y‖) W y :=
          (hlogh.continuousAt hy).continuousWithinAt
        exact (h1.sub h2).congr (fun z _ => by simp only [hf, Pi.sub_apply]; ring)
          (by simp only [hf, Pi.sub_apply]; ring)
      set V := {y ∈ W | 0 < f y} with hV
      have hVo : IsOpen V := hfc.isOpen_inter_preimage hWo isOpen_Ioi
      have hVK : V ⊆ K := by
        rintro y ⟨⟨hyO, hyG⟩, hfy⟩
        by_contra hyK
        rw [hf] at hfy
        simp only [hv0 y hyK, zero_add] at hfy
        nlinarith [hlogneg y hyO.1 hyG]
      -- the closure stays off the pole and the zeros
      have hcl : closure V ⊆ W := by
        intro y hy
        have hyU : y ∈ U := hKU (closure_minimal hVK hK.isClosed hy)
        by_contra hyW
        have hev : ∀ᶠ w in 𝓝[≠] y, w ∈ W → f w ≤ 0 := by
          by_cases hyp : y = p
          · rw [hyp]
            have hA : AnalyticAt ℂ (fun z => G (φ.symm z)) z₀ :=
              analyticAt_comp_chartAt_symm hG hU p (mem_chart_target ℂ p) (by rw [hpp]; exact hp)
            have hO' : (fun z => G (φ.symm z)) =O[𝓝 z₀] fun z => z - z₀ := by
              simpa [hpp, hG0] using hA.differentiableAt.isBigO_sub
            obtain ⟨C', hC'0, hC'⟩ := hO'.exists_pos
            have hφc := φ.continuousAt (mem_chart_source ℂ p)
            have h1 : Tendsto (fun w => ‖φ w - z₀‖) (𝓝[≠] p) (𝓝[>] 0) := by
              refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
              · have : ContinuousAt (fun w => ‖φ w - z₀‖) p := (hφc.sub continuousAt_const).norm
                simpa [z₀] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
              · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
                  (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with w hw hws
                exact norm_pos_iff.2
                  (sub_ne_zero.2 fun e => hw (φ.injOn hws (mem_chart_source ℂ p) e))
            filter_upwards [hC, nhdsWithin_le_nhds (φ.open_source.mem_nhds (mem_chart_source ℂ p)),
              nhdsWithin_le_nhds (hφc.eventually hC'.bound),
              h1.eventually self_mem_nhdsWithin, (Real.tendsto_log_nhdsGT_zero.comp h1).eventually
                (eventually_le_atBot ((-C - (1 + ε) * Real.log C') / ε))] with w e1 e2 e3 e4 e5 hwW
            rw [φ.left_inv e2] at e3
            have hpos : 0 < ‖G w‖ := norm_pos_iff.2 hwW.2
            have h6 := Real.log_le_log hpos e3
            rw [Real.log_mul hC'0.ne' (ne_of_gt e4)] at h6
            simp only [Function.comp_apply] at e5
            rw [le_div_iff₀ hε] at e5
            simp only [hf]
            nlinarith
          · have hyG : G y = 0 := by
              by_contra h; exact hyW ⟨⟨hyU, hyp⟩, h⟩
            have hvc : ContinuousAt v y := hv.1.continuousAt (hOo.mem_nhds ⟨hyU, hyp⟩)
            have hb : ∀ᶠ w in 𝓝 y, v w ≤ v y + 1 :=
              hvc.eventually (eventually_le_nhds (by linarith))
            have hGy : ∀ᶠ w in 𝓝 y, ‖G w‖ < Real.exp (-(|v y| + 1)) := by
              have := ((hGc.continuousAt (hU.mem_nhds hyU)).norm)
              exact this.eventually (eventually_lt_nhds (by simp only [hyG, norm_zero]; positivity))
            filter_upwards [nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hGy] with w e1 e2 hwW
            have h6 := Real.log_lt_log (norm_pos_iff.2 hwW.2) e2
            rw [Real.log_exp] at h6
            simp only [hf]
            nlinarith [le_abs_self (v y), abs_nonneg (v y)]
        rw [mem_closure_iff_nhds] at hy
        obtain ⟨N, hN, hNo, hyN⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
        obtain ⟨w, hwN, hwV⟩ := hy N (hNo.mem_nhds hyN)
        exact absurd (hN w hwN (fun e => hyW (e ▸ hwV.1)) hwV.1) (not_le.2 hwV.2)
      by_contra hlt
      rw [not_le] at hlt
      have hxV : x ∈ V := ⟨⟨⟨hxU, hxp⟩, hGx⟩, by simp only [hf]; linarith⟩
      have := hv.2 V _ hVo (hK.of_isClosed_subset isClosed_closure
          (closure_minimal hVK hK.isClosed)) (hcl.trans fun _ h => h.1)
        (fun z hz => (hlogh.continuousAt (hcl hz)).continuousWithinAt) (hlogh.mono fun _ h => h.1)
        (fun z hz => by
          rw [hVo.frontier_eq] at hz
          have : ¬ 0 < f z := fun h => hz.2 ⟨hcl hz.1, h⟩
          simp only [hf] at this
          linarith) x hxV
      linarith
    have hlim := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const
      (-Real.log ‖G x‖)
    rw [add_zero, one_mul] at hlim
    exact ge_of_tendsto' hlim key

end FloerAnalysis
