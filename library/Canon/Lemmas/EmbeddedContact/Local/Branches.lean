/-
The branches of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.EndEstimate
import Canon.Lemmas.EmbeddedContact.Local.Coordinates
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Repeats
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The branches of holomorphic curves

Near a point a holomorphic curve in the symplectisation is an isolated critical point or an
immersion.  Two curves through one point of the symplectisation either meet only there or coincide
near it.

## Main results

* `EmbeddedContact.Parametrisation.isCompact_height`: curves are proper.
* `EmbeddedContact.Parametrisation.IsTamedCurve.eventually_curveDeriv_ne_zero`: critical points are
  isolated.
* `EmbeddedContact.Parametrisation.IsTamedCurve.eventually_map_ne`: fibres are discrete.
* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_factor`: two branches through one point.
-/

open Filter Manifold3 Set Topology HolomorphicCurve FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Parametrisation

/-- A property that holds near each point of a connected set or fails near it except there, holds on
the set or has only isolated points. -/
theorem forall_or_forall_eventually {X : Type*} [TopologicalSpace X] [∀ z : X, (𝓝[≠] z).NeBot]
    {A : Set X} (hA : IsPreconnected A) {P : X → Prop}
    (h : ∀ z ∈ A, (∀ᶠ y in 𝓝 z, P y) ∨ ∀ᶠ y in 𝓝[≠] z, ¬P y) :
    (∀ z ∈ A, P z) ∨ ∀ z ∈ A, ∀ᶠ y in 𝓝[≠] z, ¬P y := by
  refine or_iff_not_imp_right.2 fun h0 => ?_
  push Not at h0
  obtain ⟨z₀, hz₀, h0⟩ := h0
  have h1 : A ⊆ {z | ∀ᶠ y in 𝓝 z, P y} := by
    refine hA.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z₀, hz₀, (h z₀ hz₀).resolve_right h0⟩ fun y hy => (h y hy.2).resolve_right fun h2 => ?_
    obtain ⟨w, hw, h3⟩ := (mem_closure_iff_frequently.1 hy.1).and_eventually
      (eventually_nhdsWithin_iff.1 h2).eventually_nhds |>.exists
    have h4 : ∀ᶠ w' in 𝓝 w, w' = y := (hw.and h3).mono fun w' h => not_not.1 fun h5 => h.2 h5 h.1
    obtain ⟨w', h5, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds h4).and
      (self_mem_nhdsWithin (a := w) (s := {w}ᶜ))).exists
    exact h6 (h5.trans h4.self_of_nhds.symm)
  exact fun z hz => (h1 hz).self_of_nhds

section Charts

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- What holds near the image of a point in its chart holds near the point. -/
theorem eventually_of_chartAt {z : D} {P : D → Prop}
    (h : ∀ᶠ ζ in 𝓝 (chartAt ℂ z z), P ((chartAt ℂ z).symm ζ)) : ∀ᶠ y in 𝓝 z, P y := by
  filter_upwards [((chartAt ℂ z).continuousAt (mem_chart_source ℂ z)).eventually h,
    (chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z)] with y hy hy'
  rwa [(chartAt ℂ z).left_inv hy'] at hy

theorem tendsto_nhdsNE {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ e.source) :
    Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(e.continuousAt hx).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx)]
    with y hy hy'
  exact fun h => hy (e.injOn hy' hx h)

/-- A surface has no isolated points. -/
theorem neBot_nhdsNE (z : D) : (𝓝[≠] z).NeBot := by
  have h := tendsto_nhdsNE (chartAt ℂ z).symm (mem_chart_target ℂ z)
  rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at h
  exact h.neBot

/-- What holds near the image of a point in its chart, except there, holds near the point. -/
theorem eventually_nhdsNE_of_chartAt {z : D} {P : D → Prop}
    (h : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ z z), P ((chartAt ℂ z).symm ζ)) : ∀ᶠ y in 𝓝[≠] z, P y := by
  filter_upwards [(tendsto_nhdsNE _ (mem_chart_source ℂ z)).eventually h, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ z).open_source.mem_nhds (mem_chart_source ℂ z))] with y hy hy'
  rwa [(chartAt ℂ z).left_inv hy'] at hy

end Charts

/-- Punctures do not separate a surface. -/
theorem isPreconnected_interior {M : Type*} (u : Parametrisation M) [T2Space u.Domain]
    [ConnectedSpace u.Domain] : IsPreconnected u.interior := by
  rw [interior, compl_eq_univ_sdiff]
  exact SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ
    u.punctures.finite_toSet

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {u u' : Parametrisation M}

private theorem chartStructure_apply_extChartAt {x₀ x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  have h1 : lineChange x₀ x x (lineChange x x₀ x w) = w :=
    Prod.ext rfl ((tangentCoordChange_comp
      ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source x)))
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v)) h1

private theorem chartStructure_apply_apply (hX : IsInvariantStructure X) {x₀ : M} {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × Space) :
    chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x = y :=
    ⟨_, (extChartAt (𝓡 3) x₀).map_target hy, (extChartAt (𝓡 3) x₀).right_inv hy⟩
  have h1 : lineChange x x₀ x (lineChange x₀ x x w) = w :=
    Prod.ext rfl ((tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx))
  rw [← h1, chartStructure_apply_extChartAt hx, chartStructure_apply_extChartAt hx,
    hX.apply_apply, map_neg]

/-- **A curve is proper** over the bounded heights. -/
theorem isCompact_height [CompactSpace u.Domain] [T2Space u.Domain]
    (hu : ContinuousOn u.map u.interior) (he : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m)
    (R : ℝ) : IsCompact {z ∈ u.interior | |(u.map z).1| ≤ R} := by
  refine (isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun z hz => ?_)).isCompact
  by_cases hzi : z ∈ u.interior
  · have h1 : R < |(u.map z).1| := not_le.1 fun h => hz ⟨hzi, h⟩
    have h2 : ContinuousAt (fun z => |(u.map z).1|) z :=
      (hu.continuousAt (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hzi)).fst.abs
    exact (h2.eventually_const_lt h1).mono fun y hy hy' => hy'.2.not_gt hy
  · obtain ⟨σ, C, m, h1⟩ := he z (not_not.1 hzi)
    filter_upwards [h1.eventually_height R] with y hy hy'
    refine hy'.2.not_gt ((hy fun h => hzi (h ▸ hy'.1)).trans_le ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using le_abs_self _
    · simpa using neg_le_abs _

namespace IsCurve

theorem isOpen_interior (hu : u.IsCurve α J) : IsOpen u.interior :=
  have := hu.2.1
  u.punctures.finite_toSet.isClosed.isOpen_compl

theorem isOpen_chartDomain (hu : u.IsCurve α J) (z₀ : u.Domain) (x₀ : M) :
    IsOpen (u.chartDomain z₀ x₀) :=
  have := hu.2.1
  Parametrisation.isOpen_chartDomain hu.2.2.2.2.1.continuousOn z₀ x₀

theorem isHolomorphicOn (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (z₀ : u.Domain) (x₀ : M) :
    IsHolomorphicOn (fun p => structureInChart α J x₀ p.2) (u.inCharts z₀ x₀)
      (u.chartDomain z₀ x₀) :=
  have := hu.2.1
  have := hu.2.2.2.1
  isHolomorphicOn_inCharts hu.2.2.2.2.1 (fun z hz h => (complexStructure_curveDeriv
    (isStableStructure_of_isContactForm hα hJ) (hu.2.2.2.2.2.1 z hz) h).symm) z₀ x₀

/-- The critical points in charts. -/
theorem fderiv_inCharts_eq_zero_iff (hu : u.IsCurve α J) {z₀ : u.Domain} {x₀ : M} {ζ : ℂ}
    (hζ : ζ ∈ u.chartDomain z₀ x₀) :
    fderiv ℝ (u.inCharts z₀ x₀) ζ = 0 ↔ curveDeriv u ((chartAt ℂ z₀).symm ζ) = 0 :=
  have := hu.2.1
  have := hu.2.2.2.1
  Parametrisation.fderiv_inCharts_eq_zero_iff hu.2.2.2.2.1 hζ

end IsCurve

namespace IsTamedCurve

section

variable (hu : u.IsTamedCurve α X)
include hu

theorem isOpen_interior : IsOpen u.interior :=
  have := hu.2.1
  u.punctures.finite_toSet.isClosed.isOpen_compl

theorem isPreconnected_interior : IsPreconnected u.interior :=
  have := hu.2.1
  have := hu.2.2.1
  u.isPreconnected_interior

theorem isOpen_chartDomain (z₀ : u.Domain) (x₀ : M) : IsOpen (u.chartDomain z₀ x₀) :=
  have := hu.2.1
  Parametrisation.isOpen_chartDomain hu.2.2.2.2.1.continuousOn z₀ x₀

theorem isHolomorphicOn (z₀ : u.Domain) (x₀ : M) :
    IsHolomorphicOn (fun p => chartStructure X x₀ p.2) (u.inCharts z₀ x₀) (u.chartDomain z₀ x₀) :=
  have := hu.2.1
  have := hu.2.2.2.1
  isHolomorphicOn_inCharts hu.2.2.2.2.1 hu.2.2.2.2.2.1 z₀ x₀

/-- The critical points in charts. -/
theorem fderiv_inCharts_eq_zero_iff {z₀ : u.Domain} {x₀ : M} {ζ : ℂ}
    (hζ : ζ ∈ u.chartDomain z₀ x₀) :
    fderiv ℝ (u.inCharts z₀ x₀) ζ = 0 ↔ curveDeriv u ((chartAt ℂ z₀).symm ζ) = 0 :=
  have := hu.2.1
  have := hu.2.2.2.1
  Parametrisation.fderiv_inCharts_eq_zero_iff hu.2.2.2.2.1 hζ

theorem isCompact_height (R : ℝ) : IsCompact {z ∈ u.interior | |(u.map z).1| ≤ R} :=
  have := hu.1
  have := hu.2.1
  Parametrisation.isCompact_height hu.2.2.2.2.1.continuousOn hu.2.2.2.2.2.2.1 R

end

variable (hX : IsInvariantStructure X) (hu : u.IsTamedCurve α X)
include hX hu

/-- The critical points near a point. -/
private theorem eventually_curveDeriv_eq_zero_or_ne {z : u.Domain} (hz : z ∈ u.interior) :
    (∀ᶠ y in 𝓝 z, curveDeriv u y = 0) ∨ ∀ᶠ y in 𝓝[≠] z, curveDeriv u y ≠ 0 := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (hu.isOpen_chartDomain z _) _ (mem_chartDomain hz)
  have ha := Metric.ball_mem_nhds (chartAt ℂ z z) hr
  refine (((hu.isHolomorphicOn z _).mono hB).forall_fderiv_eq_zero_or
    ((hX.contDiffOn _).comp contDiffOn_snd fun _ hp => hp.2)
    (fun _ hp => chartStructure_apply_apply hX hp.2) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected ((mapsTo_inCharts z _).mono_left hB)).imp (fun h => ?_)
    fun h => ?_
  · exact eventually_of_chartAt (mem_of_superset ha fun ζ hζ =>
      (hu.fderiv_inCharts_eq_zero_iff (hB hζ)).1 (h ζ hζ))
  · refine eventually_nhdsNE_of_chartAt ?_
    filter_upwards [h _ (mem_of_mem_nhds ha), mem_nhdsWithin_of_mem_nhds ha] with ζ h1 h2
    exact (hu.fderiv_inCharts_eq_zero_iff (hB h2)).not.1 h1

/-- **The critical points of a curve are isolated.** -/
theorem eventually_curveDeriv_ne_zero {z : u.Domain} (hz : z ∈ u.interior) :
    ∀ᶠ y in 𝓝[≠] z, curveDeriv u y ≠ 0 := by
  have := neBot_nhdsNE (D := u.Domain)
  refine (forall_or_forall_eventually hu.isPreconnected_interior fun y hy =>
    hu.eventually_curveDeriv_eq_zero_or_ne hX hy).resolve_left (fun h => ?_) z hz
  obtain ⟨z₁, hz₁, -, h1⟩ := hu.2.2.2.2.2.2.2
  exact h1 (h z₁ hz₁)

/-- **The fibres of a curve are discrete.** -/
theorem eventually_map_ne {z : u.Domain} (hz : z ∈ u.interior) :
    ∀ᶠ y in 𝓝[≠] z, u.map y ≠ u.map z := by
  have hf := hu.isHolomorphicOn z (u.map z).2
  have hU := hu.isOpen_chartDomain z (u.map z).2
  have ha := mem_chartDomain hz
  let c := u.inCharts z (u.map z).2 (chartAt ℂ z z)
  have hK := (hX.contDiffOn _).comp hf.1.snd
    fun ζ hζ => (mapsTo_inCharts z _ hζ).2
  rcases eventually_eq_zero_or_ne hU (hK.of_le (by simp))
    (fun ζ hζ => chartStructure_apply_apply hX (mapsTo_inCharts z _ hζ).2)
    ((hf.1.sub (contDiffOn_const (c := c))).of_le (by simp)) (C := 0) (fun ζ hζ => by
      rw [fderiv_sub_const, Function.comp_apply, hf.2 ζ hζ, norm_zero, zero_mul]) ha with h | h
  · have := neBot_nhdsNE z
    have h1 : ∀ᶠ y in 𝓝 z, curveDeriv u y = 0 := by
      refine eventually_of_chartAt ?_
      filter_upwards [h.eventually_nhds, hU.mem_nhds ha] with ζ h1 h2
      have h3 : u.inCharts z (u.map z).2 =ᶠ[𝓝 ζ] fun _ => c := h1.mono fun _ => sub_eq_zero.1
      exact (hu.fderiv_inCharts_eq_zero_iff h2).1 (by rw [h3.fderiv_eq, fderiv_const_apply])
    obtain ⟨y, h2, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds h1).and
      (hu.eventually_curveDeriv_ne_zero hX hz)).exists
    exact absurd h2 h3
  · refine eventually_nhdsNE_of_chartAt (h.mono fun ζ h1 h2 => h1 (sub_eq_zero.2 ?_))
    refine inCharts_congr (h2.trans ?_)
    rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]

/-- A curve is injective near an immersed point. -/
theorem exists_injOn {z : u.Domain} (hz : z ∈ u.interior) (h : curveDeriv u z ≠ 0) :
    ∃ U ∈ 𝓝 z, InjOn u.map U := by
  have ha := mem_chartDomain hz
  have hz' := mem_chart_source ℂ z
  obtain ⟨V, hV, hi⟩ := (hu.isHolomorphicOn z _).exists_nhds_injOn
    (hu.isOpen_chartDomain z _) ha
    (chartStructure_apply_apply hX (mapsTo_inCharts z _ ha).2)
    ((hu.fderiv_inCharts_eq_zero_iff ha).not.2 (by rwa [(chartAt ℂ z).left_inv hz']))
  refine ⟨(chartAt ℂ z).source ∩ chartAt ℂ z ⁻¹' V,
    inter_mem ((chartAt ℂ z).open_source.mem_nhds hz') ((chartAt ℂ z).continuousAt hz' hV),
    fun y hy y' hy' hyy => (chartAt ℂ z).injOn hy.1 hy'.1 (hi hy.2 hy'.2 (inCharts_congr ?_))⟩
  rwa [(chartAt ℂ z).left_inv hy.1, (chartAt ℂ z).left_inv hy'.1]

/-- **Two branches through one point**, the second one immersed, have no other common points near
it, or the first one is a holomorphic reparametrisation of the second. -/
theorem exists_factor (hu' : u'.IsTamedCurve α X) {z : u.Domain} {z' : u'.Domain}
    (hz : z ∈ u.interior) (hz' : z' ∈ u'.interior) (h : u.map z = u'.map z')
    (hd : curveDeriv u' z' ≠ 0) :
    (∃ N ∈ 𝓝 z, ∃ N' ∈ 𝓝 z', ∀ y ∈ N, ∀ y' ∈ N', u.map y = u'.map y' → y = z) ∨
      ∃ ψ : u.Domain → u'.Domain, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ z ∧ ψ z = z' ∧
        ∀ᶠ y in 𝓝 z, u.map y = u'.map (ψ y) := by
  have ha := mem_chartDomain hz
  have hb := mem_chartDomain hz'
  have hzs := mem_chart_source ℂ z
  have hzs' := mem_chart_source ℂ z'
  rw [← h] at hb
  have hab : u.inCharts z (u.map z).2 (chartAt ℂ z z) =
      u'.inCharts z' (u.map z).2 (chartAt ℂ z' z') := inCharts_congr (by
    rwa [(chartAt ℂ z).left_inv hzs, (chartAt ℂ z').left_inv hzs'])
  rcases eventually_ne_or_exists_factor
    (isOpen_univ.prod (isOpen_extChartAt_target (u.map z).2))
    ((hX.contDiffOn _).comp contDiffOn_snd fun _ hp => hp.2)
    (fun _ hp => chartStructure_apply_apply hX hp.2)
    (hu.isOpen_chartDomain z _) (hu'.isOpen_chartDomain z' _) (hu.isHolomorphicOn z _)
    (hu'.isHolomorphicOn z' _) ha hb hab (mapsTo_inCharts z _ ha)
    ((hu'.fderiv_inCharts_eq_zero_iff hb).not.2 (by rwa [(chartAt ℂ z').left_inv hzs']))
    with ⟨N, hN, N', hN', h1⟩ | ⟨ψ, hψ, hψa, h1⟩
  · refine Or.inl ⟨(chartAt ℂ z).source ∩ chartAt ℂ z ⁻¹' N,
      inter_mem ((chartAt ℂ z).open_source.mem_nhds hzs) ((chartAt ℂ z).continuousAt hzs hN),
      (chartAt ℂ z').source ∩ chartAt ℂ z' ⁻¹' N',
      inter_mem ((chartAt ℂ z').open_source.mem_nhds hzs') ((chartAt ℂ z').continuousAt hzs' hN'),
      fun y hy y' hy' hyy => (chartAt ℂ z).injOn hy.1 hzs (h1 _ hy.2 _ hy'.2 (inCharts_congr ?_))⟩
    rwa [(chartAt ℂ z).left_inv hy.1, (chartAt ℂ z').left_inv hy'.1]
  · have := hu.2.2.2.1
    have := hu'.2.2.2.1
    have hψz : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun y => (chartAt ℂ z').symm (ψ (chartAt ℂ z y))) z :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ)) (x := z')).contMDiffAt
        ((chartAt ℂ z').open_target.mem_nhds (hψa ▸ hb.1))).comp z
        (hψ.contDiffAt.contMDiffAt.comp z
          ((contMDiffOn_chart (I := 𝓘(ℂ))).contMDiffAt ((chartAt ℂ z).open_source.mem_nhds hzs)))
    refine Or.inr ⟨_, hψz, by rw [hψa, (chartAt ℂ z').left_inv hzs'], ?_⟩
    refine eventually_of_chartAt ?_
    filter_upwards [h1, (hu.isOpen_chartDomain z _).mem_nhds ha, hψ.continuousAt.eventually_mem
      ((hu'.isOpen_chartDomain z' _).mem_nhds (hψa ▸ hb))] with ζ h2 h3 h4
    rw [(chartAt ℂ z).right_inv h3.1]
    exact Prod.ext (Prod.ext_iff.1 h2).1
      ((extChartAt (𝓡 3) _).injOn h3.2.2 h4.2.2 (Prod.ext_iff.1 h2).2)

end IsTamedCurve

/-! ### Curves for the structure of a symplectisation -/

namespace IsCurve

theorem isPreconnected_interior (hu : u.IsCurve α J) : IsPreconnected u.interior :=
  have := hu.2.1
  have := hu.2.2.1
  u.isPreconnected_interior

theorem isCompact_height (hu : u.IsCurve α J) (R : ℝ) :
    IsCompact {z ∈ u.interior | |(u.map z).1| ≤ R} :=
  have := hu.1
  have := hu.2.1
  Parametrisation.isCompact_height hu.2.2.2.2.1.continuousOn hu.2.2.2.2.2.2.1 R

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
include hα hJ hu

theorem isTamedCurve : u.IsTamedCurve α (complexStructure α J) :=
  (isStableStructure_of_isContactForm hα hJ).isTamedCurve_iff.2 hu

theorem eventually_curveDeriv_ne_zero {z : u.Domain} (hz : z ∈ u.interior) :
    ∀ᶠ y in 𝓝[≠] z, curveDeriv u y ≠ 0 :=
  (hu.isTamedCurve hα hJ).eventually_curveDeriv_ne_zero
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure hz

theorem eventually_map_ne {z : u.Domain} (hz : z ∈ u.interior) :
    ∀ᶠ y in 𝓝[≠] z, u.map y ≠ u.map z :=
  (hu.isTamedCurve hα hJ).eventually_map_ne
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure hz

theorem exists_injOn {z : u.Domain} (hz : z ∈ u.interior) (h : curveDeriv u z ≠ 0) :
    ∃ U ∈ 𝓝 z, InjOn u.map U :=
  (hu.isTamedCurve hα hJ).exists_injOn
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure hz h

theorem exists_factor (hu' : u'.IsCurve α J) {z : u.Domain} {z' : u'.Domain}
    (hz : z ∈ u.interior) (hz' : z' ∈ u'.interior) (h : u.map z = u'.map z')
    (hd : curveDeriv u' z' ≠ 0) :
    (∃ N ∈ 𝓝 z, ∃ N' ∈ 𝓝 z', ∀ y ∈ N, ∀ y' ∈ N', u.map y = u'.map y' → y = z) ∨
      ∃ ψ : u.Domain → u'.Domain, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω ψ z ∧ ψ z = z' ∧
        ∀ᶠ y in 𝓝 z, u.map y = u'.map (ψ y) :=
  (hu.isTamedCurve hα hJ).exists_factor
    (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure (hu'.isTamedCurve hα hJ)
    hz hz' h hd

end IsCurve

end EmbeddedContact.Parametrisation
