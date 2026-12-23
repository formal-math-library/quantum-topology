/-
The local behaviour of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.CurveChart
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Repeats
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints

/-!
# Local behaviour of curves

The critical points of a curve in the symplectisation of a closed contact manifold are isolated and
its fibres are discrete.  Two curves through one point, one of them immersed, have no other common
points nearby or the other one is a holomorphic reparametrisation of it.

## Main results

* `EmbeddedContact.eventually_curveDeriv_ne_zero`: critical points are isolated.
* `EmbeddedContact.eventually_map_ne`: fibres are discrete.
* `EmbeddedContact.exists_factor`: common points of two curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter FarFloer.Taubes HolomorphicCurve

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {a : u.Domain} {b : v.Domain}

/-- A point of a surface is not isolated. -/
theorem neBot_nhdsNE {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (a : D) :
    NeBot (𝓝[≠] a) := by
  refine neBot_iff.2 fun hbot => ?_
  have ho := (chartAt ℂ a).isOpen_image_of_subset_source
    (isOpen_singleton_iff_punctured_nhds a |>.2 hbot)
    (singleton_subset_iff.2 (mem_chart_source ℂ a))
  rw [image_singleton] at ho
  exact not_isOpen_singleton _ ho

/-- A chart maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_chart_punctured {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (a : D) :
    Tendsto (chartAt ℂ a) (𝓝[≠] a) (𝓝[≠] (chartAt ℂ a a)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨((chartAt ℂ a).continuousAt
    (mem_chart_source ℂ a)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((chartAt ℂ a).open_source.mem_nhds (mem_chart_source ℂ a))] with z hz hzs h
  exact hz ((chartAt ℂ a).injOn hzs (mem_chart_source ℂ a) h)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The centre of the chart is a coordinate for which the charts can be used. -/
theorem mem_readingSet (ha : a ∈ u.interior) {x₀ : M}
    (hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source) : chartAt ℂ a a ∈ readingSet u x₀ a := by
  refine ⟨mem_chart_target ℂ a, ?_⟩
  rw [mem_preimage, (chartAt ℂ a).left_inv (mem_chart_source ℂ a)]
  exact ⟨ha, hx⟩

/-- The curve in the charts at the coordinate of a point near the centre. -/
theorem eventually_reading (hu : u.IsCurve α J) (ha : a ∈ u.interior) {x₀ : M}
    (hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source) : ∀ᶠ z in 𝓝 a,
      chartAt ℂ a z ∈ readingSet u x₀ a ∧ (chartAt ℂ a).symm (chartAt ℂ a z) = z := by
  filter_upwards [((chartAt ℂ a).continuousAt (mem_chart_source ℂ a)).preimage_mem_nhds
    ((isOpen_readingSet hu x₀ a).mem_nhds (mem_readingSet ha hx)),
    (chartAt ℂ a).open_source.mem_nhds (mem_chart_source ℂ a)] with z hz hzs
  exact ⟨hz, (chartAt ℂ a).left_inv hzs⟩

/-- The structure in the chart at `x₀`, on the coordinates of the symplectisation. -/
theorem contDiffOn_structureInChart_snd [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun e : ℝ × EuclideanSpace ℝ (Fin 3) => structureInChart α J x₀ e.2)
      (Prod.snd ⁻¹' (extChartAt (𝓡 3) x₀).target) :=
  (contDiffOn_structureInChart_of_compactSpace hα hJ x₀).comp contDiffOn_snd fun _ h => h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of the curve in the charts. -/
theorem mapsTo_reading (x₀ : M) (z₀ : u.Domain) : MapsTo (reading u x₀ z₀) (readingSet u x₀ z₀)
    (Prod.snd ⁻¹' (extChartAt (𝓡 3) x₀).target) := fun _ hζ =>
  (extChartAt (𝓡 3) x₀).map_source hζ.2.2

/-- Near a point a curve is constant or its critical points are isolated. -/
theorem eventually_curveDeriv_eq_zero_or_ne [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (ha : a ∈ u.interior) :
    (∀ᶠ z in 𝓝 a, curveDeriv u z = 0) ∨ ∀ᶠ z in 𝓝[≠] a, curveDeriv u z ≠ 0 := by
  set x₀ := (u.map a).2
  have hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source _
  have hW := isOpen_readingSet hu x₀ a
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW _ (mem_readingSet ha hx)
  have h1 := ((isHolomorphicOn_reading hα hJ hu x₀ a).mono hball).forall_fderiv_eq_zero_or
    (contDiffOn_structureInChart_snd hα hJ x₀) (fun e he => structureInChart_sq hα hJ he)
    Metric.isOpen_ball (convex_ball _ _).isPreconnected ((mapsTo_reading x₀ a).mono_left hball)
  have h2 := eventually_reading hu ha hx
  refine h1.imp (fun h => ?_) fun h => ?_
  · filter_upwards [h2, ((chartAt ℂ a).continuousAt (mem_chart_source ℂ a)).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr)] with z hz hzr
    have h3 := (fderiv_reading_eq_zero_iff hu hz.1).1 (h _ hzr)
    rwa [hz.2] at h3
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds,
      (tendsto_chart_punctured a).eventually (h _ (Metric.mem_ball_self hr))] with z hz hz'
    have h3 := (fderiv_reading_eq_zero_iff hu hz.1).not.1 hz'
    rwa [hz.2] at h3

/-- The punctured surface of a curve is connected. -/
theorem isPreconnected_interior (hu : u.IsCurve α J) : IsPreconnected u.interior := by
  obtain ⟨-, hT, hc, -⟩ := hu
  have h1 := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (M := u.Domain)
    (by rw [Complex.rank_real_complex]; norm_num) isOpen_univ isPreconnected_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) u.punctures.finite_toSet
  rwa [← compl_eq_univ_sdiff] at h1

/-- **The critical points of a curve are isolated.** -/
theorem eventually_curveDeriv_ne_zero [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J)
    (ha : a ∈ u.interior) : ∀ᶠ z in 𝓝[≠] a, curveDeriv u z ≠ 0 := by
  refine (eventually_curveDeriv_eq_zero_or_ne hα hJ hu ha).resolve_left fun h0 => ?_
  have h1 : u.interior ⊆ {z | ∀ᶠ y in 𝓝 z, curveDeriv u y = 0} := by
    refine (isPreconnected_interior hu).subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨a, ha, h0⟩ fun z hz => ?_
    refine (eventually_curveDeriv_eq_zero_or_ne hα hJ hu hz.2).resolve_right fun h2 => ?_
    obtain ⟨y, hy, h3⟩ := (mem_closure_iff_frequently.1 hz.1).and_eventually
      (eventually_nhdsWithin_iff.1 h2).eventually_nhds |>.exists
    have h4 : ∀ᶠ y' in 𝓝 y, y' = z := (hy.and h3).mono fun y' h => not_not.1 fun h5 => h.2 h5 h.1
    have := neBot_nhdsNE y
    obtain ⟨y', h5, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds h4).and
      (self_mem_nhdsWithin (a := y) (s := {y}ᶜ))).exists
    exact h6 (h5.trans h4.self_of_nhds.symm)
  obtain ⟨-, -, -, -, -, -, -, z, hz, -, hreg⟩ := hu
  have h2 : curveDeriv u z = 0 := (h1 hz).self_of_nhds
  exact one_ne_zero (hreg 1 (congrArg (fun T : ℂ →L[ℝ] ℝ × Space => (T 1).1) h2)
    (congrArg (fun T : ℂ →L[ℝ] ℝ × Space => (T 1).2) h2))

/-- A curve is injective near a point where it is immersed. -/
theorem exists_nhds_injOn_map (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hu : u.IsCurve α J) (ha : a ∈ u.interior) (h : curveDeriv u a ≠ 0) :
    ∃ U ∈ 𝓝 a, InjOn u.map U := by
  set x₀ := (u.map a).2
  have hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source _
  have h1 := eventually_reading hu ha hx
  have h2 := (fderiv_reading_eq_zero_iff hu h1.self_of_nhds.1).not.2 (h1.self_of_nhds.2.symm ▸ h)
  obtain ⟨V, hV, hinj⟩ := (isHolomorphicOn_reading hα hJ hu x₀ a).exists_nhds_injOn
    (isOpen_readingSet hu x₀ a) (mem_readingSet ha hx)
    (structureInChart_sq hα hJ (mapsTo_reading x₀ a (mem_readingSet ha hx))) h2
  refine ⟨_, inter_mem h1 (((chartAt ℂ a).continuousAt (mem_chart_source ℂ a)).preimage_mem_nhds
    hV), fun z hz w hw e => ?_⟩
  rw [← hz.1.2, ← hw.1.2]
  refine congrArg _ (hinj hz.2 hw.2 ?_)
  rw [reading, reading, hz.1.2, hw.1.2, e]

/-- **The fibres of a curve are discrete.** -/
theorem eventually_map_ne [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (ha : a ∈ u.interior) :
    ∀ᶠ z in 𝓝[≠] a, u.map z ≠ u.map a := by
  set x₀ := (u.map a).2
  have hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source _
  have h1 := eventually_reading hu ha hx
  have hW := isOpen_readingSet hu x₀ a
  have hF := isHolomorphicOn_reading hα hJ hu x₀ a
  set F := reading u x₀ a
  set W := readingSet u x₀ a
  have hd : ∀ ζ, fderiv ℝ (fun ζ => F ζ - F (chartAt ℂ a a)) ζ = fderiv ℝ F ζ := fun ζ =>
    fderiv_sub_const _
  have h2 := HolomorphicCurve.eventually_eq_zero_or_ne
    (J := fun ζ => structureInChart α J x₀ (F ζ).2) (h := fun ζ => F ζ - F (chartAt ℂ a a))
    (C := 0) hW
    (((contDiffOn_structureInChart_snd hα hJ x₀).comp hF.1 (mapsTo_reading x₀ a)).of_le (by simp))
    (fun ζ hζ => structureInChart_sq hα hJ (mapsTo_reading x₀ a hζ))
    ((hF.1.sub contDiffOn_const).of_le (by simp)) (fun ζ hζ => by rw [hd, hF.2 ζ hζ]; simp)
    (mem_readingSet ha hx)
  rcases h2 with h2 | h2
  · exfalso
    have := neBot_nhdsNE a
    have h3 : ∀ᶠ ζ in 𝓝 (chartAt ℂ a a), fderiv ℝ F ζ = 0 := h2.eventually_nhds.mono fun ζ hζ => by
      rw [← hd, (show (fun ζ => F ζ - F (chartAt ℂ a a)) =ᶠ[𝓝 ζ] fun _ => 0 from hζ).fderiv_eq]
      simp
    obtain ⟨z, ⟨hz, hz'⟩, h4⟩ := ((h1.and (((chartAt ℂ a).continuousAt
      (mem_chart_source ℂ a)).eventually h3)).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_curveDeriv_ne_zero hα hJ hu ha)).exists
    have h5 := (fderiv_reading_eq_zero_iff hu hz.1).1 hz'
    rw [hz.2] at h5
    exact h4 h5
  · filter_upwards [h1.filter_mono nhdsWithin_le_nhds, (tendsto_chart_punctured a).eventually h2]
      with z hz hz' e
    refine hz' (sub_eq_zero.2 ?_)
    show reading u x₀ a _ = reading u x₀ a _
    rw [reading, reading, hz.2, e, h1.self_of_nhds.2]

/-- **Common points of two curves.**  Two curves through a point, the first one immersed there, have
no other common points nearby, or the second one is the first one after an open holomorphic map. -/
theorem exists_factor [T2Space M] [CompactSpace M] (hα : Manifold3.IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hu : u.IsCurve α J) (hv : v.IsCurve α J)
    (ha : a ∈ u.interior) (hb : b ∈ v.interior) (hab : v.map b = u.map a)
    (hreg : curveDeriv u a ≠ 0) :
    (∃ N ∈ 𝓝 b, ∃ N' ∈ 𝓝 a, ∀ z ∈ N, ∀ w ∈ N', v.map z = u.map w → z = b) ∨
      ∃ ρ : v.Domain → u.Domain, ρ b = a ∧ (∀ᶠ z in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ρ z) ∧
        (∀ᶠ z in 𝓝 b, 𝓝 (ρ z) ≤ map ρ (𝓝 z)) ∧ ∀ᶠ z in 𝓝 b, v.map z = u.map (ρ z) := by
  set x₀ := (u.map a).2
  have hx : (u.map a).2 ∈ (extChartAt (𝓡 3) x₀).source := mem_extChartAt_source _
  have hx' : (v.map b).2 ∈ (extChartAt (𝓡 3) x₀).source := hab ▸ hx
  have h1 := eventually_reading hu ha hx
  have h1' := eventually_reading hv hb hx'
  have hreg' := (fderiv_reading_eq_zero_iff hu h1.self_of_nhds.1).not.2
    (h1.self_of_nhds.2.symm ▸ hreg)
  set κ := chartAt ℂ a
  set κ' := chartAt ℂ b
  have has : a ∈ κ.source := mem_chart_source ℂ a
  have hbs : b ∈ κ'.source := mem_chart_source ℂ b
  have hval : reading v x₀ b (κ' b) = reading u x₀ a (κ a) := by
    rw [reading, reading, h1.self_of_nhds.2, h1'.self_of_nhds.2, hab]
  rcases eventually_ne_or_exists_factor
    ((isOpen_extChartAt_target x₀).preimage continuous_snd)
    (contDiffOn_structureInChart_snd hα hJ x₀) (fun e he => structureInChart_sq hα hJ he)
    (isOpen_readingSet hv x₀ b) (isOpen_readingSet hu x₀ a) (isHolomorphicOn_reading hα hJ hv x₀ b)
    (isHolomorphicOn_reading hα hJ hu x₀ a) (mem_readingSet hb hx') (mem_readingSet ha hx) hval
    (mapsTo_reading x₀ b (mem_readingSet hb hx')) hreg' with ⟨N, hN, N', hN', h⟩ | ⟨ψ, hψ, hψb, h⟩
  · refine .inl ⟨_, inter_mem h1' ((κ'.continuousAt hbs).preimage_mem_nhds hN), _,
      inter_mem h1 ((κ.continuousAt has).preimage_mem_nhds hN'), fun z hz w hw e => ?_⟩
    rw [← hz.1.2, h _ hz.2 _ hw.2 (by rw [reading, reading, hz.1.2, hw.1.2, e]),
      h1'.self_of_nhds.2]
  · have h2 : Tendsto (fun z => ψ (κ' z)) (𝓝 b) (𝓝 (κ a)) := by
      have h3 := hψ.continuousAt.tendsto.comp (κ'.continuousAt hbs).tendsto
      rwa [hψb] at h3
    have h4 : ∀ᶠ z in 𝓝 b, v.map z = u.map (κ.symm (ψ (κ' z))) := by
      filter_upwards [(κ'.continuousAt hbs).eventually h, h1',
        h2.eventually ((isOpen_readingSet hu x₀ a).mem_nhds (mem_readingSet ha hx))]
        with z hz hz' hz''
      rw [reading, reading, hz'.2, Prod.mk.injEq] at hz
      refine Prod.ext hz.1 ((extChartAt (𝓡 3) x₀).injOn ?_ hz''.2.2 hz.2)
      have h5 := hz'.1.2.2
      rwa [mem_preimage, hz'.2] at h5
    refine .inr ⟨fun z => κ.symm (ψ (κ' z)), (congrArg κ.symm hψb).trans (κ.left_inv has), ?_, ?_,
      h4⟩
    · obtain ⟨-, -, -, hD, -⟩ := hu
      obtain ⟨-, -, -, hD', -⟩ := hv
      have : IsManifold 𝓘(ℂ) 1 u.Domain := IsManifold.of_le (n := ω) le_top
      have : IsManifold 𝓘(ℂ) 1 v.Domain := IsManifold.of_le (n := ω) le_top
      filter_upwards [κ'.open_source.mem_nhds hbs, (κ'.continuousAt hbs).eventually
        hψ.eventually_analyticAt, h2.eventually (κ.open_target.mem_nhds (κ.map_source has))]
        with z hz hz' hz''
      exact (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz'').comp z
        (hz'.differentiableAt.mdifferentiableAt.comp z
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ b) hz))
    · obtain ⟨-, hT, -⟩ := id hv
      filter_upwards [κ'.open_source.mem_nhds hbs, (κ'.continuousAt hbs).eventually
        hψ.eventually_analyticAt, h2.eventually (κ.open_target.mem_nhds (κ.map_source has)),
        h4.eventually_nhds, v.isOpen_compl_punctures.mem_nhds hb] with z hz hz' hz'' h5 hzb
      rcases hz'.eventually_constant_or_nhds_le_map_nhds with hc | hopen
      · exfalso
        have := neBot_nhdsNE z
        obtain ⟨y, ⟨hy, hy'⟩, hy''⟩ := ((h5.and ((κ'.continuousAt hz).eventually hc)).filter_mono
          nhdsWithin_le_nhds |>.and (eventually_map_ne hα hJ hv hzb)).exists
        refine hy'' (hy.trans ?_)
        rw [hy', h5.self_of_nhds]
      · rw [← κ.symm.map_nhds_eq hz'']
        refine (map_mono hopen).trans (le_of_eq ?_)
        rw [← κ'.map_nhds_eq hz, map_map, map_map]
        rfl

end EmbeddedContact
