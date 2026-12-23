/-
Continuous and holomorphic maps of surfaces which are given off countably many points.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma

/-!
# Countable sets of points on surfaces

Countably many points do not disconnect a surface, not even locally.  So a continuous map off these
points extends to one of them as soon as there are only countably many possible limits, and a
continuous map which is holomorphic off these points is holomorphic.

## Main results

* `exists_tendsto_of_countable_mapClusterPt`: a continuous function with countably many possible
  limits at a point has a limit.
* `Set.Countable.exists_isPreconnected_inter`: countably many points do not disconnect a surface
  locally.
* `Continuous.contMDiff_of_mdifferentiableAt`: a continuous map of surfaces which is holomorphic off
  countably many points is holomorphic.
-/

open Filter Set Topology
open scoped ContDiff Manifold

/-- A continuous function on a part of a space has a limit at a point, if the part is connected near
the point and there are only countably many values which could be the limit. -/
theorem exists_tendsto_of_countable_mapClusterPt {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {f : X → Y} {T : Set X} {x : X}
    (hf : ContinuousOn f T) (hx : x ∈ closure T)
    (hT : ∀ N ∈ 𝓝 x, ∃ N' ∈ 𝓝 x, N' ⊆ N ∧ IsPreconnected (N' ∩ T))
    (hC : {y | MapClusterPt y (𝓝[T] x) f}.Countable) : ∃ y, Tendsto f (𝓝[T] x) (𝓝 y) := by
  have : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map f (𝓝[T] x))
  refine ⟨y, le_nhds_of_unique_clusterPt fun y' hy' => by_contra fun hne => ?_⟩
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := y))
    (isClosed_singleton (x := y')) (disjoint_singleton.2 (Ne.symm hne))
  obtain ⟨t, ht, ht0, ht1⟩ := ((hC.image g).dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (zero_lt_one (α := ℝ)))
  -- near `x` the function `g ∘ f` does not take the value `t`
  have h1 : ∀ᶠ z in 𝓝[T] x, g (f z) ≠ t := by
    by_contra h
    obtain ⟨a, ha, hac⟩ := (isClosed_singleton.preimage g.continuous).isCompact
      (s := g ⁻¹' {t}) |>.exists_mapClusterPt_of_frequently h
    exact ht ⟨a, hac, ha⟩
  obtain ⟨N, hN, hN1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  obtain ⟨N', hN', hNN, hc⟩ := hT N hN
  have hmem : ∀ᶠ z in 𝓝[T] x, z ∈ N' ∩ T :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨N', hN', Subset.rfl⟩
  have h2 : ∃ᶠ z in 𝓝[T] x, g (f z) < t := hy.frequently
    (g.continuous.continuousAt.eventually_lt continuousAt_const (by rwa [hg0 rfl]))
  have h3 : ∃ᶠ z in 𝓝[T] x, t < g (f z) := hy'.frequently
    (continuousAt_const.eventually_lt g.continuous.continuousAt (by rwa [hg1 rfl]))
  obtain ⟨a, ha, haN⟩ := (h2.and_eventually hmem).exists
  obtain ⟨b, hb, hbN⟩ := (h3.and_eventually hmem).exists
  obtain ⟨z, hz, hzt⟩ := hc.intermediate_value haN hbN
    (g.continuous.comp_continuousOn (hf.mono inter_subset_right)) ⟨ha.le, hb.le⟩
  exact hN1 ⟨hNN hz.1, hz.2⟩ hzt

/-- Countably many points do not disconnect a disc. -/
theorem Set.Countable.isPreconnected_ball_diff {s : Set ℂ} (hs : s.Countable) (c : ℂ) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ s) := by
  obtain hr | hr := le_or_gt r 0
  · simpa [Metric.ball_eq_empty.2 hr] using isPreconnected_empty
  set e := OpenPartialHomeomorph.univBall c r
  have he : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  have h1 := (hs.preimage_of_injOn (f := e) (e.injOn.mono (he ▸ subset_univ _))
    ).isConnected_compl_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  have h2 : e '' (e ⁻¹' s)ᶜ = Metric.ball c r \ s := by
    rw [← preimage_compl, image_preimage_eq_range_inter, ← image_univ, ← he,
      e.image_source_eq_target, OpenPartialHomeomorph.univBall_target c hr, sdiff_eq]
  exact h2 ▸ h1.isPreconnected.image e (e.continuousOn.mono (he ▸ subset_univ _))

section

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {T : Set D}

/-- In a chart a countable set is countable. -/
theorem OpenPartialHomeomorph.countable_notMem {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : OpenPartialHomeomorph X Y) {T : Set X} (hT : Tᶜ.Countable) :
    {y ∈ φ.target | φ.symm y ∉ T}.Countable :=
  MapsTo.countable_of_injOn (f := φ.symm) (fun _ hy => hy.2) (φ.symm.injOn.mono fun _ hy => hy.1) hT

/-- Countably many points do not disconnect a surface locally. -/
theorem Set.Countable.exists_isPreconnected_inter (hT : Tᶜ.Countable) {x : D} {N : Set D}
    (hN : N ∈ 𝓝 x) : ∃ N' ∈ 𝓝 x, N' ⊆ N ∧ IsPreconnected (N' ∩ T) := by
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx])))
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, inter_mem (φ.open_source.mem_nhds hx)
    ((φ.continuousAt hx).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), fun z hz => ?_, ?_⟩
  · simpa [φ.left_inv hz.1] using (hrN hz.2).2
  · have h1 : φ.symm '' (Metric.ball (φ x) r \ {y ∈ φ.target | φ.symm y ∉ T}) =
        φ.source ∩ φ ⁻¹' Metric.ball (φ x) r ∩ T := by
      rw [φ.symm_image_eq_source_inter_preimage (sdiff_subset.trans fun y hy => (hrN hy).1)]
      ext z
      constructor
      · rintro ⟨hz, hz1, hz2⟩
        exact ⟨⟨hz, hz1⟩, by_contra fun h => hz2 ⟨φ.map_source hz, by rwa [φ.left_inv hz]⟩⟩
      · rintro ⟨⟨hz, hz1⟩, hz2⟩
        exact ⟨hz, hz1, fun h => h.2 (by rwa [φ.left_inv hz])⟩
    rw [← h1]
    exact ((φ.countable_notMem hT).isPreconnected_ball_diff _ _).image _
      (φ.continuousOn_symm.mono (sdiff_subset.trans fun y hy => (hrN hy).1))

/-- The complement of countably many points of a surface is dense. -/
theorem Set.Countable.dense_of_chartedSpace (hT : Tᶜ.Countable) : Dense T := fun x => by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨y, hy, hyN⟩ := ((φ.countable_notMem hT).dense_compl ℝ).inter_nhds_nonempty
    (inter_mem (φ.open_target.mem_nhds (φ.map_source hx))
    ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds (by rwa [φ.left_inv hx])))
  exact ⟨φ.symm y, hyN.2, by_contra fun h => hy ⟨hyN.1, h⟩⟩

/-- A continuous map of surfaces which is holomorphic except at countably many points is
holomorphic. -/
theorem Continuous.contMDiff_of_mdifferentiableAt {D' : Type*} [TopologicalSpace D']
    [ChartedSpace ℂ D'] [IsManifold 𝓘(ℂ) ω D] [IsManifold 𝓘(ℂ) ω D'] {φ : D → D'}
    (hφ : Continuous φ) (hT : Tᶜ.Countable) (h : ∀ z ∈ T, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω φ := by
  intro x
  have : IsManifold 𝓘(ℂ) 1 D := .of_le (n := ω) le_top
  have : IsManifold 𝓘(ℂ) 1 D' := .of_le (n := ω) le_top
  set c := chartAt ℂ x
  set c' := chartAt ℂ (φ x)
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hcs : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have hev : ∀ᶠ ζ in 𝓝 (c x), ζ ∈ c.target ∧ φ (c.symm ζ) ∈ c'.source :=
    (c.open_target.eventually_mem (c.map_source hx)).and (hcs.eventually (hφ.continuousAt.eventually
      (c'.open_source.eventually_mem (by rw [c.left_inv hx]; exact mem_chart_source ℂ (φ x)))))
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  lift r to NNReal using hr.le
  have hF : AnalyticAt ℂ (fun ζ => c' (φ (c.symm ζ))) (c x) := by
    refine (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (c.countable_notMem hT)
      (fun ζ hζ => ?_) (fun ζ hζ => ?_) (NNReal.coe_pos.1 hr)).analyticAt
    · obtain ⟨h1, h2⟩ := hrN hζ
      exact ((c'.continuousAt h2).comp (f := fun ζ => φ (c.symm ζ)) (hφ.continuousAt.comp
        (c.continuousAt_symm h1))).continuousWithinAt
    · obtain ⟨h1, h2⟩ := hrN (Metric.ball_subset_closedBall hζ.1)
      have h3 : c.symm ζ ∈ T := not_not.1 fun h3 => hζ.2 ⟨h1, h3⟩
      exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (φ x)) h2).comp ζ ((h _ h3).comp ζ
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) h1))).differentiableAt
  refine contMDiffAt_iff.2 ⟨hφ.continuousAt, ?_⟩
  simpa [Function.comp_def] using hF.contDiffAt.contDiffWithinAt

end
