import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The complex structure of a transverse pair of measured foliations

The page introduces natural coordinates through the fact that a transverse pair of measured
foliations on a surface with marked points gives the surface, its singularities and marked points
included, a complex structure. We prove this of `Surface.TransverseMeasuredFoliations`.

* `existsUnique_holomorphicAtlas`: exactly one maximal holomorphic atlas of the whole surface
  contains the natural coordinates.
-/

open Filter Surface
open scoped Topology Manifold ContDiff

namespace Checks.FoliationComplexStructure

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- A continuous function with a given power is a root of this power near a point at which it is
not zero, chosen by its value there. -/
theorem eventually_eq_root {X : Type*} [TopologicalSpace X] {x : X} {u v : X → ℂ} {n : ℕ}
    (hn : n ≠ 0) (hu : ContinuousAt u x) (hx : u x ≠ 0) (h : ∀ᶠ w in 𝓝 x, u w ^ n = v w) :
    ∀ᶠ w in 𝓝 x, u w = u x * (v w / v x) ^ (n : ℂ)⁻¹ := by
  have hvx := h.self_of_nhds
  have ht : ContinuousAt (fun w => (u w / u x).arg) x :=
    (Complex.continuousAt_arg (by simp [div_self hx])).comp (hu.div_const (u x))
  have hpos : 0 < Real.pi / n := div_pos Real.pi_pos (by positivity)
  have h0 : (u x / u x).arg = 0 := by rw [div_self hx, Complex.arg_one]
  have harg : ∀ᶠ w in 𝓝 x, (u w / u x).arg ∈ Set.Ioo (-(Real.pi / n)) (Real.pi / n) :=
    ht (Ioo_mem_nhds (by simpa only [h0] using neg_lt_zero.2 hpos) (by simpa only [h0] using hpos))
  filter_upwards [h, harg] with w hw ha
  rw [← hw, ← hvx, ← div_pow, Complex.pow_cpow_nat_inv hn ha.1 ha.2.le, mul_div_cancel₀ _ hx]

/-- The coordinates of the surface which near every regular point are holomorphic functions of the
natural coordinates, and of which these are holomorphic functions. -/
def holomorphicCharts (F : TransverseMeasuredFoliations ι) : Set (OpenPartialHomeomorph Sbar ℂ) :=
  {h | ∀ e ∈ F.charts, ∀ x ∈ e.source, ι x ∈ h.source →
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g (h (ι x)) ∧ ∀ᶠ w in 𝓝 x, e w = g (h (ι w))) ∧
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g (e x) ∧ ∀ᶠ w in 𝓝 x, h (ι w) = g (e w)}

/-- The natural coordinates are holomorphic. -/
theorem exists_mem_of_mem_charts (F : TransverseMeasuredFoliations ι)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ F.charts) {x : S} (hx : x ∈ e.source) :
    ∃ h ∈ holomorphicCharts F, ι x ∈ h.source ∧ ∀ᶠ w in 𝓝 x, h (ι w) = e w := by
  have : Nonempty S := ⟨x⟩
  have hh : ∀ w, (((F.isOpenEmbedding.toOpenPartialHomeomorph ι).symm.trans e) (ι w)) = e w :=
    fun w => congrArg e (F.isOpenEmbedding.toOpenPartialHomeomorph_left_inv ι)
  have hs : ∀ w, ι w ∈ ((F.isOpenEmbedding.toOpenPartialHomeomorph ι).symm.trans e).source ↔
      w ∈ e.source := by
    intro w
    simp [F.isOpenEmbedding.toOpenPartialHomeomorph_left_inv ι]
  refine ⟨_, fun e' he' y hy hy' => ?_, (hs x).2 hx, Eventually.of_forall hh⟩
  rw [hs] at hy'
  simp only [hh]
  obtain ⟨σ, c, h1⟩ := F.compatible e he e' he' y ⟨hy', hy⟩
  obtain ⟨τ, d, h2⟩ := F.compatible e' he' e he y ⟨hy, hy'⟩
  exact ⟨⟨fun z => ((σ : ℤ) : ℂ) * z + c, by fun_prop, h1⟩,
    ⟨fun z => ((τ : ℤ) : ℂ) * z + d, by fun_prop, h2⟩⟩

/-- Every point of the surface, also a singular or marked one, has a holomorphic coordinate. -/
theorem exists_mem_holomorphicCharts (F : TransverseMeasuredFoliations ι) (q : Sbar) :
    ∃ h ∈ holomorphicCharts F, q ∈ h.source := by
  by_cases hq : q ∈ ι '' F.singular ∪ (Set.range ι)ᶜ
  · obtain ⟨p, h, hp, -, hqs, hq0, hh⟩ := F.prongs q hq
    refine ⟨h, fun e he x hx hxs => ?_, hqs⟩
    obtain ⟨a, ha⟩ := hh e he x hx hxs
    have hp0 : p ≠ 0 := by omega
    have hne : h (ι x) ≠ 0 := by
      intro h0
      have hqx : ι x = q := h.injOn hxs hqs (h0.trans hq0.symm)
      rcases hq with ⟨y, hy, hyq⟩ | hq
      · have hxy : x = y := F.isOpenEmbedding.injective (hqx.trans hyq.symm)
        exact Set.disjoint_left.1 (F.disjoint_singular e he) hx (hxy ▸ hy)
      · exact hq ⟨x, hqx⟩
    have hax := ha.self_of_nhds
    have hne' : e x - a ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hax
      exact pow_ne_zero p hne hax.symm
    have hce : ContinuousAt e x := e.continuousAt hx
    have hch : ContinuousAt (fun w => h (ι w)) x :=
      (h.continuousAt hxs).comp F.isOpenEmbedding.continuous.continuousAt
    constructor
    · refine ⟨fun z => a + (e x - a) * (z ^ p / h (ι x) ^ p) ^ ((2 : ℕ) : ℂ)⁻¹, ?_, ?_⟩
      · refine analyticAt_const.add (analyticAt_const.mul (AnalyticAt.cpow ?_ analyticAt_const ?_))
        · fun_prop
        · simp [div_self (pow_ne_zero p hne)]
      · filter_upwards [eventually_eq_root two_ne_zero (hce.sub_const a) hne' ha] with w hw
        rw [← hw, add_sub_cancel]
    · refine ⟨fun z => h (ι x) * ((z - a) ^ 2 / (e x - a) ^ 2) ^ (p : ℂ)⁻¹, ?_, ?_⟩
      · refine analyticAt_const.mul (AnalyticAt.cpow ?_ analyticAt_const ?_)
        · fun_prop
        · simp [div_self (pow_ne_zero 2 hne')]
      · exact eventually_eq_root hp0 hch hne (ha.mono fun w hw => hw.symm)
  · rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hq
    obtain ⟨h1, x, rfl⟩ := hq
    obtain ⟨e, he, hx⟩ := F.exists_chart x fun hx => h1 ⟨x, hx, rfl⟩
    obtain ⟨h, hh, hs, -⟩ := exists_mem_of_mem_charts F he hx
    exact ⟨h, hh, hs⟩

/-- The changes between the holomorphic coordinates are holomorphic, also at the singular and the
marked points. -/
theorem analyticAt_transition (F : TransverseMeasuredFoliations ι)
    {h h' : OpenPartialHomeomorph Sbar ℂ} (hh : h ∈ holomorphicCharts F)
    (hh' : h' ∈ holomorphicCharts F) {z : ℂ} (hz : z ∈ h.target) (hz' : h.symm z ∈ h'.source) :
    AnalyticAt ℂ (h' ∘ h.symm) z := by
  -- away from the singular and the marked points
  have good : ∀ y ∈ h.target, h.symm y ∈ h'.source →
      h.symm y ∉ ι '' F.singular ∪ (Set.range ι)ᶜ → AnalyticAt ℂ (h' ∘ h.symm) y := by
    intro y hy hy' hq
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hq
    obtain ⟨h1, x, hx⟩ := hq
    obtain ⟨e, he, hxe⟩ := F.exists_chart x fun hx' => h1 ⟨x, hx', hx⟩
    obtain ⟨⟨g, hg, hge⟩, -⟩ := hh e he x hxe (hx ▸ h.map_target hy)
    obtain ⟨-, g', hg', hge'⟩ := hh' e he x hxe (hx ▸ hy')
    have hev : ∀ᶠ q in 𝓝 (ι x), h' q = g' (g (h q)) := by
      rw [← F.isOpenEmbedding.map_nhds_eq, eventually_map]
      filter_upwards [hge, hge'] with w hw hw'
      rw [hw', hw]
    have hhx : h (ι x) = y := by rw [hx, h.right_inv hy]
    have hgx : g y = e x := by rw [hge.self_of_nhds, hhx]
    rw [hhx] at hg
    refine (AnalyticAt.comp (hgx ▸ hg') hg).congr ?_
    have hc := (h.symm.continuousAt hy).eventually (hx ▸ hev)
    filter_upwards [hc, h.open_target.mem_nhds hy] with w hw hwt
    rw [Function.comp_apply, Function.comp_apply, hw, h.right_inv hwt]
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
    ((h'.continuousAt hz').comp (h.symm.continuousAt hz))
  have hfin : (h '' (ι '' F.singular ∪ (Set.range ι)ᶜ)).Finite :=
    ((F.finite_singular.image ι).union F.finite_punctures).image h
  have h1 : ∀ᶠ y in 𝓝 z, y ∉ h '' (ι '' F.singular ∪ (Set.range ι)ᶜ) \ {z} :=
    (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have h2 : ∀ᶠ y in 𝓝 z, h.symm y ∈ h'.source :=
    (h.symm.continuousAt hz).eventually (h'.open_source.mem_nhds hz')
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h1, h2, h.open_target.mem_nhds hz] with y hy1 hy2 hy3 hyz
  exact (good y hy3 hy2 fun hb => hy1 ⟨⟨_, hb, h.right_inv hy3⟩, hyz⟩).differentiableAt

/-- The holomorphic coordinates form a complex structure on the whole surface. -/
@[instance_reducible]
noncomputable def chartedSpace (F : TransverseMeasuredFoliations ι) : ChartedSpace ℂ Sbar where
  atlas := holomorphicCharts F
  chartAt q := (exists_mem_holomorphicCharts F q).choose
  mem_chart_source q := (exists_mem_holomorphicCharts F q).choose_spec.2
  chart_mem_atlas q := (exists_mem_holomorphicCharts F q).choose_spec.1

/-- The changes between holomorphic coordinates belong to the holomorphic groupoid. -/
theorem trans_mem_contDiffGroupoid (F : TransverseMeasuredFoliations ι)
    {h h' : OpenPartialHomeomorph Sbar ℂ} (hh : h ∈ holomorphicCharts F)
    (hh' : h' ∈ holomorphicCharts F) : h.symm.trans h' ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · rintro z ⟨hz, -⟩
    exact (analyticAt_transition F hh hh' hz.1 hz.2).contDiffAt.contDiffWithinAt
  · rintro z ⟨hz, -⟩
    exact (analyticAt_transition F hh' hh hz.1 hz.2).contDiffAt.contDiffWithinAt

/-- **A transverse pair of measured foliations induces a complex structure.** There is exactly one
maximal holomorphic atlas of the surface, with its singular and marked points, that contains the
natural coordinates. -/
theorem existsUnique_holomorphicAtlas (F : TransverseMeasuredFoliations ι) :
    ∃! A : Set (OpenPartialHomeomorph Sbar ℂ),
      (∃ (_ : ChartedSpace ℂ Sbar) (_ : IsManifold 𝓘(ℂ) ω Sbar),
        IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar = A) ∧
      ∀ e ∈ F.charts, ∀ x ∈ e.source, ∃ h ∈ A, ι x ∈ h.source ∧ ∀ᶠ w in 𝓝 x, h (ι w) = e w := by
  have key : ∀ A : Set (OpenPartialHomeomorph Sbar ℂ),
      (∃ (_ : ChartedSpace ℂ Sbar) (_ : IsManifold 𝓘(ℂ) ω Sbar),
        IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar = A) →
      (∀ e ∈ F.charts, ∀ x ∈ e.source, ∃ h ∈ A, ι x ∈ h.source ∧
        ∀ᶠ w in 𝓝 x, h (ι w) = e w) → A = holomorphicCharts F := by
    rintro A ⟨_, _, rfl⟩ hA
    have hsub : IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar ⊆ holomorphicCharts F := by
      intro h hh e he x hx hxs
      obtain ⟨h₀, hh₀, hx₀, hev⟩ := hA e he x hx
      have han : ∀ {k k' : OpenPartialHomeomorph Sbar ℂ},
          k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar → k' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Sbar →
          ι x ∈ k.source → ι x ∈ k'.source → AnalyticAt ℂ (k' ∘ k.symm) (k (ι x)) ∧
            ∀ᶠ w in 𝓝 x, k' (ι w) = (k' ∘ k.symm) (k (ι w)) := by
        intro k k' hk hk' hxk hxk'
        have hG := IsManifold.compatible_of_mem_maximalAtlas hk hk'
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hG
        have hs : k (ι x) ∈ (k.symm.trans k').source :=
          ⟨k.map_source hxk, by simpa [k.left_inv hxk] using hxk'⟩
        have hc : ContDiffWithinAt ℂ ω (k' ∘ k.symm) (k.symm.trans k').source (k (ι x)) := by
          simpa using hG.1 (k (ι x)) ⟨hs, Set.mem_range_self _⟩
        refine ⟨(hc.contDiffAt ((k.symm.trans k').open_source.mem_nhds hs)).analyticAt, ?_⟩
        filter_upwards [F.isOpenEmbedding.continuous.continuousAt.eventually
          (k.open_source.mem_nhds hxk)] with w hw
        rw [Function.comp_apply, k.left_inv hw]
      constructor
      · obtain ⟨h1, h2⟩ := han hh hh₀ hxs hx₀
        refine ⟨_, h1, ?_⟩
        filter_upwards [h2, hev] with w hw hw'
        rw [← hw', hw]
      · obtain ⟨h1, h2⟩ := han hh₀ hh hx₀ hxs
        rw [hev.self_of_nhds] at h1
        refine ⟨_, h1, ?_⟩
        filter_upwards [h2, hev] with w hw hw'
        rw [hw, hw']
    refine hsub.antisymm fun h hh => ?_
    rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
    intro h₁ hh₁
    have hm := hsub (IsManifold.subset_maximalAtlas hh₁)
    exact ⟨trans_mem_contDiffGroupoid F hh hm, trans_mem_contDiffGroupoid F hm hh⟩
  let _ := chartedSpace F
  have : HasGroupoid Sbar (contDiffGroupoid ω 𝓘(ℂ)) := ⟨trans_mem_contDiffGroupoid F⟩
  have hM : IsManifold 𝓘(ℂ) ω Sbar := IsManifold.mk' _ _ _
  have hmem := fun (e) (he : e ∈ F.charts) (x) (hx : x ∈ e.source) =>
    exists_mem_of_mem_charts F he hx
  refine ⟨holomorphicCharts F, ⟨⟨_, hM, key _ ⟨_, hM, rfl⟩ fun e he x hx => ?_⟩, hmem⟩,
    fun A hA => key A hA.1 hA.2⟩
  obtain ⟨h, hh, hh'⟩ := hmem e he x hx
  exact ⟨h, IsManifold.subset_maximalAtlas hh, hh'⟩

end Checks.FoliationComplexStructure
