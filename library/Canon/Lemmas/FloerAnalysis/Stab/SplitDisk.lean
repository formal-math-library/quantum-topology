/-
Open mapping for holomorphic maps into a surface, and constancy of the disk on the new torus.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Holomorphic disks on the torus of a stabilisation

In a stabilised diagram a disk that does not meet the neck has one component in the punctured
torus, with boundary on the two new circles.  The open mapping theorem makes this component
constant, with no use of multiplicities.

## Main results

* `FloerAnalysis.eq_const_or_isOpen_image`: the open mapping theorem for maps into a Riemann
  surface.
* `FloerAnalysis.eq_of_mapsTo_punctured`: a holomorphic disk in a piece `W` of a surface,
  with boundary on a set `L` with empty interior, is constant if `W \ L` is connected and
  lies in no compact subset of `W`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A holomorphic map of an open subset of the plane into a Riemann surface is, at every point,
either locally constant or open. -/
theorem eventually_eq_or_nhds_le_map {U : Set ℂ} (hU : IsOpen U) {f : ℂ → S}
    (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    (∀ᶠ z in 𝓝 z₀, f z = f z₀) ∨ 𝓝 (f z₀) ≤ Filter.map f (𝓝 z₀) := by
  set φ := chartAt ℂ (f z₀) with hφ
  have hc : ContinuousAt f z₀ := (hf z₀ hz₀).continuousAt
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z ∈ φ.source :=
    (hU.eventually_mem hz₀).and
      (hc.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _)))
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 hnear
  have hd : DifferentiableOn ℂ (φ ∘ f) N := by
    intro z hz
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ f) z :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f z₀)) (hN z hz).2).comp z (hf z (hN z hz).1)
    exact (mdifferentiableAt_iff_differentiableAt.1 h1).differentiableWithinAt
  rcases (hd.analyticAt (hNo.mem_nhds hzN)).eventually_constant_or_nhds_le_map_nhds with h | h
  · left
    filter_upwards [h, hnear] with z hz hzs
    exact φ.injOn hzs.2 (mem_chart_source ℂ _) hz
  · right
    intro s hs
    have h2 : φ '' (f '' (f ⁻¹' s ∩ N)) ∈ 𝓝 (φ (f z₀)) := by
      rw [← image_comp]
      exact h (image_mem_map (inter_mem (mem_map.1 hs) (hNo.mem_nhds hzN)))
    have h3 := φ.continuousAt (mem_chart_source ℂ (f z₀)) h2
    filter_upwards [h3, φ.open_source.mem_nhds (mem_chart_source ℂ (f z₀))] with p hp hps
    obtain ⟨q, ⟨z, ⟨hzs, hzN'⟩, rfl⟩, hq⟩ := hp
    exact φ.injOn (hN z hzN').2 hps hq ▸ hzs

/-- The open mapping theorem for a holomorphic map of a connected open subset of the plane into a
Riemann surface: the map is constant, or the images of open subsets are open. -/
theorem eq_const_or_isOpen_image {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℂ → S} (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    (∃ c, ∀ z ∈ U, f z = c) ∨ ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
  by_cases h : ∃ a ∈ U, ∀ᶠ z in 𝓝 a, f z = f a
  · obtain ⟨a, ha, hev⟩ := h
    refine Or.inl ⟨f a, ?_⟩
    have hopen : IsOpen {z | ∀ᶠ y in 𝓝 z, f y = f a} := isOpen_setOfPred_eventually_nhds
    refine fun z hz => (show U ⊆ {z | ∀ᶠ y in 𝓝 z, f y = f a} from
      hUc.subset_of_closure_inter_subset hopen ⟨a, ha, hev⟩ ?_) hz |>.self_of_nhds
    rintro b ⟨hb, hbU⟩
    have hba : f b = f a := by
      by_contra hfb
      have hn : ∀ᶠ y in 𝓝 b, f y ≠ f a := (hf b hbU).continuousAt.eventually_ne hfb
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hb _ hn
      exact hy hy'.self_of_nhds
    set φ := chartAt ℂ (f b) with hφ
    have hnear : ∀ᶠ z in 𝓝 b, z ∈ U ∧ f z ∈ φ.source :=
      (hU.eventually_mem hbU).and
        ((hf b hbU).continuousAt.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _)))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hnear
    have hd : DifferentiableOn ℂ (φ ∘ f) (ball b r) := fun z hz =>
      (mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ (f b)) (hball hz).2).comp z
          (hf z (hball hz).1))).differentiableWithinAt
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hb _ (ball_mem_nhds b hr)
    have heq : EqOn (φ ∘ f) (fun _ => φ (f a)) (ball b r) :=
      (hd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball b r).isPreconnected hy
        (hy'.mono fun z hz => congrArg φ hz)
    show ∀ᶠ y in 𝓝 b, f y = f a
    filter_upwards [ball_mem_nhds b hr] with z hz
    exact φ.injOn (hball hz).2 (hba ▸ mem_chart_source ℂ (f b)) (heq hz)
  · refine Or.inr fun s hs hso => isOpen_iff_mem_nhds.2 ?_
    rintro - ⟨z, hz, rfl⟩
    exact ((eventually_eq_or_nhds_le_map hU hf (hs hz)).resolve_left fun h' => h ⟨z, hs hz, h'⟩)
      (image_mem_map (hso.mem_nhds hz))

/-- A continuous map of the closed unit disk into a piece `W` of a Riemann surface that is
holomorphic inside and sends the unit circle into a set `L` with empty interior is
constant, provided `W \ L` is connected and is contained in no compact subset of `W`.  This is
how the component in the punctured torus of a disk in a stabilised diagram becomes constant. -/
theorem eq_of_mapsTo_punctured {W L : Set S}
    (hLi : interior L = ∅) (hWL : IsPreconnected (W \ L))
    (hK : ∀ K ⊆ W, IsCompact K → ¬ W \ L ⊆ K) {f : ℂ → S}
    (hfc : ContinuousOn f (closedBall 0 1))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hfW : MapsTo f (closedBall 0 1) W) (hfL : MapsTo f (sphere 0 1) L) :
    ∀ z ∈ closedBall (0 : ℂ) 1, f z = f 0 := by
  rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hf
    with ⟨c, hc⟩ | ho
  · intro z hz
    have h0 : c = f 0 := (hc 0 (by simp)).symm
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hz hfc
    exact h0 ▸ (EqOn.of_subset_closure (g := fun _ => c) hc hfc continuousOn_const
      subset_closure Subset.rfl) hz
  · exfalso
    have himg : IsOpen (f '' ball 0 1) := ho _ Subset.rfl isOpen_ball
    have hcpt : IsCompact (f '' closedBall 0 1) :=
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfc
    -- off `L` the image of the closed disk is the image of the open disk
    have hin : ∀ p ∈ f '' closedBall (0 : ℂ) 1, p ∉ L → p ∈ f '' ball 0 1 := by
      rintro - ⟨z, hz, rfl⟩ hp
      refine ⟨z, ?_, rfl⟩
      rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h | h
      · exact absurd (hfL (mem_sphere.2 h)) hp
      · exact h
    obtain ⟨p, hp, hpL⟩ : (f '' ball 0 1 ∩ Lᶜ).Nonempty := by
      by_contra h
      have hsub : f '' ball 0 1 ⊆ interior L := interior_maximal
        (fun p hp => by_contra fun hp' => h ⟨p, hp, hp'⟩) himg
      rw [hLi] at hsub
      exact hsub ⟨0, by simp, rfl⟩
    have hpW : p ∈ W := by
      obtain ⟨z, hz, rfl⟩ := hp
      exact hfW (ball_subset_closedBall hz)
    refine hK _ hfW.image_subset hcpt ((hWL.subset_of_closure_inter_subset himg
      ⟨p, ⟨hpW, hpL⟩, hp⟩ ?_).trans (image_mono ball_subset_closedBall))
    rintro q ⟨hq, -, hqL⟩
    exact hin q (closure_minimal (image_mono ball_subset_closedBall) hcpt.isClosed hq) hqL

end FloerAnalysis
