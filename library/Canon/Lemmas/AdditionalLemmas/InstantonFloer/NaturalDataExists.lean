import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcFrameAt
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcFrameGluing
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcTube
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.CircleTube
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.EndFrameExists
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.StraightDisc
import Canon.Lemmas.AdditionalLemmas.Manifold.FrameAlongArc
import Canon.Lemmas.AdditionalLemmas.Manifold.StraightCoordinates

/-!
# Natural data exist

## Main result

* `AdditionalLemmas.exists_naturalData`: there are discs at the base points of all based links, and tubes
  along the arcs and the closed components of all cobordisms, as `InstantonFloer.NaturalData` asks.
-/

open Set Filter Topology Metric InstantonFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- **Natural data exist.** -/
theorem exists_naturalData : Nonempty NaturalData := by
  choose ψ hψ m hm hp hp0 hL hn ht hd using exists_straightDisc
  let δ (X : BasedLink) (z : ℂ) : X.Y := (ψ X).symm !₂[0, z.re, z.im]
  refine nonempty_naturalData (fun X z => δ X (radialSqueeze (m X) z))
    (fun X => (hd X _ fun _ => rfl).1) (fun X => (hd X _ fun _ => rfl).2)
    (fun {X₁ X₀} c U hU hcU => ?_) exists_isCircleTube
  obtain ⟨O, V, hO, hcO, hV, hVn⟩ := c.smooth_normal
  have hVs (t) : ∀ᶠ y in 𝓝 (c.arc t), ContMDiffAt (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (3 + 1)) c.W)) y := by
    filter_upwards [hO.mem_nhds (hcO (mem_range_self t))] with y hy
    exact hV.contMDiffAt (hO.mem_nhds hy)
  have hr (X) : 0 ≤ (m X)⁻¹ := (inv_pos.2 (hm X)).le
  have hδc (X) : ContinuousOn (δ X) (closedBall 0 (m X)⁻¹) := by
    have h : Continuous fun z : ℂ => !₂[0, z.re, z.im] := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      exacts [continuous_const, Complex.continuous_re, Complex.continuous_im]
    exact (ψ X).continuousOn_symm.comp h.continuousOn fun z hz =>
      ht X z (mem_closedBall_zero_iff.1 hz)
  have hδ0 (X) : δ X 0 = X.basepoint := by
    have h : !₂[(0 : ℝ), (0 : ℂ).re, (0 : ℂ).im] = ψ X X.basepoint := by
      rw [hp0]
      ext i
      fin_cases i <;> simp
    exact (congrArg (ψ X).symm h).trans ((ψ X).left_inv (hp X))
  have hδL (X) (z : ℂ) (hz : ‖z‖ ≤ (m X)⁻¹) (h : δ X z ∈ X.link) : z = 0 := by
    have h1 := (hL X _ ((ψ X).map_target (ht X z hz))).1 h
    rw [(ψ X).right_inv (ht X z hz)] at h1
    exact Complex.ext h1.1 h1.2
  obtain ⟨f₁, h₁, h₁'⟩ := exists_isEndFrame_bottom c hVs hVn (hψ X₁) (hp X₁) (hp0 X₁) (hL X₁)
    (hn X₁) (hr X₁) (ht X₁)
  obtain ⟨f₀, h₀, h₀'⟩ := exists_isEndFrame_top c hVs hVn (hψ X₀) (hp X₀) (hp0 X₀) (hL X₀)
    (hn X₀) (hr X₀) (ht X₀)
  have hZ (g : c.W → EuclideanSpace ℝ (Fin (3 + 1))) (t)
      (hg : IsFrameAt c.surface (range c.arc) V g (c.arc t)) :
      ∀ᶠ y in 𝓝 (c.arc t), g y 2 = 0 → g y 3 = 0 →
        y ∈ c.surface ∧ (g y 1 = 0 → y ∈ range c.arc) := by
    obtain ⟨φ, hφ, htφ, h⟩ := c.isSmooth_arc t
    exact eventually_mem_of_straight hφ htφ (fun y hy => (h y hy).1) (fun y hy => (h y hy).2)
      (mem_range_self t) hg.contMDiffAt hg.surface (hg.curve.mono fun y hy hyA => by
        rw [hy hyA]
        simp [axisPoint]) hg.injective
  have hint (t) (h0 : 0 < t) (h1 : t < 1) : (𝓡∂ (3 + 1)).IsInteriorPoint (c.arc t) := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => c.arc_not_mem_range_incl t h0 h1 (c.range_incl.symm.subset h)
  have hincl : Function.Injective c.incl := c.isClosedEmbedding.injective
  have hends (t) (h : c.arc t ∈ range c.incl) : t = 0 ∨ t = 1 := by
    by_contra! h1
    exact c.arc_not_mem_range_incl t (unitInterval.pos_iff_ne_zero.2 h1.1)
      (unitInterval.lt_one_iff_ne_one.2 h1.2) h
  have h1c : IsCompact ((fun z => c.incl (.inl (δ X₁ z))) '' closedBall 0 (m X₁)⁻¹) :=
    (isCompact_closedBall 0 _).image_of_continuousOn
      ((c.isClosedEmbedding.continuous.comp continuous_inl).comp_continuousOn (hδc X₁))
  have h0c : IsCompact ((fun z => c.incl (.inr (δ X₀ z))) '' closedBall 0 (m X₀)⁻¹) :=
    (isCompact_closedBall 0 _).image_of_continuousOn
      ((c.isClosedEmbedding.continuous.comp continuous_inr).comp_continuousOn (hδc X₀))
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_isFrameAt_along c.arc.continuous c.isEmbedding_arc.injective
    (fun t => mem_range_self t) hint hZ (fun t h0 h1 => exists_isFrameAt_arc c hVs hVn h0 h1)
    h1c.isClosed h0c.isClosed
    (disjoint_left.2 (by
      rintro _ ⟨z, -, rfl⟩ ⟨w, -, h⟩
      exact Sum.inr_ne_inl (hincl h)))
    (by
      rintro t ⟨z, -, h⟩
      refine (hends t ⟨_, h⟩).resolve_right fun h1 => ?_
      rw [h1, c.arc.target] at h
      exact Sum.inl_ne_inr (hincl h))
    (by
      rintro t ⟨z, -, h⟩
      refine (hends t ⟨_, h⟩).resolve_left fun h1 => ?_
      rw [h1, c.arc.source] at h
      exact Sum.inr_ne_inl (hincl h)) h₁' h₀' (by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨(h₀.contMDiffAt.self_of_nhdsSet _ ⟨z, hz, rfl⟩).continuousAt, ?_⟩
      simpa using congrArg (fun y => y 0) (h₀.apply z (mem_closedBall_zero_iff.1 hz))) (by
      have h1 : ∀ᶠ w in 𝓝 (c.arc 1), f₀ w 0 = 0 → w ∈ range c.incl :=
        (eventually_nhdsSet_iff_forall.1 h₀.boundary _ ⟨0, mem_closedBall_self (hr X₀), by
          rw [c.arc.target, ← hδ0 X₀]⟩).mono fun w hw => hw.2.1
      filter_upwards [(c.arc.continuous.tendsto 1).eventually h1, lt_mem_nhds zero_lt_one]
        with t ht ht0 h
      exact (hends t (ht h)).resolve_left ht0.ne')
  obtain ⟨g, hg⟩ := exists_isArcFrame_of_isFrameAt c (hr X₁) (hr X₀) (hδ0 X₁) (hδ0 X₀)
      (hδL X₁) (hδL X₀) h₁ h₀ hVn hf (fun t => hZ f t (hf t)) hf₁ hf₀
  exact exists_isArcTube_of_isArcFrame (hm X₁) (hm X₀) (hδc X₁) (hδc X₀) hg hU hcU

end AdditionalLemmas
