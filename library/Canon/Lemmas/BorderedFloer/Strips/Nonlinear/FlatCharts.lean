/-
Coordinates of a bordered diagram in which the curves are straight lines.
-/
import Canon.Lemmas.BorderedFloer.CurveRegularity
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Flat charts

A smooth chart of the surface off the puncture is flat when each of the two sets of curves either
misses it or is an axis in it: the lower set the real one, the upper set the imaginary one.  Every
point other than the puncture has such charts, so differences of coordinates give an exponential
map for which the curves are totally geodesic.

## Main definitions

* `BorderedFloer.Strips.IsFlatChart`: flat charts.

## Main results

* `BorderedFloer.Strips.exists_isFlatChart`: flat charts inside any open set.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- A smooth chart off the puncture in which the lower set is the real axis or absent, and the
upper set the imaginary axis or absent. -/
structure IsFlatChart (c : OpenPartialHomeomorph H.Surface ℂ) : Prop where
  /-- The chart is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source
  /-- Its inverse is smooth. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target
  /-- The puncture is outside. -/
  puncture_notMem : H.puncture ∉ c.source
  /-- The lower set is the real axis or absent. -/
  alpha : Disjoint c.source H.alphaSet ∨ ∀ a ∈ c.source, a ∈ H.alphaSet ↔ (c a).im = 0
  /-- The upper set is the imaginary axis or absent. -/
  beta : Disjoint c.source H.betaSet ∨ ∀ a ∈ c.source, a ∈ H.betaSet ↔ (c a).re = 0

/-- A flat chart restricted to an open set is flat. -/
theorem IsFlatChart.restrOpen {c : OpenPartialHomeomorph H.Surface ℂ} (hc : IsFlatChart H c)
    {U : Set H.Surface} (hU : IsOpen U) : IsFlatChart H (c.restrOpen U hU) where
  smooth := hc.smooth.mono inter_subset_left
  smooth_symm := hc.smooth_symm.mono inter_subset_left
  puncture_notMem h := hc.puncture_notMem h.1
  alpha := hc.alpha.imp (fun h => h.mono_left inter_subset_left) fun h a ha => h a ha.1
  beta := hc.beta.imp (fun h => h.mono_left inter_subset_left) fun h a ha => h a ha.1

/-- A smooth change of the coordinates of a chart at a point gives a smooth chart about it. -/
theorem exists_chart_of_coords {a : H.Surface} {G : OpenPartialHomeomorph ℂ ℂ}
    (h0 : (0 : ℂ) ∈ G.source) (hG0 : G 0 = chartAt ℂ a a) (hGs : ContDiffOn ℝ ∞ G G.source)
    (hGs' : ContDiffOn ℝ ∞ G.symm G.target) {U : Set H.Surface} (hU : IsOpen U) (ha : a ∈ U) :
    ∃ c : OpenPartialHomeomorph H.Surface ℂ, a ∈ c.source ∧ c.source ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target ∧
      ∀ b ∈ c.source, c b ∈ G.source ∧ (chartAt ℂ a).symm (G (c b)) = b := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set φ := chartAt ℂ a with hφ
  refine ⟨(φ.trans G.symm).restrOpen U hU, ⟨⟨mem_chart_source ℂ a, ?_⟩, ha⟩,
    inter_subset_right, ?_, ?_, fun b hb => ⟨G.map_target hb.1.2, ?_⟩⟩
  · show φ a ∈ G.target
    exact hG0 ▸ G.map_source h0
  · exact hGs'.contMDiffOn.comp ((contMDiffOn_chart (x := a)).mono fun b hb => hb.1.1)
      fun b hb => hb.1.2
  · exact (contMDiffOn_chart_symm (x := a)).comp (hGs.contMDiffOn.mono fun z hz => hz.1.1)
      fun z hz => hz.1.2
  · show φ.symm (G (G.symm (φ b))) = b
    rw [G.right_inv (x := φ b) hb.1.2, φ.left_inv hb.1.1]

/-- About a crossing the two sets are the two axes of smooth coordinates. -/
theorem exists_crossingCoords {a : H.Surface} (hα : a ∈ H.alphaSet) (hβ : a ∈ H.betaSet) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ, (0 : ℂ) ∈ G.source ∧ G 0 = chartAt ℂ a a ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ((chartAt ℂ a).symm (G z) ∈ H.alphaSet ↔ z.im = 0) ∧
        ((chartAt ℂ a).symm (G z) ∈ H.betaSet ↔ z.re = 0) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hne : a ≠ H.puncture := fun e => Set.disjoint_left.1 (H.circle_spec.1
    (mem_iUnion.1 hβ).choose).2 (mem_iUnion.1 hβ).choose_spec (e ▸ H.endChart_spec.1)
  obtain ⟨i, s, rfl⟩ := DomainFiniteness.exists_alphaCurve H hα hne
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hβ
  obtain ⟨hemb, hsm⟩ := DomainFiniteness.alphaCurve_spec H i
  have hb := (H.circle_spec.1 j).1
  set φ := chartAt ℂ (DomainFiniteness.alphaCurve H i s) with hφ
  set γ := fun θ : ℝ => φ (DomainFiniteness.alphaCurve H i (s * Circle.exp θ)) with hγ
  set δ := fun θ : ℝ => φ (H.beta j (t * Circle.exp θ)) with hδ
  have hev : ∀ {c : Circle → H.Surface} {r : Circle}, Continuous c →
      (∀ᶠ r' in 𝓝 r, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c r') →
      c r = DomainFiniteness.alphaCurve H i s →
      ∀ᶠ θ : ℝ in 𝓝 0, ContDiffAt ℝ ∞ (fun θ : ℝ => φ (c (r * Circle.exp θ))) θ := by
    intro c r hcc hcs hcr
    have hrot : Tendsto (fun θ : ℝ => r * Circle.exp θ) (𝓝 0) (𝓝 r) :=
      (by fun_prop : Continuous fun θ : ℝ => r * Circle.exp θ).tendsto' 0 r (by simp)
    filter_upwards [hrot.eventually hcs, (hcc.tendsto r).comp hrot |>.eventually
      (φ.open_source.eventually_mem (hcr ▸ mem_chart_source ℂ _))] with θ hθ hθφ
    exact contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hθφ).comp θ
        (hθ.comp θ ((contMDiff_const.mul contMDiff_circleExp) θ)))
  obtain ⟨W, hW, hWo, hW0⟩ := eventually_nhds_iff.1 ((hev hemb.continuous
    ((hemb.continuous.continuousAt.eventually_ne hne).mono fun r hr => (hsm r hr).1) rfl).and
    (hev hb.isEmbedding.continuous (Eventually.of_forall fun r => hb.contMDiff r) ht))
  have hind : (conj (deriv γ 0) * deriv δ 0).im ≠ 0 := by
    have h : deriv γ 0 = velocity (DomainFiniteness.alphaCurve H i) s := rfl
    have h' : deriv δ 0 = velocity (H.beta j) t := by
      simp only [velocity, hδ, hφ, ht]
    rw [h, h']
    rcases i with i | i
    · exact H.transverse.1 i j s t ht.symm
    · exact H.transverse.2 i j s t ht.symm
  obtain ⟨G, hG0, hG, hline, hGs, hGs'⟩ :=
    FloerAnalysis.TorusChart.exists_curvesStraightening hWo hW0
      (fun θ hθ => (hW θ hθ).1.contDiffWithinAt) (fun θ hθ => (hW θ hθ).2.contDiffWithinAt)
      (by simp [ht]) hind
  have hG' : G 0 = φ (DomainFiniteness.alphaCurve H i s) := by simpa [hγ] using hG
  have h1 := FloerAnalysis.TorusChart.eventually_mem_range_iff hemb.continuous hemb.injective s
    hG0 hG' (u := 1) (by simp) (hline.mono fun θ hθ => by simpa [hγ] using hθ.1)
  have h2 := FloerAnalysis.TorusChart.eventually_mem_range_iff hb.isEmbedding.continuous
    hb.isEmbedding.injective t hG0 (by rw [ht]; exact hG') (u := Complex.I) Complex.norm_I
    (hline.mono fun θ hθ => by simpa [hδ, ht] using hθ.2)
  have hGc : Tendsto (φ.symm ∘ G) (𝓝 0) (𝓝 (DomainFiniteness.alphaCurve H i s)) := by
    have h := (φ.symm.continuousAt (x := G 0) (by
      rw [hG']; exact φ.map_source (mem_chart_source ℂ _))).tendsto.comp
      (G.continuousAt hG0).tendsto
    rwa [hG', φ.left_inv (mem_chart_source ℂ _)] at h
  refine ⟨G, hG0, hG', hGs, hGs', ?_⟩
  filter_upwards [h1, h2, hGc.eventually
    (DomainFiniteness.eventually_mem_range_alphaCurve H hne (mem_range_self s)),
    hGc.eventually (DomainFiniteness.eventually_mem_range_beta H ⟨t, ht⟩)] with z hz1 hz2 hza hzb
  rw [ht] at hz2
  simp only [Function.comp_apply] at hza hzb
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hz1.1 (hza h)
    simp
  · have hm := hz1.2 ⟨z.re, by apply Complex.ext <;> simp [h]⟩
    rcases i with i | i
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, hm⟩))
    · exact Or.inr (mem_iUnion.2 ⟨i, hm⟩)
  · obtain ⟨a, rfl⟩ := hz2.1 (hzb h)
    simp
  · exact mem_iUnion.2 ⟨j, hz2.2 ⟨z.im, by apply Complex.ext <;> simp [h]⟩⟩

/-- **Flat charts.**  Every point other than the puncture has a flat chart inside any of its open
neighbourhoods. -/
theorem exists_isFlatChart {a : H.Surface} (hne : a ≠ H.puncture) {U : Set H.Surface}
    (hU : IsOpen U) (ha : a ∈ U) :
    ∃ c : OpenPartialHomeomorph H.Surface ℂ, a ∈ c.source ∧ c.source ⊆ U ∧ IsFlatChart H c := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hA := (DomainFiniteness.isClosed_alphaSet H).isOpen_compl
  have hB := (DomainFiniteness.isClosed_betaSet H).isOpen_compl
  have hP : IsOpen ({H.puncture}ᶜ : Set H.Surface) := isOpen_compl_singleton
  by_cases hα : a ∈ H.alphaSet <;> by_cases hβ : a ∈ H.betaSet
  · obtain ⟨G, h0, hG0, hGs, hGs', hev⟩ := exists_crossingCoords hα hβ
    obtain ⟨O, hO, hOo, hO0⟩ := eventually_nhds_iff.1 hev
    obtain ⟨c, hac, hcU, hc, hc', hcG⟩ := exists_chart_of_coords (G := G.restrOpen O hOo)
      ⟨h0, hO0⟩ hG0 (hGs.mono inter_subset_left) (hGs'.mono inter_subset_left) (hU.inter hP)
      ⟨ha, hne⟩
    refine ⟨c, hac, fun b hb => (hcU hb).1, hc, hc', fun h => (hcU h).2 rfl,
      Or.inr fun b hb => ?_, Or.inr fun b hb => ?_⟩
    · have h := (hO _ (hcG b hb).1.2).1
      rwa [show (chartAt ℂ a).symm (G (c b)) = b from (hcG b hb).2] at h
    · have h := (hO _ (hcG b hb).1.2).2
      rwa [show (chartAt ℂ a).symm (G (c b)) = b from (hcG b hb).2] at h
  · obtain ⟨G, h0, hG0, -, hGs, hGs', hT⟩ := CurveRegularity.exists_alphaCoords hα hne
    obtain ⟨c, hac, hcU, hc, hc', hcG⟩ := exists_chart_of_coords h0 hG0 hGs hGs'
      ((hU.inter hP).inter hB) ⟨⟨ha, hne⟩, hβ⟩
    refine ⟨c, hac, fun b hb => (hcU hb).1.1, hc, hc', fun h => (hcU h).1.2 rfl,
      Or.inr fun b hb => ?_, Or.inl (disjoint_left.2 fun b hb => (hcU hb).2)⟩
    have h := hT _ (hcG b hb).1
    rwa [(hcG b hb).2] at h
  · obtain ⟨G, h0, hG0, -, hGs, hGs', hT⟩ := CurveRegularity.exists_betaCoords hβ
    obtain ⟨c, hac, hcU, hc, hc', hcG⟩ := exists_chart_of_coords h0 hG0 hGs hGs'
      ((hU.inter hP).inter hA) ⟨⟨ha, hne⟩, hα⟩
    set m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero with hm
    refine ⟨c.transHomeomorph m, hac, fun b hb => (hcU hb).1.1, ?_, ?_, fun h => (hcU h).1.2 rfl,
      Or.inl (disjoint_left.2 fun b hb => (hcU hb).2), Or.inr fun b hb => ?_⟩
    · exact (contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn hc
    · exact hc'.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun z hz => hz
    · have h := hT _ (hcG b hb).1
      rw [(hcG b hb).2] at h
      rw [h]
      show (c b).im = 0 ↔ (Complex.I * c b).re = 0
      simp
  · set φ := chartAt ℂ a with hφ
    refine ⟨φ.restrOpen (((U ∩ {H.puncture}ᶜ) ∩ H.alphaSetᶜ) ∩ H.betaSetᶜ)
      (((hU.inter hP).inter hA).inter hB), ⟨mem_chart_source ℂ a, ⟨⟨ha, hne⟩, hα⟩, hβ⟩,
      fun b hb => hb.2.1.1.1, contMDiffOn_chart.mono inter_subset_left,
      contMDiffOn_chart_symm.mono inter_subset_left, fun h => h.2.1.1.2 rfl,
      Or.inl (disjoint_left.2 fun b hb => hb.2.1.2), Or.inl (disjoint_left.2 fun b hb => hb.2.2)⟩

end BorderedFloer.Strips
