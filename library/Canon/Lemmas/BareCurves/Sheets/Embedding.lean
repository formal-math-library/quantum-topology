/-
Holomorphic embeddings carry subharmonic functions over.
-/
import Canon.Lemmas.BareCurves.Sheets.Submean
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicRestrict

/-!
# Subharmonic functions and holomorphic embeddings

## Main results

* `BareCurves.Sheets.IsDisc.comp`: a holomorphic embedding carries coordinates to coordinates.
* `BareCurves.Sheets.IsSubmean.comp`: a subharmonic function composed with one is subharmonic.
* `BareCurves.Sheets.isSubmean_of_restrict`: being subharmonic is a local property.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Set TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]

/-- A coordinate is analytic in each chart. -/
theorem IsDisc.analyticAt [BorderedRiemannSurface S] {γ : ℂ → S} (hγ : IsDisc γ)
    {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) S)
    (h0 : γ 0 ∈ e.source) : AnalyticAt ℂ (fun z => toComplex (e (γ z))) 0 := by
  obtain ⟨-, e', he', g, hg, hg0, hγg⟩ := hγ
  have h1 := BorderedRiemannSurface.isHolomorphicInside e' he' e he
  have h2 : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e'.symm ≫ₕ e).source} ∈ 𝓝 (g 0) := by
    refine ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((e'.symm ≫ₕ e).open_source.preimage continuous_ofComplex)).mem_nhds ⟨hg0.1, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨hg0.2, ?_⟩
    rwa [hγg.self_of_nhds] at h0
  refine ((h1.analyticAt h2).comp hg).congr ?_
  filter_upwards [hγg] with z hz
  rw [hz]
  rfl

/-- An injective map that is analytic in a chart is a coordinate: its values are inside. -/
theorem isDisc_of_analyticAt {γ : ℂ → S} (hγ : ∃ U ∈ 𝓝 (0 : ℂ), InjOn γ U) (hc : ContinuousAt γ 0)
    {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) S)
    (h0 : γ 0 ∈ e.source) (h : AnalyticAt ℂ (fun z => toComplex (e (γ z))) 0) : IsDisc γ := by
  obtain ⟨U, hU, hinj⟩ := hγ
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ e.source := hc.eventually (e.open_source.mem_nhds h0)
  refine ⟨⟨U, hU, hinj⟩, e, he, _, h, ⟨?_, ?_⟩, ?_⟩
  · have h1 : 𝓝 (toComplex (e (γ 0))) ≤ map (fun z => toComplex (e (γ z))) (𝓝 0) := by
      refine h.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h2 => ?_
      have h3 : ∀ᶠ y in 𝓝 (0 : ℂ), y = 0 := by
        filter_upwards [h2, hs, hU] with y hy hy' hyU
        exact hinj hyU (mem_of_mem_nhds hU) (e.injOn hy' h0 (toComplex_injective hy))
      exact (NeBot.ne (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot)) (by
        rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_eventually]
        exact h3.mono fun y hy hy' => hy' hy)
    have h2 : {w : ℂ | 0 ≤ w.im} ∈ 𝓝 (toComplex (e (γ 0))) :=
      h1 (mem_map.2 (Eventually.of_forall fun z => (e (γ z)).2))
    have h3 := mem_interior_iff_mem_nhds.2 h2
    rwa [Complex.interior_setOfPred_le_im] at h3
  · show ofComplex (toComplex (e (γ 0))) ∈ e.target
    rw [ofComplex_toComplex]
    exact e.map_source h0
  · filter_upwards [hs] with z hz using (insideParam_toComplex hz).symm

/-- A function is subharmonic at a point if its restriction to an open set is. -/
theorem isSubmean_of_restrict [BorderedRiemannSurface S] {O : Opens S} {s : S → ℝ} {p : O}
    (h : IsSubmean (fun q : O => s q) p) : IsSubmean s (p : S) := by
  classical
  intro γ hγ h0
  have hc : ContinuousAt γ 0 := hγ.continuousAt.self_of_nhds
  have hO : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ O := hc.eventually (O.isOpen.mem_nhds (h0 ▸ p.2))
  let γ' : ℂ → O := fun z => if hz : γ z ∈ O then ⟨γ z, hz⟩ else p
  have hγ' {z : ℂ} (hz : γ z ∈ O) : (γ' z : S) = γ z := by simp [γ', hz]
  have h0' : γ' 0 = p := Subtype.ext ((hγ' (h0 ▸ p.2)).trans h0)
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (γ' z : S) = γ z := hO.mono fun z hz => hγ' hz
  have hp : (p : S) ∈ (chartAt (EuclideanHalfSpace 2) (p : S)).source := mem_chart_source _ _
  have hd : IsDisc γ' := by
    obtain ⟨⟨U, hU, hinj⟩, -⟩ := id hγ
    refine isDisc_of_analyticAt (e := chartAt (EuclideanHalfSpace 2) p)
      ⟨_, inter_mem hU hO, fun x hx y hy hxy => hinj hx.1 hy.1 ?_⟩ ?_ (chart_mem_atlas _ _)
      (h0' ▸ mem_chart_source _ _)
      ((hγ.analyticAt (chart_mem_atlas _ (p : S)) (h0 ▸ hp)).congr ?_)
    · rw [← hγ' hx.2, ← hγ' hy.2, hxy]
    · rw [ContinuousAt, tendsto_subtype_rng]
      exact (hc.congr (hev.mono fun z hz => hz.symm)).tendsto
    · filter_upwards [hev] with z hz
      show _ = toComplex (chartAt (EuclideanHalfSpace 2) (p : S) (γ' z : S))
      rw [hz]
  exact (h γ' hd h0').congr (hev.mono fun z hz => congrArg s hz)

variable [BorderedRiemannSurface S] {O : Opens S} {ψ : S → T}
  (hψ : IsOpenEmbedding fun p : O => ψ p) (hψ' : IsHolomorphic fun p : O => ψ p)

include hψ hψ'

/-- A holomorphic embedding carries coordinates to coordinates. -/
theorem IsDisc.comp {γ : ℂ → S} (hγ : IsDisc γ) (h0 : γ 0 ∈ O) : IsDisc (ψ ∘ γ) := by
  have hc : ContinuousAt γ 0 := hγ.continuousAt.self_of_nhds
  have hO : ∀ᶠ z in 𝓝 (0 : ℂ), γ z ∈ O := hc.eventually (O.isOpen.mem_nhds h0)
  have hψc : ContinuousOn ψ O := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
  have hψ0 : ContinuousAt ψ (γ 0) := hψc.continuousAt (O.isOpen.mem_nhds h0)
  set e := chartAt (EuclideanHalfSpace 2) (γ 0)
  set e' := chartAt (EuclideanHalfSpace 2) (ψ (γ 0))
  have he : γ 0 ∈ e.source := mem_chart_source _ _
  have he' : ψ (γ 0) ∈ e'.source := mem_chart_source _ _
  have hγe := hγ.analyticAt (chart_mem_atlas _ (γ 0)) he
  obtain ⟨⟨U, hU, hinj⟩, -⟩ := id hγ
  have hi : 0 < (toComplex (e (γ 0))).im := by
    obtain ⟨-, c, hc, g, -, hg0, hγg⟩ := hγ
    have h1 : γ 0 ∈ (𝓡∂ 2).interior S := by
      rw [hγg.self_of_nhds]
      exact insideParam_mem_interior hc hg0
    exact (isInteriorPoint_iff (chart_mem_atlas _ (γ 0)) he).1 h1
  refine isDisc_of_analyticAt (e := e') ⟨_, inter_mem hU hO, fun x hx y hy hxy => ?_⟩
    (ContinuousAt.comp hψ0 hc) (chart_mem_atlas _ _) he' ?_
  · exact hinj hx.1 hy.1 (congrArg Subtype.val
      (hψ.injective (a₁ := ⟨γ x, hx.2⟩) (a₂ := ⟨γ y, hy.2⟩) hxy))
  -- the embedding in the two charts
  let x₀ : O := ⟨γ 0, h0⟩
  have h1 := hψ'.2 _ (chart_mem_atlas (EuclideanHalfSpace 2) x₀) e' (chart_mem_atlas _ _)
  set c := chartAt (EuclideanHalfSpace 2) x₀
  have hcs : ∀ v ∈ c.target, ((c.symm v : O) : S) = e.symm v := fun v hv =>
    SkeinCount.subtypeRestr_symm_coe x₀ hv
  have hcx : c x₀ = e (γ 0) := rfl
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ x₀
  have h2 : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ c.target ∩ c.symm ⁻¹'
      ((fun p : O => ψ p) ⁻¹' e'.source)} ∈ 𝓝 (toComplex (e (γ 0))) := by
    refine ((isOpen_lt continuous_const Complex.continuous_im).inter ((c.isOpen_inter_preimage_symm
      (e'.open_source.preimage hψ.continuous)).preimage continuous_ofComplex)).mem_nhds ⟨hi, ?_⟩
    rw [mem_preimage, ofComplex_toComplex, ← hcx]
    refine ⟨c.map_source hx₀, ?_⟩
    rw [mem_preimage, c.left_inv hx₀]
    exact he'
  refine (AnalyticAt.comp (f := fun z => toComplex (e (γ z))) (h1.analyticAt h2) hγe).congr ?_
  filter_upwards [hγe.continuousAt.eventually h2, hc.eventually (e.open_source.mem_nhds he)] with z
    hz hz'
  have h4 : ofComplex (toComplex (e (γ z))) ∈ c.target := hz.2.1
  rw [ofComplex_toComplex] at h4
  simp only [Function.comp_apply, ofComplex_toComplex]
  rw [hcs _ h4, e.left_inv hz']

/-- A subharmonic function composed with a holomorphic embedding is subharmonic. -/
theorem IsSubmean.comp {s : T → ℝ} {p : S} (h : IsSubmean s (ψ p)) (hp : p ∈ O) :
    IsSubmean (s ∘ ψ) p := by
  rintro γ hγ rfl
  exact h _ (hγ.comp hψ hψ' hp) rfl

end BareCurves.Sheets
