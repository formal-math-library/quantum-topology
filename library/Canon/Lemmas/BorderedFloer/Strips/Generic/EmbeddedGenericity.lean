/-
Charts of the spaces of embedded curves for a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.EmbeddedChart
import Canon.Lemmas.BorderedFloer.Strips.Generic.Pieces
import Canon.Lemmas.BorderedFloer.Strips.Generic.StoryModel
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumModel
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveBelowRadius
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelSurjectivity

/-!
# Generic charts at embedded curves

At an embedded curve the piece of the model at the curve has index that of the class, by the
adjunction.  So for the structures of a dense `G_δ` set every space of tautological maps of the
embedded curves of a class of index `m` is a manifold of dimension `m`, and at those of index one
the kernels of all models centred at a curve move by translation.

## Main results

* `BorderedFloer.Strips.IsGoodMap`: the property of the generic maps.
* `BorderedFloer.Strips.exists_goodPiece`: pieces for it.
* `BorderedFloer.Strips.exists_isGδ_dense_goodMaps`: genericity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

namespace BorderedFloer.Strips

/-- A chart of a set at a point is one of every set that agrees with it near the point. -/
theorem exists_chart_of_eventually_mem_iff {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    {S S' : Set M} {w : M} (hw : w ∈ S) (hw' : w ∈ S') (h : ∀ᶠ z in 𝓝 w, z ∈ S' ↔ z ∈ S)
    (hchart : ∃ e : OpenPartialHomeomorph S E, ⟨w, hw⟩ ∈ e.source) :
    ∃ e : OpenPartialHomeomorph S' E, ⟨w, hw'⟩ ∈ e.source := by
  classical
  obtain ⟨e, he⟩ := hchart
  obtain ⟨U, hUsub, hU, hwU⟩ := eventually_nhds_iff.1 h
  let f : S' → S := fun z => if hz : (z : M) ∈ S then ⟨z, hz⟩ else ⟨w, hw⟩
  let g : S → S' := fun z => if hz : (z : M) ∈ S' then ⟨z, hz⟩ else ⟨w, hw'⟩
  have hf : ∀ z : S', (z : M) ∈ U → (f z : M) = z := fun z hz => by
    simp [f, (hUsub _ hz).1 z.2]
  have hg : ∀ z : S, (z : M) ∈ U → (g z : M) = z := fun z hz => by
    simp [g, (hUsub _ hz).2 z.2]
  let T : OpenPartialHomeomorph S' S :=
    { toFun := f
      invFun := g
      source := {z | (z : M) ∈ U}
      target := {z | (z : M) ∈ U}
      map_source' := fun z hz => by simpa [hf z hz] using hz
      map_target' := fun z hz => by simpa [hg z hz] using hz
      left_inv' := fun z hz => Subtype.ext (by
        rw [hg _ (by simpa [hf z hz] using hz), hf z hz])
      right_inv' := fun z hz => Subtype.ext (by
        rw [hf _ (by simpa [hg z hz] using hz), hg z hz])
      open_source := hU.preimage continuous_subtype_val
      open_target := hU.preimage continuous_subtype_val
      continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (continuous_subtype_val.continuousOn.congr fun z hz => hf z hz)
      continuousOn_invFun := Topology.IsInducing.subtypeVal.continuousOn_iff.2
        (continuous_subtype_val.continuousOn.congr fun z hz => hg z hz) }
  refine ⟨T.trans e, hwU, ?_⟩
  show f ⟨w, hw'⟩ ∈ e.source
  rwa [show f ⟨w, hw'⟩ = ⟨w, hw⟩ from Subtype.ext (hf ⟨w, hw'⟩ hwU)]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- **Classes with a common map agree nearby.**  Near a map of two classes the maps of either are
those of the other, for all structures split over `V`. -/
theorem eventually_mem_tautMaps_iff {J J' : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {x y : H.Generator} {n n' : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H J x y n ρs) (hw' : w ∈ tautMaps H J' x y n' ρs) :
    ∀ᶠ z in 𝓝 w, ∀ K : H.structuresSplitOver V,
      z ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs ↔
        z ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs := by
  filter_upwards [eventually_mem_tautMaps hw hJ, eventually_mem_tautMaps hw' hJ'] with z h h' K
  exact ⟨h _ n' ρs K.2, h' _ n ρs K.2⟩

/-- **A good map** of a generic structure: in every class of index `m` containing it the space of
tautological maps has a chart in `ℝ^m` there, and for `m = 1` the kernels of the models centred at
a curve of the map move by translation. -/
def IsGoodMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ) (K : H.structuresSplitOver V)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∀ n : H.Surface → ℤ, H.embeddedIndex x y n ρs = m →
    ∀ hw : w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs,
      (∃ e : OpenPartialHomeomorph (tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs)
        (EuclideanSpace ℝ (Fin m)), ⟨w, hw⟩ ∈ e.source) ∧
      (m = 1 → MovesByTranslation
        (fun K' : H.structuresSplitOver V =>
          tautMaps H (K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) p K w)

open Linear in
/-- **The pieces.**  At the tautological map of an embedded curve of index `m` some piece of zeros
makes, wherever all of it is regular, the nearby maps good. -/
theorem exists_goodPiece {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) {W : H.Surface → ℂ}
    (hW : IsAngularField H W) (hg : 0 < H.genus)
    (K₀ : H.structuresSplitOver V) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {m : ℕ}
    (hm : H.embeddedIndex x y n ρs = m)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H (K₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : SecondCountableTopology W') (_ : RegularSpace W')
      (_ : T0Space W') (piece : H.structuresSplitOver V → Set W')
      (Reg : H.structuresSplitOver V → W' → Prop),
      TR.IsSeqCompactFamily piece ∧ TR.IsRegularityOpen piece Reg ∧
      (∀ K, ∀ η ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N₀ ∈ 𝓝 η,
        ∀ {l : ℕ} (Y : Fin l → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ η' ∈ piece K ∩ N₀,
          TR.IsNullSingularAt piece Reg (directionFamily K Y) η') ∧
      ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (K₀, w),
        (∃ n', H.embeddedIndex x y n' ρs = m ∧
          q.2 ∈ tautMaps H (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs) →
          (∀ η ∈ piece q.1, Reg q.1 η) → IsGoodMap p x y ρs m q.1 q.2 := by
  obtain ⟨X, tX, cX, Pm, Pp, E, u, v, hc, hn, hT⟩ := hw
  have hwS : w ∈ tautMaps H (K₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs :=
    ⟨X, tX, cX, Pm, Pp, E, u, v, hc, hn, hT⟩
  have hs := isSimpleCurve_of_isCurve hc
  have := hs.source.1
  have := hs.source.2
  obtain ⟨ι, _, M, s, hsm, hcentre, hsep, hE, hord, -, hfield, δ, η₀, hδ, hη₀, hclose⟩ :=
    hs.exists_branchModel K₀ hV hW
  obtain ⟨ξ, hcurve, hdec, hξ, hread, hdom, hdom'⟩ :=
    M.exists_section_below_radius (p := p) hs K₀.2 hδ hη₀ hclose hp hp'
  have hv := hs.isStripMap
  have hbd := hc.boundary
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hfib := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hdec i).smooth)
    fun i q hq => (hξ i q hq).2.trans_lt hδ2
  have hL' := SourceCover.isFrame_valueFrame hv (M.isFrame hbd hv) hfib
  refine (M.exists_branchedSystem hv hbd hord hs.ncard_bot hp hp').elim fun hL₀ _ => ?_
  -- the index
  have hindex := M.index_operator_add_finrank_eq_levelWeight hv hbd hs hV K₀.2 hn hW hg hord
    (by simp) hfield hp hp' hδ hdec hδ2 (fun i q hq => (hξ i q hq).2) hdom' hL'
  rw [← embeddedIndex_eq_levelWeight hc hn hV K₀.2 hW, hm,
    M.index_operator_eq_centre hv hbd hp hp' hδ hdec hδ2 (fun i q hq => (hξ i q hq).2) hdom' hL'
      hL₀] at hindex
  -- the directions
  obtain ⟨m₀, Y₀, hsurj⟩ := M.exists_directions_surjective
    (ContinuousLinearMap.id ℝ M.data.Parameter) hs rfl hVc hp hp' hδ ξ hcurve hdec
    (fun i q hq => (hξ i q hq).2) hread hdom' hL'
  refine Exists.elim (M.exists_embeddedPiece hc hn hT hV hW hord hsm hcentre hsep hE hδ hη₀ hclose
    hp hp' ξ hcurve hdec hξ hread hdom hdom' hL₀ hL' (m := m) (by exact_mod_cast hindex) Y₀ hsurj
    (Good := IsGoodMap p x y ρs m) ?_) fun W' h => ?_
  rotate_left
  · obtain ⟨i₁, i₂, i₃, i₄, piece, Reg, h1, h2, h3, h4⟩ := h
    refine ⟨W', i₁, i₂, i₃, i₄, piece, Reg, h1, h2, h3, ?_⟩
    filter_upwards [h4, (continuous_snd.tendsto _).eventually (eventually_mem_tautMaps hwS K₀.2)]
      with q hq hcl ⟨n', _, hq'⟩ hreg using hq (hcl _ n' ρs q.1.2 hq') hreg
  intro O Φ hO hO₀ hΦc hfacts F D Λ Sol K η hη h0 hsurj' hfin hmem hlift hS hchart n' hn' hw'
  have hiff := eventually_mem_tautMaps_iff K.2 K.2 hS hw'
  have hcont : ContinuousAt (fun z => Φ (Λ z)) η :=
    (hΦc.continuousAt (hO.mem_nhds hη)).comp Λ.continuous.continuousAt
  refine ⟨exists_chart_of_eventually_mem_iff hS hw' (hiff.mono fun z hz => hz K) hchart,
    fun h1' => ?_⟩
  subst h1'
  have hPm : Pm.ncard = H.genus := hs.ncard_bot
  have h34 : (0 : ℝ) ≤ 3 * δ / 4 := by linarith [hδ.pos]
  have h34' : 3 * δ / 4 < δ := by linarith [hδ.pos]
  intro X₁ _ _ _ _ P₁ _ _ J₁ U₁ p₁ u₁ v₁ Pm₁ Pp₁ E₁ ι₁ κ₁ _ _ M₁ x₁ y₁ ρs₁
    hc₁
  refine M.movesByTranslation_of_regular (Φ := fun z => Φ (Λ z))
    (Sol := fun K' : H.structuresSplitOver V =>
      tautMaps H (K' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n' ρs) hp hp' hv hbd hPm
    (fun q hq => hc.punctures.2.1 (.inr hq)) hL' hδ h34 h34'
    (hfacts _ hη).2.1 (hfacts _ hη).2.2.2 (hfacts _ hη).2.2.1 h0 hsurj'
    ?_ hcont ?_ ?_ ?_ ?_ ?_ ?_ M₁ hc₁
  · filter_upwards [Λ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hη)] with z hz
    exact (hfacts _ hz).1
  · filter_upwards [hmem, (hcont.tendsto.comp (continuous_snd.tendsto (K, η))).eventually hiff]
      with a ha hi h0'
    exact (hi a.1).2 (ha h0')
  · intro ε hε
    filter_upwards [hlift ε hε, (continuous_snd.tendsto (K, Φ (Λ η))).eventually hiff]
      with q hq hi hq'
    exact hq ((hi q.1).1 hq')
  · exact fun τ a ha => translate_mem_tautMaps τ a ha
  · exact fun a ha => exists_ne_of_mem_tautMaps (by rw [hn']; norm_num) ha
  · exact hw'
  · exact exists_chart_of_eventually_mem_iff hS hw' (hiff.mono fun z hz => hz K) hchart

/-- **Genericity.**  For a dense `G_δ` set of the structures split over `V` all tautological maps
of embedded curves are good. -/
theorem exists_isGδ_dense_goodMaps {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) {W : H.Surface → ℂ}
    (hW : IsAngularField H W) (hg : 0 < H.genus) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧
      ∀ K ∈ G, ∀ (x y : H.Generator) (n : H.Surface → ℤ)
        (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ),
        H.embeddedIndex x y n ρs = m →
          ∀ w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs,
            IsGoodMap p x y ρs m K w := by
  have := finite_generators (H := H)
  have := secondCountableTopology_symmetricProduct (H := H)
  obtain ⟨G, hG, hGd, hgood⟩ := exists_isGδ_dense_of_pieces (V := V)
    (fun (i : H.Generator × H.Generator × List (Finset (Fin (4 * k) × Fin (4 * k))) × ℕ)
        (K : H.structuresSplitOver V) =>
      {w | ∃ n', H.embeddedIndex i.1 i.2.1 n' i.2.2.1 = i.2.2.2 ∧
        w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) i.1 i.2.1 n' i.2.2.1})
    (fun i K w => IsGoodMap p i.1 i.2.1 i.2.2.1 i.2.2.2 K w)
    fun i K w ⟨n, hm, hw⟩ => exists_goodPiece hp hp' hV hVc hW hg K hm hw
  exact ⟨G, hG, hGd, fun K hK x y n ρs m hm w hw => hgood K hK (x, y, ρs, m) w ⟨n, hm, hw⟩⟩

end BorderedFloer.Strips
