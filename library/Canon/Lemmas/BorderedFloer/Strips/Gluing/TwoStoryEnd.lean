/-
The two-story ends of a generic structure.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndOfClocks
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Endgame
import Canon.Lemmas.BorderedFloer.Strips.Generic.RegularModel
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenUnique
import Canon.Lemmas.BorderedFloer.Strips.Gluing.GluedFamily
import Canon.Lemmas.BorderedFloer.Strips.Gluing.LevelData

/-!
# The two-story ends of a generic structure

Where the spaces of tautological maps of index one are lines and their kernels move by
translation, both stories of a two-story end have regular models in one flat system, each of a
change radius below the radius of the other, and clocks that complete their derivatives.  So for
every long neck there is a normalised curve near the pair and only one, and the neighbourhoods of
the end are one end of the orbit space.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.exists_notMem_bottom`: a curve that is not constant.
* `BorderedFloer.Strips.IsTwoStoryNhds.exists_isEnd`: **the end**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

section

variable {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- A curve whose tautological map is not constant leaves the generator at `-∞`, and the genus is
positive. -/
theorem IsSimpleCurve.exists_notMem_bottom
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hw : IsTautological H Pm Pp u v w)
    (hne : ∃ z z', w z ≠ w z') : (∃ q, u q ∉ x.1) ∧ 0 < H.genus := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨q₀, hq₀, hnc⟩ := h.exists_not_eventually_const hJ hw hne
  have hfin : Pm.Finite := h.isStripMap.finite.subset subset_union_left
  refine ⟨?_, h.ncard_bot ▸ (ncard_pos hfin).2 ⟨q₀, hq₀⟩⟩
  by_contra! hall
  refine hnc ?_
  have hx : (x.1 \ {u q₀}).Finite := by
    rw [← h.asymptotic.1.2]
    exact (hfin.image u).sdiff
  filter_upwards [h.continuous.1.continuousAt.preimage_mem_nhds
    (hx.isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl)] with r hr
  by_contra hne'
  exact hr ⟨hall r, hne'⟩

end

-- unifying the two models with the glued statements is slow
set_option maxHeartbeats 800000 in
/-- **The end.**  Where the spaces of index one are lines and their kernels move by translation,
the neighbourhoods of a two-story end are one end. -/
theorem IsTwoStoryNhds.exists_isEnd {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (hJ : J ∈ H.structuresSplitOver V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hchart : ∀ (a b : H.Generator) (m : H.Surface → ℤ)
      (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex a b m ρ = 1 →
      ∀ w : tautMaps H J a b m ρ, ∃ Θ : OpenPartialHomeomorph (tautMaps H J a b m ρ)
        (EuclideanSpace ℝ (Fin 1)), w ∈ Θ.source)
    (hmv : ∀ (a b : H.Generator) (m : H.Surface → ℤ)
      (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex a b m ρ = 1 →
      ∀ w ∈ tautMaps H J a b m ρ, MovesByTranslation (fun K : H.structuresSplitOver V =>
        tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) a b m ρ) p ⟨J, hJ⟩ w)
    {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}
    (he : Topology.IsEmbedding e) {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {v : H.imageStoryEnds J x y n ρs → Fin 2 →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {N : H.imageStoryEnds J x y n ρs → ℝ → Set (Orbits.Space (tautMaps H J x y n ρs))}
    (hN : IsTwoStoryNhds J x y n ρs e v N) (s : H.imageStoryEnds J x y n ρs) :
    ∃ L, Orbits.IsEnd (N s) L := by
  obtain ⟨n₁, n₂, hsum, hi₁, hi₂, hm₁, hm₂, -, -⟩ := hN.stories s
  have hdisc₁ := eventually_translate_of_charts (by norm_num [hi₁]) (hchart _ _ _ _ hi₁)
  have hdisc₂ := eventually_translate_of_charts (by norm_num [hi₂]) (hchart _ _ _ _ hi₂)
  have hwne₁ := exists_ne_of_mem_tautMaps (by norm_num [hi₁]) hm₁
  have hwne₂ := exists_ne_of_mem_tautMaps (by norm_num [hi₂]) hm₂
  have hm₁' := hm₁
  have hm₂' := hm₂
  obtain ⟨X₁, _, _, Pm₁, Pp₁, E₁, u₁, v₁, hc₁, hn₁, hw₁⟩ := hm₁
  obtain ⟨X₂, _, _, Pm₂, Pp₂, E₂, u₂, v₂, hc₂, hn₂, hw₂⟩ := hm₂
  have := hc₁.source.1
  have := hc₁.source.2
  have := hc₂.source.1
  have := hc₂.source.2
  obtain ⟨hne₁, hg⟩ := (isSimpleCurve_of_isCurve hc₁).exists_notMem_bottom hJ hw₁ hwne₁
  obtain ⟨hne₂, -⟩ := (isSimpleCurve_of_isCurve hc₂).exists_notMem_bottom hJ hw₂ hwne₂
  have : Nonempty X₁ := hne₁.nonempty
  have : Nonempty X₂ := hne₂.nonempty
  obtain ⟨Va, hVa⟩ := Adjunction.exists_isAngularField H
  let es : FlatSystem H := (nonempty_flatSystem (H := H)).some
  refine (exists_regularModel ⟨J, hJ⟩ hV hVc es hVa hg hc₁ hn₁ hw₁ hi₁ hne₁ hp hp'
    (hmv _ _ _ _ hi₁ _ hm₁')).elim fun r₁ hr₁ => ?_
  refine (exists_regularModel ⟨J, hJ⟩ hV hVc es hVa hg hc₂ hn₂ hw₂ hi₂ hne₂ hp hp'
    (hmv _ _ _ _ hi₂ _ hm₂')).elim fun r₂ hr₂ => ?_
  refine (hr₁.2 (min r₁ r₂) (lt_min hr₁.1 hr₂.1)).elim fun ι₁ h => h.elim fun _ h =>
    h.elim fun M₁ h => h.elim fun t₁ h => h.elim fun δ₁ h => h.elim fun ξ₁ h =>
      h.elim fun hK₁ hM₁ => ?_
  refine (hr₂.2 (min r₁ r₂) (lt_min hr₁.1 hr₂.1)).elim fun ι₂ h => h.elim fun _ h =>
    h.elim fun M₂ h => h.elim fun t₂ h => h.elim fun δ₂ h => h.elim fun ξ₂ h =>
      h.elim fun hK₂ hM₂ => ?_
  have hrad₁ := hM₁.1
  have hδε₁ := hM₁.2.1
  have ht₁ := hM₁.2.2.1
  have hcen₁ := hM₁.2.2.2.1
  have hsep₁ := hM₁.2.2.2.2.1
  have hE₁ := hM₁.2.2.2.2.2.1
  have hord₁ := hM₁.2.2.2.2.2.2.1
  have hsys₁ := hM₁.2.2.2.2.2.2.2.1
  have hflat₁ := hM₁.2.2.2.2.2.2.2.2.1
  have hδ₁ := hM₁.2.2.2.2.2.2.2.2.2.1
  have hu₁ := hM₁.2.2.2.2.2.2.2.2.2.2.1
  have hsm₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.1
  have hξ₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hread₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeq₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hker₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclose₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfib₁ := hM₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrad₂ := hM₂.1
  have hδε₂ := hM₂.2.1
  have ht₂ := hM₂.2.2.1
  have hcen₂ := hM₂.2.2.2.1
  have hsep₂ := hM₂.2.2.2.2.1
  have hE₂ := hM₂.2.2.2.2.2.1
  have hord₂ := hM₂.2.2.2.2.2.2.1
  have hsys₂ := hM₂.2.2.2.2.2.2.2.1
  have hflat₂ := hM₂.2.2.2.2.2.2.2.2.1
  have hδ₂ := hM₂.2.2.2.2.2.2.2.2.2.1
  have hu₂ := hM₂.2.2.2.2.2.2.2.2.2.2.1
  have hsm₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.1
  have hξ₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hread₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeq₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hker₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclose₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfib₂ := hM₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine hclose₁.elim fun η₁ hη₁ => hclose₂.elim fun η₂ hη₂ => ?_
  have hv₁ := (isSimpleCurve_of_isCurve hc₁).isStripMap
  have hv₂ := (isSimpleCurve_of_isCurve hc₂).isStripMap
  have hcross₁ : δ₁ / 2 < M₂.radius :=
    hrad₂ ▸ (half_lt_self hδ₁.pos).trans_le (hδε₁.trans (min_le_right _ _))
  have hcross₂ : δ₂ / 2 < M₁.radius :=
    hrad₁ ▸ (half_lt_self hδ₂.pos).trans_le (hδε₂.trans (min_le_left _ _))
  refine (M₁.exists_levelData ⟨J, hJ⟩ hc₁ hv₁ hp hp' hδ₁ ξ₁ hu₁ (fun i => (hsm₁ i).smooth) hξ₁
    hread₁ (SourceCover.isFrame_valueFrame hv₁ (M₁.isFrame hc₁.boundary hv₁) hK₁) hV hn₁ hw₁ rfl
    hdisc₁ (by norm_num [hi₁]) hsep₁ hE₁ hdom₁ hz₁ hsurj₁ hker₁).elim
    fun G₁ h => h.elim fun G₁' h => h.elim fun s₁ h => h.elim fun a₁ h => h.elim fun b₁ h =>
      h.elim fun l₁ h => h.elim fun W₁ hD₁ => ?_
  refine (M₂.exists_levelData ⟨J, hJ⟩ hc₂ hv₂ hp hp' hδ₂ ξ₂ hu₂ (fun i => (hsm₂ i).smooth) hξ₂
    hread₂ (SourceCover.isFrame_valueFrame hv₂ (M₂.isFrame hc₂.boundary hv₂) hK₂) hV hn₂ hw₂ rfl
    hdisc₂ (by norm_num [hi₂]) hsep₂ hE₂ hdom₂ hz₂ hsurj₂ hker₂).elim
    fun G₂ h => h.elim fun G₂' h => h.elim fun s₂ h => h.elim fun a₂ h => h.elim fun b₂ h =>
      h.elim fun l₂ h => h.elim fun W₂ hD₂ => ?_
  have hG₁ := hD₁.1
  have hs₁ := hD₁.2.1
  have hW₁ := hD₁.2.2.1
  have hWd₁ := hD₁.2.2.2.1
  have hid₁ := hD₁.2.2.2.2.1
  refine hD₁.2.2.2.2.2.1.elim fun R₁ hR₁ => ?_
  refine hD₁.2.2.2.2.2.2.elim fun e₁ he₁ => ?_
  have hG₂ := hD₂.1
  have hs₂ := hD₂.2.1
  have hW₂ := hD₂.2.2.1
  have hWd₂ := hD₂.2.2.2.1
  have hid₂ := hD₂.2.2.2.2.1
  refine hD₂.2.2.2.2.2.1.elim fun R₂ hR₂ => ?_
  refine hD₂.2.2.2.2.2.2.elim fun e₂ he₂ => ?_
  refine hN.exists_isEnd_of_clocks he s hG₁ hG₂ ?_ ?_
  · have key := eventually_exists_normalised_near_pair (J := (⟨J, hJ⟩ : H.structuresSplitOver V))
      M₁ M₂ hV hc₁ hc₂ hv₁ hv₂ hn₁ hn₂ hsum hw₁ hw₂ (hsys₁.trans hsys₂.symm)
      (fun i q hq => hflat₁ i q ⟨.inr hq.1, hq.2⟩) (fun i q hq => hflat₂ i q ⟨.inl hq.1, hq.2⟩)
      hp hp' hδ₁ (half_lt_self hδ₁.pos) hcross₁ hδ₂ (half_lt_self hδ₂.pos) hcross₂ ξ₁ ξ₂ hread₁
      hread₂ hu₁ hu₂ hK₁ hKeq₁ hK₂ hKeq₂ hz₁ hz₂ e₁ he₁ e₂ he₂ ⟨R₁, hR₁⟩ ⟨R₂, hR₂⟩ hs₁ hs₂ hW₁
      hWd₁ hW₂ hWd₂ hid₁ hid₂ he
    rw [List.take_append_drop] at key
    exact key
  · have key := exists_unique_near_pair ⟨J, hJ⟩ M₁ M₂ hc₁ hc₂ hv₁ hv₂ hV hw₁ hw₂ hn₁ hn₂
      (fun a ha => (hsum a ha).symm) he hord₁ ht₁ hcen₁ hsep₁
      (fun q hq => (hE₁ q hq).imp fun _ h => h.symm) hord₂ ht₂ hcen₂ hsep₂
      (fun q hq => (hE₂ q hq).imp fun _ h => h.symm) (hsys₁.trans hsys₂.symm)
      (fun i q hq => hflat₁ i q ⟨.inr hq.1, hq.2⟩) (fun i q hq => hflat₂ i q ⟨.inl hq.1, hq.2⟩)
      hp hp' hδ₁ hδ₂ (lt_min hη₁.1 hη₂.1)
      (fun i hi q hq => ((hη₁.2 i hi q hq).imp_right <| And.imp_right fun h a ha =>
        let ⟨h1, h2, h3, h4⟩ := h a (ha.trans_le (min_le_left _ _))
        ⟨h1, h2, h3.trans (half_lt_self hδ₁.pos), h4⟩))
      (fun i hi q hq => ((hη₂.2 i hi q hq).imp_right <| And.imp_right fun h a ha =>
        let ⟨h1, h2, h3, h4⟩ := h a (ha.trans_le (min_le_right _ _))
        ⟨h1, h2, h3.trans (half_lt_self hδ₂.pos), h4⟩))
      ξ₁ ξ₂ hfib₁ hfib₂ _ _ hread₁ hread₂ hcross₁ hcross₂ hz₁ hz₂ hs₁ hs₂ hW₁ hWd₁ hW₂ hWd₂
      hid₁ hid₂ hR₁ hR₂ e₁ he₁ e₂ he₂
    rw [List.take_append_drop] at key
    exact key

end BorderedFloer.Strips
