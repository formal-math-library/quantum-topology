import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Agree

/-!
# Agreement at a vertex and along runs

A point at which two graphs have the same star can be taken out of the set outside which they
agree, and an interval of an edge of one graph that lies on the other is traced there when the two
have a run in common on it.

## Main results

* `BordismPresentation.StringNets.agreeOutside_of_vertex`: the point of a common star.
* `BordismPresentation.StringNets.isTraced_of_isRun`: intervals with a common run.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S} {Q : Set ℂ}

/-- One direction of the removal of the point of a common star. -/
theorem occursOutside_of_vertex (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    {L : List (Leg C)} {v : Fin G.numVertices} {v' : Fin G'.numVertices} {m : ℂ} {K : Set S}
    (he : G.ends v = L.map Leg.colour) (he' : G'.ends v' = L.map Leg.colour)
    (hc : G.vertexColour v ≫ castLine he = G'.vertexColour v' ≫ castLine he')
    (hs : G.IsStar h Q v m (L.map Leg.point)) (hs' : G'.IsStar h Q v' m (L.map Leg.point))
    (hag : G.AgreeOutside G'.toGraphData (K ∪ {h m})) :
    G.OccursOutside G'.toGraphData K := by
  obtain ⟨-, -, hlen, hv, hlegs, -, -⟩ := hs
  obtain ⟨-, -, hlen', hv', hlegs', -, -⟩ := hs'
  refine ⟨fun e a ha b hb hab hn => ?_, fun w hw => ?_⟩
  · have hout : ∀ t ∈ Ioo a b, G.edge e t ∉ K ∪ {h m} := fun t ht h' => by
      rcases h' with h' | h'
      · exact hn t (Ioo_subset_Icc_self ht) h'
      · exact (G.edge_mem e t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2
          ⟨v, hv.trans (mem_singleton_iff.1 h').symm⟩
    refine isTraced_of_interior G G' ha.1 hb.2 hab (fun t ht ⟨w, hw⟩ => ?_) fun s u has hsu hub =>
      hag.1.1 e s ⟨ha.1.trans has.le, (hsu.trans hub).le.trans hb.2⟩ u
        ⟨ha.1.trans (has.trans hsu).le, hub.le.trans hb.2⟩ hsu fun t ht =>
          hout t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩
    obtain ⟨w', hw', -⟩ := hag.2.2 w (hw.symm ▸ hout t ht)
    exact (G.edge_mem e t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2 ⟨w', hw'.trans hw⟩
  · by_cases hwv : w = v
    · subst hwv
      refine ⟨v', hv'.trans hv.symm, he.trans he'.symm, ?_, fun i x hx => ?_⟩
      · rw [← cancel_mono (castLine he'), ← hc, Category.assoc, eqToHom_trans]
      · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        have hiL : i < (L.map Leg.point).length := hlen ▸ hi
        have hi' : i < (G'.halfEdges v').length := hlen' ▸ hiL
        obtain ⟨ψ, h0, hm, hψc, hI, hon⟩ :=
          hlegs i _ _ hx (List.getElem?_eq_getElem hiL)
        obtain ⟨χ, g0, gm, gc, gI, gon⟩ :=
          hlegs' i _ _ (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hiL)
        have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
        have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
        have hpos : 0 < ψ 1 := h0 ▸ hm hI0 hI1 one_pos
        let T : ℝ → ℝ := invFunOn ψ (Icc 0 1)
        have himg : ∀ t ∈ Icc 0 (ψ 1), t ∈ ψ '' Icc 0 1 := fun t ht =>
          intermediate_value_Icc zero_le_one hψc (by rwa [h0])
        have hT : ∀ t ∈ Icc 0 (ψ 1), T t ∈ Icc (0 : ℝ) 1 ∧ ψ (T t) = t := fun t ht =>
          ⟨invFunOn_mem (himg t ht), invFunOn_eq (himg t ht)⟩
        have hT0 : T 0 = 0 := hm.injOn (hT 0 (left_mem_Icc.2 hpos.le)).1 hI0
          ((hT 0 (left_mem_Icc.2 hpos.le)).2.trans h0.symm)
        have hTm : StrictMonoOn T (Icc 0 (ψ 1)) := fun s hs' t ht hst =>
          (hm.lt_iff_lt (hT s hs').1 (hT t ht).1).1 (by rwa [(hT s hs').2, (hT t ht).2])
        have hTc : ContinuousOn T (Icc 0 (ψ 1)) :=
          (continuousOn_invFunOn_of_isCompact isCompact_Icc hψc hm.injOn).mono himg
        have hTI : MapsTo T (Icc 0 (ψ 1)) (Icc 0 1) := fun t ht => (hT t ht).1
        refine ⟨_, List.getElem?_eq_getElem hi', ψ 1, ⟨hpos, (hI hI1).2⟩, χ ∘ T,
          by rw [comp_apply, hT0, g0], gm.comp hTm hTI, gc.comp hTc hTI, gI.comp hTI,
          fun t ht => ?_⟩
        refine (gon _ (hT t ht).1).trans ?_
        rw [← hon _ (hT t ht).1, (hT t ht).2]
    · refine hag.1.2 w fun h' => h'.elim hw fun h' => hwv (G.vertex_injective ?_)
      exact (mem_singleton_iff.1 h').trans hv.symm

/-- **The point of a common star is taken out of the set outside which two graphs agree.** -/
theorem agreeOutside_of_vertex (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    {L : List (Leg C)} {v : Fin G.numVertices} {v' : Fin G'.numVertices} {m : ℂ} {K : Set S}
    (he : G.ends v = L.map Leg.colour) (he' : G'.ends v' = L.map Leg.colour)
    (hc : G.vertexColour v ≫ castLine he = G'.vertexColour v' ≫ castLine he')
    (hs : G.IsStar h Q v m (L.map Leg.point)) (hs' : G'.IsStar h Q v' m (L.map Leg.point))
    (hag : G.AgreeOutside G'.toGraphData (K ∪ {h m})) :
    G.AgreeOutside G'.toGraphData K :=
  ⟨occursOutside_of_vertex G G' he he' hc hs hs' hag,
    occursOutside_of_vertex G' G he' he hc.symm hs' hs ⟨hag.2, hag.1⟩⟩

/-- **An interval of an edge on another graph with a common run is traced there.** -/
theorem isTraced_of_isRun (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hsub : ∀ t ∈ Icc a b, G.edge e t ∈ G'.support ∧ G.edge e t ∉ range G.vertex ∧
      G.edge e t ∉ range G'.vertex)
    (hrun : ∃ t ∈ Ioo a b, ∃ (p q : ℂ) (X : C), IsRun G.toGraphData h p q X ∧
      IsRun G'.toGraphData h p q X ∧
        ∃ l ∈ Ioo (0 : ℝ) 1, G.edge e t = h ((1 - l : ℝ) * p + (l : ℝ) * q)) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  have hIoo : ∀ t ∈ Icc a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    mem_Ioo_of_edge_eq G (Icc_subset_Icc ha hb ht) rfl fun w hw => (hsub t ht).2.1 ⟨w, hw⟩
  obtain ⟨e', ψ, hψc, hψ⟩ := exists_edge_time G' hab.le
    ((continuousOn_graph_edge G e).mono (Icc_subset_Icc ha hb)) fun t ht =>
      ⟨(hsub t ht).1, (hsub t ht).2.2⟩
  have hinj : InjOn ψ (Icc a b) := fun x hx y hy hxy =>
    (G.edge_injOn e) (hIoo x hx) (hIoo y hy) (by
      rw [← (hψ x hx).2, ← (hψ y hy).2, hxy])
  obtain ⟨t₀, ht₀, p, q, X, hr, hr', l, hl, hlt⟩ := hrun
  obtain ⟨s, hs0, hsl⟩ := exists_between hl.1
  obtain ⟨u, hlu, hu1⟩ := exists_between hl.2
  obtain ⟨e₁, φ, hX, hφm, hφc, hφI, hφ⟩ := hr s u hs0 (hsl.trans hlu) hu1
  obtain ⟨e₂, φ', hX', hφm', -, hφI', hφ'⟩ := hr' s u hs0 (hsl.trans hlu) hu1
  have hlI : l ∈ Icc s u := ⟨hsl.le, hlu.le⟩
  obtain ⟨rfl, hφl⟩ := eq_of_edge_eq G (hIoo t₀ (Ioo_subset_Icc_self ht₀)) (hφI hlI)
    (hlt.trans (hφ l hlI).symm)
  -- a second time on both
  obtain ⟨l', ⟨hl'u, hl'b⟩, hl'⟩ : ∃ l', (l' ∈ Icc s u ∧ φ l' ∈ Icc a b) ∧ l < l' := by
    have hc : ContinuousWithinAt φ (Ici l) l := by
      refine (hφc l hlI).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE hlu) (Icc_subset_Icc hsl.le le_rfl)
    have hev : ∀ᶠ l' in 𝓝[>] l, l' ∈ Icc s u ∧ φ l' ∈ Icc a b := by
      refine Filter.Eventually.and (mem_of_superset (Icc_mem_nhdsGT hlu)
        (Icc_subset_Icc hsl.le le_rfl)) ((hc.mono Ioi_subset_Ici_self).tendsto.eventually ?_)
      rw [hφl]
      exact Icc_mem_nhds ht₀.1 ht₀.2
    obtain ⟨l', h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨l', h1, h2⟩
  have htimes : ∀ x ∈ Icc s u, φ x ∈ Icc a b → e₂ = e' ∧ φ' x = ψ (φ x) := fun x hx hxb =>
    eq_of_edge_eq G' (hψ _ hxb).1 (hφI' hx) ((hψ _ hxb).2.trans ((hφ x hx).trans (hφ' x hx).symm))
  have hl0 : φ l ∈ Icc a b := hφl ▸ Ioo_subset_Icc_self ht₀
  obtain ⟨rfl, h1⟩ := htimes l hlI hl0
  obtain ⟨-, h2⟩ := htimes l' hl'u hl'b
  have hlt₁ : φ l < φ l' := hφm hlI hl'u hl'
  have hlt₂ : ψ (φ l) < ψ (φ l') := h1 ▸ h2 ▸ hφm' hlI hl'u hl'
  refine ⟨e₂, ψ, hX'.trans hX.symm, ?_, hψc, fun t ht => Ioo_subset_Icc_self (hψ t ht).1,
    fun t ht => (hψ t ht).2⟩
  exact (hψc.strictMonoOn_of_injOn_Icc' hab.le hinj).resolve_right fun hanti =>
    (hanti hl0 hl'b hlt₁).asymm hlt₂

end BordismPresentation.StringNets
