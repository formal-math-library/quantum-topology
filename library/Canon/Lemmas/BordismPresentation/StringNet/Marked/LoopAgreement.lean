import Canon.Lemmas.BordismPresentation.StringNet.Cells.LoopGraph
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniqueShift
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGerm

/-!
# Small loops round a marked point and free loops

A small loop round a marked point crosses the edge from this point. So off this edge it is a loop
added to a graph without the edge.

## Main results

* `BordismPresentation.StringNets.exists_vertex_of_occursOutside`: a vertex with its half-edges in
  a graph in which it occurs.
* `BordismPresentation.StringNets.IsCrossLoop.agreeOutside_loopData`: off the edge from the marked
  point a small loop is a free loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {K : Set S}

/-- **A vertex in a graph in which it occurs.** The half-edges there follow the given ones as long
as these keep out of the set. -/
theorem exists_vertex_of_occursOutside {G : GraphData C S} (G' : ColouredGraph C σ U')
    (ho : G.OccursOutside G'.toGraphData K) {v : Fin G.numVertices} (hn : (G.halfEdges v).Nodup)
    (hne : G.halfEdges v ≠ []) (hv : G.vertex v ∉ K) :
    ∃ (v' : Fin G'.numVertices) (b : Fin G.numEdges × Bool → Fin G'.numEdges × Bool),
      G'.vertex v' = G.vertex v ∧ G'.halfEdges v' = (G.halfEdges v).map b ∧
      G'.ends v' = G.ends v ∧ HEq (G'.vertexColour v') (G.vertexColour v) ∧
      ∀ a ∈ G.halfEdges v, ∀ r ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc 0 r, G.germ a s ∉ K) →
        ∃ τ ∈ Icc (0 : ℝ) 1, G'.germ (b a) τ = G.germ a r ∧
          G'.germ (b a) '' Icc 0 τ ⊆ G.germ a '' Icc 0 r := by
  obtain ⟨v', hv', he, hc, hg⟩ := ho.2 v hv
  have hlen : (G'.halfEdges v').length = (G.halfEdges v).length := by
    simpa [GraphData.ends] using congrArg List.length he.symm
  obtain ⟨d, -⟩ := List.exists_mem_of_length_pos (l := G'.halfEdges v')
    (hlen ▸ List.length_pos_of_ne_nil hne)
  have hb : ∀ {i : ℕ} {a}, (G.halfEdges v)[i]? = some a →
      (G'.halfEdges v')[i]? = some (((G'.halfEdges v')[(G.halfEdges v).idxOf a]?).getD d) := by
    intro i a hi
    obtain ⟨hil, rfl⟩ := List.getElem?_eq_some_iff.1 hi
    rw [hn.idxOf_getElem, List.getElem?_eq_getElem (hlen ▸ hil), Option.getD_some]
  refine ⟨v', fun a => ((G'.halfEdges v')[(G.halfEdges v).idxOf a]?).getD d, hv', ?_, he.symm,
    ?_, fun a ha r hr hK => ?_⟩
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map]
    cases hi : (G.halfEdges v)[i]? with
    | none => exact List.getElem?_eq_none (hlen ▸ List.getElem?_eq_none_iff.1 hi)
    | some a => exact hb hi
  · rw [← hc]
    exact comp_castLine_heq _ he
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    obtain ⟨a', ha', ε, hε, ψ, h0, -, hψc, hψm, hψg⟩ := hg i a hi
    obtain rfl : a' = _ := Option.some.inj (ha'.symm.trans (hb hi))
    set a' := ((G'.halfEdges v')[(G.halfEdges v).idxOf a]?).getD d
    rcases hr.1.eq_or_lt with rfl | h0r
    · have := hψg 0 ⟨le_rfl, hε.1.le⟩
      rw [h0] at this
      exact ⟨0, hr, this, by simpa using this⟩
    have hside : a'.2 = a.2 := by
      have := congrArg (fun l => (l[i]?).map Prod.snd) he
      simpa [GraphData.ends, hi, ha'] using this.symm
    obtain ⟨φ, φ0, φmono, φc, φmaps, φeq⟩ := exists_germ_extension (eq_of_edge_eq G') ho hside
      ⟨h0r, hr.2⟩ hK hε h0 hψc hψm hψg
    refine ⟨φ r, φmaps ⟨h0r.le, le_rfl⟩, φeq r ⟨h0r.le, le_rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc h0r.le φc (show x ∈ Icc (φ 0) (φ r) by rwa [φ0])
    exact ⟨s, hs, (φeq s hs).symm⟩

/-- A graph occurs in another outside a set if it does so outside a larger set, where it has one
edge only, which the other graph has too. -/
theorem occursOutside_of_edge (G : ColouredGraph C σ U) {G' : GraphData C S} {R : Set S}
    (ho : G.OccursOutside G' (K ∪ R)) (hv : range G.vertex ∩ K ⊆ R) {l : Fin G.numEdges}
    (hl : G.support ∩ K ⊆ R ∪ G.edge l '' Icc 0 1) {l' : Fin G'.numEdges}
    (hc : G'.colour l' = G.colour l) (he : EqOn (G'.edge l') (G.edge l) (Icc 0 1)) :
    G.OccursOutside G' R := by
  refine ⟨fun e a ha b hb hab hR => ?_, fun v hvR => ho.2 v (not_or.2 ⟨fun h => hvR (hv
    ⟨mem_range_self v, h⟩), hvR⟩)⟩
  have hI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
  by_cases hel : e = l
  · subst hel
    exact ⟨l', id, hc, strictMonoOn_id, continuousOn_id, fun t ht => hI ht, fun t ht => he (hI ht)⟩
  · refine ho.1 e a ha b hb hab fun t ht => not_or.2 ⟨fun hK => ?_, hR t ht⟩
    rcases (hI ht).1.eq_or_lt with rfl | h0
    · exact hR _ ht (hv ⟨⟨_, (G.edge_zero e).symm⟩, hK⟩)
    rcases (hI ht).2.eq_or_lt with rfl | h1
    · exact hR _ ht (hv ⟨⟨_, (G.edge_one e).symm⟩, hK⟩)
    rcases hl ⟨edge_mem_support _ e (hI ht), hK⟩ with h | ⟨u, hu, hut⟩
    · exact hR t ht h
    · exact hel (eq_of_edge_eq G ⟨h0, h1⟩ hu hut.symm).1.symm

variable [PivotalCategoryB C] {h : ℂ → S} {τ r : ℝ} {y : Center C} {A : C}

/-- **Off the edge from the marked point a small loop is a free loop.** -/
theorem IsCrossLoop.agreeOutside_loopData {G : GraphData C S} {G₀ : ColouredGraph C σ U}
    {G' : ColouredGraph C σ U'} {L : ColouredGraph C σ U} {R : Set S}
    (ha : G.AgreeOutside G₀.toGraphData R) (H : IsCrossLoop h τ r y A G G'.toGraphData)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (hK : Disjoint G₀.support (shrunkDisc h r '' unitSquare))
    (hR : shrunkDisc h r '' segment ℝ squareCentre (rim τ) ⊆ R)
    (hL : L.toGraphData = loopData G₀.toGraphData (shiftPath (shrunkDisc h r ∘ rim) τ) A) :
    G'.AgreeOutside L.toGraphData R := by
  set K := shrunkDisc h r '' unitSquare with hKdef
  have hγ : MapsTo (shiftPath (shrunkDisc h r ∘ rim) τ) (Icc (0 : ℝ) 1) K := fun t _ =>
    mem_image_of_mem _ (RimLoop.rim_mem ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hag : G'.AgreeOutside L.toGraphData (K ∪ R) := by
    refine AgreeOutside.trans (agreeOutside_mono subset_union_left ⟨H.agree.2, H.agree.1⟩)
      (AgreeOutside.trans (agreeOutside_mono subset_union_right ha)
        (agreeOutside_mono subset_union_left ?_))
    rw [hL]
    exact StringNets.agreeOutside_loopData _ _ A hγ
  obtain ⟨p, q, e, l, e', hp, hq, huniq, -, hhq, hel, hends, -⟩ := H.exists_loop
  have hqR : shrunkDisc h r (rim τ) ∈ R := hR ⟨_, right_mem_segment ℝ _ _, rfl⟩
  have hl : EqOn (shiftPath (shrunkDisc h r ∘ rim) τ) (G'.edge l) (Icc 0 1) := fun t ht => by
    rw [(hel t ht).2, shiftPath, add_comm, comp_apply]
  have hcl : G'.colour l = A := by
    simp only [GraphData.ends, hhq, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hends
    exact hends.2.1.1
  obtain ⟨j, hj, hcj⟩ : ∃ j, L.edge j = shiftPath (shrunkDisc h r ∘ rim) τ ∧ L.colour j = A := by
    rw [hL]
    exact ⟨Fin.last _, by simp, by simp⟩
  constructor
  · refine occursOutside_of_edge G' hag.1 ?_ (l := l) ?_ (l' := j) (hcj.trans hcl.symm) (hj ▸ hl)
    · rintro _ ⟨⟨w, rfl⟩, hw⟩
      rcases huniq w hw with rfl | rfl
      · exact hR ⟨_, left_mem_segment ℝ _ _, by simp [hp]⟩
      · exact hq ▸ hqR
    · intro x hx
      obtain ⟨z, hz | ⟨s, hs, rfl⟩, rfl⟩ := H.support_subset hx
      · exact .inl (hR ⟨z, hz, rfl⟩)
      · obtain ⟨t, ht, hts⟩ := exists_rim_fract_eq τ hs
        exact .inr ⟨t, ht, by rw [(hel t ht).2, hts]⟩
  · refine occursOutside_of_edge L hag.2 ?_ (l := j) ?_ (l' := l)
      (hcl.trans hcj.symm) (hj ▸ hl.symm)
    · rintro x ⟨hx, hxK⟩
      rw [hL] at hx
      obtain ⟨w, rfl⟩ := hx
      induction w using Fin.lastCases with
      | last => simpa [shiftPath, Int.fract_eq_self.2 hτ] using hqR
      | cast w => exact absurd hxK (disjoint_left.1 hK (.inl ⟨w, by simp⟩))
    · rintro x ⟨hx, hxK⟩
      rw [hL, support_loopData] at hx
      exact hx.elim (fun hx => absurd hxK (disjoint_left.1 hK hx)) fun hx => .inr (hj ▸ hx)

end BordismPresentation.StringNets
