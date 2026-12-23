/-
Replacing the part of a graph in a piece by one vertex.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replacement
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Completion

/-!
# Surgery: one vertex for the part in a piece

The part of a coloured graph in a piece of a disc can be replaced by one vertex at any point
inside, with straight legs and any colour on the legs; outside nothing changes.

## Main results

* `BordismPresentation.StringNets.exists_replacement`: the replaced graph and what it consists of.
* `BordismPresentation.StringNets.exists_starReplace`: the case of a value in the whole disc.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G : ColouredGraph C σ U} {Q : Set ℂ} {L : List (Leg C)} {z : ℂ} {c' : 𝟙_ C ⟶ legsObj L}
  {G' : GraphData C S} {v : Fin G'.numVertices} {E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ}

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A replacement is a completion with all legs to the new vertex. -/
theorem IsReplacement.isCompletion {G : GraphData C S}
    {E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ}
    (hR : IsReplacement G h Q L z c' G' v E) (hz : z ∈ interior Q) :
    IsCompletion G h Q (fun _ => z) G' where
  vertex_outside w hw := hR.vertex_cases w fun e =>
    hw ⟨z, interior_subset hz, (e ▸ hR.vertex_new).symm⟩
  edge_cases j := .inr ⟨_, hR.isOutside j, hR.colour_edge j, hR.edge_eq j⟩
  exists_edge p hp := by
    obtain ⟨j, rfl⟩ := hR.exists_edge p hp
    exact ⟨j, hR.colour_edge j, hR.edge_eq j⟩
  old w₀ hw₀ := by
    obtain ⟨w, -, e, he, hc, hold⟩ := hR.old w₀ hw₀
    refine ⟨w, e, he, hc, fun i a ha => ?_⟩
    obtain ⟨j, hj, h1, h2⟩ := hold i a ha
    exact ⟨j, E j, hj, hR.isOutside j, hR.edge_eq j, h1, h2⟩

omit [T2Space S] in
/-- The new vertex is a star in the piece. -/
theorem IsReplacement.isStar (hR : IsReplacement G.toGraphData h Q L z c' G' v E)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    (hz : z ∈ interior Q) : G'.IsStar h Q v z (L.map Leg.point) := by
  refine ⟨hz, fun w hw => ?_, ?_, hR.vertex_new, fun i a x ha hx => ?_, fun w hw => ?_,
    fun j t ht hj => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact hP.mem_frontier a ha
  · obtain ⟨he, -⟩ := hR.colour_new
    simpa [GraphData.ends] using (congrArg List.length he).symm
  · rw [List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hl
    obtain ⟨j, hj, hjt, hjp⟩ := hR.leg i hi
    obtain rfl := Option.some_inj.1 (hj.symm.trans ha)
    have hw : invFunOn h unitSquare (G.edge (E j).1 (endTime (E j) L[i].colour.2)) =
        L[i].point := by
      rw [hjp]
      exact invFunOn_disc_eq hd
        (hQ.subset (hQ.frontier_subset (hP.mem_frontier _ (List.getElem_mem hi))))
    refine ⟨fun r => r / 3, by simp, fun r _ r' _ hr => by simp only; linarith, by fun_prop,
      fun r hr => ⟨by have := hr.1; positivity, by linarith [hr.2]⟩, fun r hr => ?_⟩
    have := newEdge_leg hd hQ (hR.isOutside j) hjt (fun _ => z) hr
    rw [hw, ← hR.edge_eq] at this
    exact this
  · by_contra hne
    obtain ⟨w₀, hw₀, e⟩ := hR.vertex_cases w hne
    exact hw₀ (e ▸ hw)
  · rw [hR.edge_eq] at hj ⊢
    rcases newEdge_cases hd hQ (hR.isOutside j) (fun _ => z) ht with ⟨-, -, -, hn⟩ |
      ⟨b, hb, r, hr, -, e⟩ | ⟨b, hb, -, e⟩
    · exact absurd hj hn
    · obtain ⟨hw, hwe⟩ := invFunOn_endTime hd hQ (hR.isOutside j) hb
      obtain ⟨a, ha, -, hp⟩ := exists_leg_of_outside hP (hR.isOutside j) hb
      rw [hp, invFunOn_disc_eq hd (hQ.subset (hQ.frontier_subset (hP.mem_frontier a ha)))] at e
      exact ⟨_, List.mem_map_of_mem ha, _, mem_segment_iff_exists.2 ⟨r, hr, rfl⟩, e.symm⟩
    · have hn := (endTime_notMem hd hQ (hR.isOutside j) hP (b := b)
        (by rw [hb]; cases b <;> simp)).2
      rw [hb] at hn
      exact absurd (e ▸ hj) hn

variable (G)

/-- **Replacing the part in a piece by one vertex**: the replaced graph, what it consists of, its
star and its agreement outside. -/
theorem exists_replacement (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q L) (hz : z ∈ interior Q) (c' : 𝟙_ C ⟶ legsObj L) :
    ∃ (G' : ColouredGraph C σ U) (v : Fin G'.numVertices)
      (E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ),
      IsReplacement G.toGraphData h Q L z c' G'.toGraphData v E ∧
        G.AgreeOutside G'.toGraphData (h '' Q) ∧ G'.IsStar h Q v z (L.map Leg.point) := by
  obtain ⟨G', v, E, hR, hinj, h0, h1, hnd, hmem⟩ := exists_replaceData hd hQ hP hz c'
  have hC := hR.isCompletion hz
  have hf := IsLegCentre.const hz
  have hV : ∀ w, G'.vertex w ∈ h '' Q → ∀ x ∈ frontier Q, ∀ y ∈ segment ℝ z x,
      h y = G'.vertex w → y = z := by
    intro w hw x hx y hy hyw
    obtain rfl : w = v := (hR.isStar hd hQ hP hz).2.2.2.2.2.1 w hw
    exact hd.injOn (hQ.subset (hQ.segment_subset hz hx hy)) (hQ.subset (interior_subset hz))
      (hyw.trans hR.vertex_new)
  refine ⟨{ G' with
    vertex_injective := hinj
    vertex_mem := fun w => ?_
    isPLPath := fun j => ?_
    edge_zero := h0
    edge_one := h1
    edge_injOn := fun j t ht t' ht' e => ?_
    edge_mem := fun j t ht => hC.edge_mem hd hQ hf hV (hR.isOutside j) (hR.edge_eq j) ht
    edge_disjoint := fun j j' hjj t ht t' ht' e => ?_
    nodup_halfEdges := hnd
    mem_halfEdges := hmem
    star := fun w => ?_ }, v, E, hR, hC.agreeOutside hd hQ hP hf hinj, hR.isStar hd hQ hP hz⟩
  · by_cases hw : w = v
    · subst hw
      rw [hR.vertex_new]
      exact hd.mapsTo (hQ.subset (interior_subset hz))
    · obtain ⟨w₀, -, e⟩ := hR.vertex_cases w hw
      rw [e]
      exact G.vertex_mem w₀
  · rw [hR.edge_eq]
    exact isPLPath_newEdge hd hQ hf (hR.isOutside j)
  · rw [hR.edge_eq] at e
    exact (eq_of_newEdge_eq hd hQ hP hf (hR.isOutside j) (hR.isOutside j) ht ht' e).2
  · rw [hR.edge_eq, hR.edge_eq] at e
    exact hjj (hR.injective
      (eq_of_newEdge_eq hd hQ hP hf (hR.isOutside j) (hR.isOutside j') ht ht' e).1)
  · by_cases hw : w = v
    · subst hw
      simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
        comp_def] using exists_isStar_disc hd hQ (hR.isStar hd hQ hP hz) hP.nodup
          (List.triplewise_map.2 (hP.isCcw z hz))
    · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
        comp_def] using hC.exists_star hd hQ hf hinj (by
          obtain ⟨w₀, hw₀, e⟩ := hR.vertex_cases w hw
          exact e ▸ hw₀)

variable [PivotalCategoryB C]

/-- **Star replacement**: a part with a value is replaced by one vertex with any colour on the same
legs. -/
theorem exists_starReplace (hd : IsEmbeddedDisc σ U h) {c : 𝟙_ C ⟶ legsObj L}
    (hv : HasValue G.toGraphData h unitSquare L c) (hz : z ∈ openUnitSquare)
    (c' : 𝟙_ C ⟶ legsObj L) :
    ∃ (G' : ColouredGraph C σ U) (v : Fin G'.numVertices),
      G.AgreeOutside G'.toGraphData (h '' unitSquare) ∧
        HasValue G'.toGraphData h unitSquare L c' ∧
        G'.IsStar h unitSquare v z (L.map Leg.point) := by
  obtain ⟨G', v, E, hR, ha, hs⟩ := exists_replacement G hd isPiece_unitSquare
    (hasLegs_of_hasValue G hd hv isPiece_unitSquare) (interior_unitSquare.symm ▸ hz) c'
  obtain ⟨he, hc⟩ := hR.colour_new
  exact ⟨G', v, ha, hc ▸ .vertex v z he hs, hs⟩

end BordismPresentation.StringNets
