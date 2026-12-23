import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Reversed

/-!
# Agreement of graphs with reversed edges

The graphs with all edges reversed agree where the graphs do.

## Main definitions and results

* `BordismPresentation.StringNets.AgreeOutside.reverse`: the reversed graphs agree outside a set.
* `BordismPresentation.StringNets.reverseGraph`: the reversed graph as a coloured graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X) {S : Type s}

variable {θ} in
/-- Equal words with the dual letters. -/
theorem relabel_castLine {L L' K K' : List (C × Bool)} (h : L = L') (hK : L.map (dualLetter D) = K)
    (hK' : L'.map (dualLetter D) = K') (hl : K = K') (c : 𝟙_ C ⟶ lineObj L) :
    (c ≫ (relabel (dualLetterIso θ) L).hom ≫ castLine hK) ≫ castLine hl =
      (c ≫ castLine h) ≫ (relabel (dualLetterIso θ) L').hom ≫ castLine hK' := by
  subst h hK hl
  simp [castLine]

/-- What of a graph is found in another one is found there when all edges are reversed. -/
theorem OccursOutside.reverse {G G' : GraphData C S} {K : Set S} (h : G.OccursOutside G' K) :
    (reverseData θ G).OccursOutside (reverseData θ G') K := by
  have hr : ∀ {a b : ℝ}, MapsTo (fun t : ℝ => 1 - t) (Icc a b) (Icc (1 - b) (1 - a)) :=
    fun {a b} t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun e a ha b hb hab hK => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, hc, hm, hψ, hI, he⟩ := h.1 e (1 - b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
      (1 - a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith) fun t ht => by
        have := hK (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simpa [reverseData] using this
    refine ⟨e', fun t => 1 - ψ (1 - t), congrArg D hc, fun x hx y hy hxy => ?_,
      continuousOn_const.sub (hψ.comp (by fun_prop) hr),
      fun t ht => ⟨by linarith [(hI (hr ht)).2], by linarith [(hI (hr ht)).1]⟩, fun t ht => ?_⟩
    · have := hm (hr hy) (hr hx) (by linarith : 1 - y < 1 - x)
      linarith
    · exact (congrArg (G'.edge e') (by ring)).trans (he (1 - t) (hr ht))
  · obtain ⟨v', hv', he, hc, hg⟩ := h.2 v hv
    have hc : G.vertexColour v ≫ castLine he = G'.vertexColour v' := hc
    have hl : (reverseData θ G).ends v = (reverseData θ G').ends v' :=
      (map_dualLetter_ends D G.colour _).symm.trans
        ((congrArg (List.map (dualLetter D)) he).trans (map_dualLetter_ends D G'.colour _))
    refine ⟨v', hv', hl, ?_, fun i a ha => ?_⟩
    · exact (relabel_castLine (θ := θ) he (map_dualLetter_ends D G.colour (G.halfEdges v))
        (map_dualLetter_ends D G'.colour (G'.halfEdges v')) hl _).trans
          (congrArg (fun c => c ≫ (relabel (dualLetterIso θ) (G'.ends v')).hom ≫
            castLine (map_dualLetter_ends D G'.colour (G'.halfEdges v'))) hc)
    · obtain ⟨b, hb, hba⟩ : ∃ b : Fin G.numEdges × Bool, (G.halfEdges v)[i]? = some b ∧
          (b.1, !b.2) = a := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans ha)
      obtain ⟨b', hb', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hg i b hb
      refine ⟨(b'.1, !b'.2), (List.getElem?_map ..).trans (Option.map_eq_some_iff.2 ⟨b', hb', rfl⟩),
        ε, hε, ψ, h0, h1, h2, h3, fun t ht => ?_⟩
      rw [← hba]
      exact (germ_reverse G' b' _).trans ((h4 t ht).trans (germ_reverse G b t).symm)

/-- **Graphs that agree outside a set** agree there when all edges are reversed. -/
theorem AgreeOutside.reverse {G G' : GraphData C S} {K : Set S} (h : G.AgreeOutside G' K) :
    (reverseData θ G).AgreeOutside (reverseData θ G') K :=
  ⟨OccursOutside.reverse θ h.1, OccursOutside.reverse θ h.2⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **The coloured graph with all edges reversed.** -/
def reverseGraph (G : ColouredGraph C σ U) : ColouredGraph C σ U where
  toGraphData := reverseData θ G.toGraphData
  vertex_injective := G.vertex_injective
  vertex_mem := G.vertex_mem
  isPLPath e := isPLPath_reverse (G.isPLPath e)
  edge_zero e := (congrArg (G.edge e) (by ring)).trans (G.edge_one e)
  edge_one e := (congrArg (G.edge e) (by ring)).trans (G.edge_zero e)
  edge_injOn e := fun t ht t' ht' h => by
    have : 1 - t = 1 - t' := G.edge_injOn e ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ h
    linarith
  edge_mem e t ht := G.edge_mem e (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  edge_disjoint e e' he t ht t' ht' := G.edge_disjoint e e' he (1 - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ (1 - t') ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  nodup_halfEdges v := (G.nodup_halfEdges v).map (Function.LeftInverse.injective
    (g := fun a : Fin G.numEdges × Bool => (a.1, !a.2)) fun a => Prod.ext rfl (Bool.not_not a.2))
  mem_halfEdges v a := by
    obtain ⟨e, b⟩ := a
    have := G.mem_halfEdges v (e, !b)
    refine Iff.trans ?_ (this.trans ?_)
    · refine List.mem_map.trans ⟨?_, fun h => ⟨_, h, Prod.ext rfl (Bool.not_not b)⟩⟩
      rintro ⟨a, ha, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simpa using ha
    · cases b <;> rfl
  star v := by
    obtain ⟨h, hd, hs⟩ := G.star v
    refine ⟨h, hd, ?_⟩
    have := isStar_reverse (θ := θ) hs
    simpa [reverseData] using this

end BordismPresentation.StringNets
