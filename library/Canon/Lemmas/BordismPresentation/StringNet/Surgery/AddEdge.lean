import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict

/-!
# A graph with an edge added

A piecewise-linear arc or loop between vertices of a coloured graph that misses the graph otherwise
is added to it as an edge, with new lists of half-edges at its ends and new colours of the vertices.

## Main definitions and results

* `BordismPresentation.StringNets.addEdgeData`: the data of the graph with the edge.
* `BordismPresentation.StringNets.exists_addEdge`: the graph with the edge.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of a graph with an edge along the path `γ` from the vertex `v` to the vertex `w` added,
coloured `X`, with the half-edges `H` and the colours `c` of the vertices. -/
abbrev addEdgeData (G : GraphData C S) (γ : ℝ → S) (X : C) (v w : Fin G.numVertices)
    (H : Fin G.numVertices → List (Fin (G.numEdges + 1) × Bool))
    (c : ∀ u, 𝟙_ C ⟶ lineObj ((H u).map fun a =>
      ((Fin.snoc G.colour X : Fin (G.numEdges + 1) → C) a.1, a.2))) : GraphData C S where
  numVertices := G.numVertices
  numEdges := G.numEdges + 1
  vertex := G.vertex
  edge := Fin.snoc G.edge γ
  source := Fin.snoc G.source v
  target := Fin.snoc G.target w
  colour := Fin.snoc G.colour X
  halfEdges := H
  vertexColour := c

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **The graph with an edge added.** -/
theorem exists_addEdge (G : ColouredGraph C σ U) {γ : ℝ → S} (hγ : IsPLPath γ)
    {v w : Fin G.numVertices} (h0 : γ 0 = G.vertex v) (h1 : γ 1 = G.vertex w)
    (hinj : InjOn γ (Ioo 0 1)) (hoff : MapsTo γ (Ioo 0 1) (U \ G.support)) (X : C)
    {H : Fin G.numVertices → List (Fin (G.numEdges + 1) × Bool)}
    (hn : ∀ u, (H u).Nodup) (hH : ∀ u a, a ∈ H u ↔ cond a.2
      ((Fin.snoc G.source v : Fin (G.numEdges + 1) → Fin G.numVertices) a.1 = u)
      ((Fin.snoc G.target w : Fin (G.numEdges + 1) → Fin G.numVertices) a.1 = u))
    (hold : ∀ u, u ≠ v → u ≠ w → H u = (G.halfEdges u).map fun a => (a.1.castSucc, a.2))
    (c : ∀ u, 𝟙_ C ⟶ lineObj ((H u).map fun a =>
      ((Fin.snoc G.colour X : Fin (G.numEdges + 1) → C) a.1, a.2)))
    (hstar : ∀ u, u = v ∨ u = w → ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧
      (addEdgeData G.toGraphData γ X v w H c).IsStar g unitSquare u squareCentre
        ((List.range (H u).length).map fun i => bottomPoint (H u).length i)) :
    ∃ L : ColouredGraph C σ U, L.toGraphData = addEdgeData G.toGraphData γ X v w H c := by
  have hV : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u, G.vertex u ≠ γ t := fun t ht u e =>
    (hoff ht).2 (.inl ⟨u, e⟩)
  have hE : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, G.edge e s ≠ γ t := fun t ht e s hs h =>
    (hoff ht).2 (h ▸ .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ hs⟩))
  refine ⟨{ toGraphData := addEdgeData G.toGraphData γ X v w H c
            vertex_injective := G.vertex_injective
            vertex_mem := G.vertex_mem
            isPLPath := Fin.lastCases (by simpa using hγ) fun e => by simpa using G.isPLPath e
            edge_zero := Fin.lastCases (by simpa using h0) fun e => by simpa using G.edge_zero e
            edge_one := Fin.lastCases (by simpa using h1) fun e => by simpa using G.edge_one e
            edge_injOn := Fin.lastCases (by simpa using hinj)
              fun e => by simpa using G.edge_injOn e
            edge_mem := Fin.lastCases (fun t ht => by
              simpa using ⟨(hoff ht).1, hV t ht⟩) fun e t ht => by simpa using G.edge_mem e t ht
            edge_disjoint := ?_
            nodup_halfEdges := hn
            mem_halfEdges := hH
            star := fun u => ?_ }, rfl⟩
  · refine Fin.lastCases (Fin.lastCases (fun h => absurd rfl h) fun e _ t ht t' ht' => ?_)
      fun e => Fin.lastCases (fun _ t ht t' ht' => ?_) fun e' h t ht t' ht' => ?_
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact (hE t ht e t' (Ioo_subset_Icc_self ht')).symm
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hE t' ht' e t (Ioo_subset_Icc_self ht)
    · simp only [Fin.snoc_castSucc]
      exact G.edge_disjoint e e' (fun h' => h (congrArg Fin.castSucc h')) t ht t' ht'
  · by_cases hu : u = v ∨ u = w
    · simpa only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
        Function.comp_def] using hstar u hu
    · -- the old star keeps away from the edge
      rw [not_or] at hu
      have hK : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 hγ.1)).isClosed
      have huK : G.vertex u ∉ γ '' Icc 0 1 := by
        rintro ⟨t, ht, e⟩
        rcases ht.1.eq_or_lt with rfl | ht0
        · exact hu.1 (G.vertex_injective (e.symm.trans h0))
        rcases ht.2.eq_or_lt with rfl | ht1
        · exact hu.2 (G.vertex_injective (e.symm.trans h1))
        · exact hV t ⟨ht0, ht1⟩ u e.symm
      obtain ⟨g, hg, hs⟩ := G.star u
      obtain ⟨r, hr, hgr, hsmall⟩ := exists_isEmbeddedDisc_homothety hg
        (hK.isOpen_compl.mem_nhds (hs.2.2.2.1 ▸ huK))
      have hs' := IsStar.shrink hg.injOn hs
        (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
      refine ⟨_, hgr, ?_⟩
      have hl : (H u).length = (G.halfEdges u).length := by rw [hold u hu.1 hu.2, List.length_map]
      rw [show ((addEdgeData G.toGraphData γ X v w H c).halfEdges u).length =
        (G.halfEdges u).length from hl]
      obtain ⟨hm, hfr, hlen, hv, hlegs, huniq, hedge⟩ := hs'
      refine ⟨hm, hfr, hlen.trans hl.symm, hv, fun i a z hi hz => ?_, huniq,
        Fin.lastCases (fun t ht ⟨z, hz, he⟩ => ?_) fun e t ht he => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1
          ((List.getElem?_map ..).symm.trans ((congrArg (·[i]?) (hold u hu.1 hu.2)).symm.trans hi))
        rw [show (addEdgeData G.toGraphData γ X v w H c).germ (b.1.castSucc, b.2) = G.germ b by
          funext t; simp [GraphData.germ]]
        exact hlegs i b z hb hz
      · simp only [Fin.snoc_last] at he
        exact absurd ⟨t, ht, he.symm⟩ (hsmall z hz).2
      · simp only [Fin.snoc_castSucc] at he ⊢
        exact hedge e t ht he

end BordismPresentation.StringNets
