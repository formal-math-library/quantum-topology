/-
A coloured graph with an isolated vertex added.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link

/-!
# A graph with an isolated vertex added

Every disc contains a disc off a given coloured graph, and an isolated vertex, coloured by an
endomorphism of the unit, can be added to the graph at its centre.

## Main definitions and results

* `BordismPresentation.StringNets.exists_isEmbeddedDisc_notMem_support`: a disc off the graph.
* `BordismPresentation.StringNets.addVertexData`: the data of the graph with the vertex.
* `BordismPresentation.StringNets.exists_addVertex`: the graph with the vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The data of a graph with an isolated vertex added at the point `x`, coloured `a`. The new vertex
is the first one. -/
abbrev addVertexData (G : GraphData C S) (x : S) (a : 𝟙_ C ⟶ 𝟙_ C) : GraphData C S where
  numVertices := G.numVertices + 1
  numEdges := G.numEdges
  vertex := Fin.cons x G.vertex
  edge := G.edge
  source e := (G.source e).succ
  target e := (G.target e).succ
  colour := G.colour
  halfEdges := Fin.cons [] G.halfEdges
  vertexColour := Fin.cases a G.vertexColour

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- **A disc off the graph**: a small square in the coordinates of a given disc. -/
theorem exists_isEmbeddedDisc_notMem_support (G : ColouredGraph C σ U) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ ∀ z ∈ unitSquare, g z ∉ G.support := by
  have hcl : IsClosed (unitSquare ∩ h ⁻¹' G.support) :=
    (continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
      (isClosed_support G)
  obtain ⟨p, hpo, hp⟩ := (interior_eq_empty_iff_dense_compl.1
    (interior_preimage_support_eq_empty G hd)).inter_open_nonempty _ isOpen_interior
    ⟨_, squareCentre_mem_interior⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (isOpen_interior.mem_nhds hpo) (hcl.isOpen_compl.mem_nhds hp))
  have hnorm : ∀ w ∈ unitSquare, ‖w - squareCentre‖ ≤ 1 := fun w ⟨⟨a, b⟩, c, d⟩ => by
    have h1 : |(w - squareCentre).re| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    have h2 : |(w - squareCentre).im| ≤ 1 / 2 := abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im (w - squareCentre)]
  have hsmall : ∀ w ∈ unitSquare, p + (δ / 2) • (w - squareCentre) ∈
      interior unitSquare ∩ (unitSquare ∩ h ⁻¹' G.support)ᶜ := fun w hw => hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]
    nlinarith [hnorm w hw]
  exact ⟨fun w => h (p + (δ / 2) • (w - squareCentre)), isEmbeddedDisc_comp hd (by fun_prop)
    (fun w w' e => sub_left_injective (smul_right_injective ℂ (half_pos hδ).ne'
      (add_right_injective _ e)))
    (fun w hw => interior_subset (hsmall w hw).1)
    (fun w hw => interior_unitSquare ▸ (hsmall w (openUnitSquare_subset hw)).1)
    (isSignedAffineSelectionAt_coneMap isPositiveConeMap_id (half_pos hδ) p squareCentre),
    fun w hw e => (hsmall w hw).2 ⟨interior_subset (hsmall w hw).1, e⟩⟩

/-- **The graph with an isolated vertex added** somewhere in a given disc. -/
theorem exists_addVertex (G : ColouredGraph C σ U) {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    (a : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ (x : S) (L : ColouredGraph C σ U), L.toGraphData = addVertexData G.toGraphData x a := by
  obtain ⟨g, hg, hoff⟩ := exists_isEmbeddedDisc_notMem_support G hd
  have hc : squareCentre ∈ unitSquare := interior_subset squareCentre_mem_interior
  have hV : ∀ u, G.vertex u ≠ g squareCentre := fun u e => hoff _ hc (.inl ⟨u, e⟩)
  have hE : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ unitSquare, G.edge e t ≠ g z := fun e t ht z hz h =>
    hoff z hz (h ▸ .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))
  refine ⟨g squareCentre,
    { toGraphData := addVertexData G.toGraphData (g squareCentre) a
      vertex_injective := Fin.cons_injective_iff.2 ⟨fun ⟨u, e⟩ => hV u e, G.vertex_injective⟩
      vertex_mem := Fin.cases (hg.mapsTo hc) G.vertex_mem
      isPLPath := G.isPLPath
      edge_zero := G.edge_zero
      edge_one := G.edge_one
      edge_injOn := G.edge_injOn
      edge_mem := fun e t ht => ⟨(G.edge_mem e t ht).1, ?_⟩
      edge_disjoint := G.edge_disjoint
      nodup_halfEdges := Fin.cases List.nodup_nil G.nodup_halfEdges
      mem_halfEdges := ?_
      star := ?_ }, rfl⟩
  · rintro ⟨u, hu⟩
    induction u using Fin.cases with
    | zero => exact hE e t (Ioo_subset_Icc_self ht) _ hc hu.symm
    | succ u => exact (G.edge_mem e t ht).2 ⟨u, hu⟩
  · refine Fin.cases (fun b => ?_) fun u b => ?_
    · obtain ⟨e, _ | _⟩ := b <;> simp [(Fin.succ_ne_zero _)]
    · obtain ⟨e, _ | _⟩ := b
      · exact (G.mem_halfEdges u (e, false)).trans (Fin.succ_inj (a := G.target e)).symm
      · exact (G.mem_halfEdges u (e, true)).trans (Fin.succ_inj (a := G.source e)).symm
  · refine Fin.cases ?_ fun u => ?_
    · refine ⟨g, hg, squareCentre_mem_interior, by simp, by simp, rfl,
        fun i b z hi => by simp at hi, Fin.cases (fun _ => rfl) ?_, ?_⟩
      · rintro e t ht ⟨z, hz, h⟩
        exact absurd h.symm (hE e t ht z hz)
      · rintro u ⟨z, hz, e⟩
        exact absurd (.inl ⟨u, e.symm⟩) (hoff z hz)
    · obtain ⟨f, hf, hs⟩ := G.star u
      obtain ⟨r, hr, hfr, hsmall⟩ := exists_isEmbeddedDisc_homothety hf
        ((isClosed_singleton (x := g squareCentre)).isOpen_compl.mem_nhds
          (hs.2.2.2.1 ▸ hV u))
      have hs' := IsStar.shrink hf.injOn hs
        (fun z hz => isPiece_unitSquare.frontier_subset (hs.2.1 z hz)) hr
      obtain ⟨hm, hfr', hlen, hv, hlegs, huniq, hedge⟩ := hs'
      refine ⟨_, hfr, hm, hfr', hlen, hv, hlegs, Fin.cases (fun ⟨z, hz, e⟩ => ?_) fun w hw => ?_,
        hedge⟩
      · exact absurd e (hsmall z hz).2
      · exact congrArg Fin.succ (huniq w hw)

end BordismPresentation.StringNets
