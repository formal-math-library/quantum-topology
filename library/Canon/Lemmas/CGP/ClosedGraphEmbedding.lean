/-
Ribbon graphs of a bordism between surfaces without marked points: the embeddings agree.
-/
import Canon.Lemmas.CGP.ClosedGraph
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Ribbon graphs of a bordism without marked points, with their embeddings

Between two decorated surfaces without marked points, a ribbon graph of a bordism and a drawing
in its oriented manifold that corresponds to it (`RibbonGraphB.InManifold.Drawing`) have the same
diagram, the same domain of the embedding, the same embedding and the same points.  So the
ribbon graphs of such a bordism and the ribbon graphs of its oriented manifold
(`RibbonGraphB.InManifold`) are the same figures, up to the parametrisations of their coupons.

## Main results

* `CGP.CobordismGraph.exists_of_drawing_chart`: every drawing in the manifold of such a bordism is
  the drawing of a ribbon graph of the bordism, with the same embedding.
* `CGP.CobordismGraph.exists_drawing_chart`: conversely, every ribbon graph of such a bordism, if
  the bordism is not empty, is drawn by a drawing in its manifold, with the same embedding.
* `CGP.CobordismGraph.exists_of_inManifold`, `CGP.CobordismGraph.exists_inManifold`: the ribbon
  graphs of the manifold of such a bordism are the ribbon graphs of the bordism, with the same
  points, ribbons and coupons; the bordism without points has the empty graph alone, in both
  senses.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

namespace CobordismGraph

/-- Every drawing in the oriented manifold of a bordism between two decorated surfaces without
marked points is the drawing of a ribbon graph of the bordism, with the same diagram, the same
domain of its embedding, the same embedding and the points of the graph that it draws in the
manifold. -/
theorem exists_of_drawing_chart (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.support = P.graph.support ∧ T'.diagram.figure = P.diagram.figure ∧ T'.nhd = P.nhd ∧
        ∀ h, T'.chart h = P.chart := by
  have hsub : P.diagram.support ∩ openCube = P.diagram.support :=
    inter_eq_left.2 (P.diagram.support_subset_openCube_of_pts_eq_empty rfl rfl)
  refine ⟨{ bottom := Boundary.empty
            top := Boundary.empty
            diagram := P.diagram
            nhd := P.nhd
            chart := fun _ => P.chart
            isOpen_nhd := P.isOpen_nhd
            support_subset_nhd := inter_subset_left.trans P.support_subset_nhd
            contMDiffOn_chart := fun _ => P.contMDiffOn_chart
            injOn_chart := fun _ => P.injOn_chart
            preservesAt_chart := fun _ => P.preservesAt_chart
            bottom_end := fun a ha => (Set.notMem_empty a ha).elim
            marks_bottom := fun p hp => by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
            top_end := fun a ha => (Set.notMem_empty a ha).elim
            marks_top := fun p hp => by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim },
    ?_, rfl, rfl, fun _ => rfl⟩
  have hin : W.inEnd '' (MarkedPoint.pt '' S.marks) = ∅ := by
    rw [hS, Set.image_empty, Set.image_empty]
  have hout : W.outEnd '' (MarkedPoint.pt '' S'.marks) = ∅ := by
    rw [hS', Set.image_empty, Set.image_empty]
  rw [CobordismGraph.support, hin, hout, Set.union_empty, Set.union_empty,
    InManifold.Drawing.support_graph]
  change ⋃ _ : P.nhd.Nonempty, P.chart '' (P.diagram.support ∩ openCube) = P.chart '' _
  rw [hsub]
  ext x
  simp only [mem_iUnion, exists_prop, and_iff_right_iff_imp]
  rintro ⟨p, hp, -⟩
  exact ⟨p, P.support_subset_nhd hp⟩

/-- Every ribbon graph of a non-empty bordism between two decorated surfaces without marked
points is drawn by a drawing in the oriented manifold of the bordism, with the same diagram, the
same domain of its embedding, the same embedding and the same points. -/
theorem exists_drawing_chart (hS : S.marks = ∅) (hS' : S'.marks = ∅) [Nonempty W.carrier]
    (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ P : InManifold.Drawing (WeightModuleB r) W.orientation,
      P.graph.support = T.support ∧ P.diagram.figure = T.diagram.figure ∧ P.nhd = T.nhd ∧
        ∀ h, P.chart = T.chart h := by
  obtain ⟨bottom, top, diagram, nhd, chart, hopen, hsupp, hsmooth, hinj, hpres, hbe, hmb, hte,
    hmt⟩ := T
  have hb : bottom = Boundary.empty := bottom_eq_empty hS ⟨bottom, top, diagram, nhd, chart, hopen,
    hsupp, hsmooth, hinj, hpres, hbe, hmb, hte, hmt⟩
  have ht : top = Boundary.empty := top_eq_empty hS' ⟨bottom, top, diagram, nhd, chart, hopen,
    hsupp, hsmooth, hinj, hpres, hbe, hmb, hte, hmt⟩
  subst hb ht
  have hcube : diagram.support ∩ openCube = diagram.support :=
    inter_eq_left.2 (diagram.support_subset_openCube_of_pts_eq_empty rfl rfl)
  classical
  refine ⟨InManifold.Drawing.mk diagram nhd
    (fun p => if h : nhd.Nonempty then chart h p else Classical.arbitrary _)
    hopen (hcube ▸ hsupp) ?_ ?_ ?_, ?_, rfl, rfl, fun h => ?_⟩
  · by_cases h : nhd.Nonempty
    · simpa only [dif_pos h] using hsmooth h
    · exact fun p hp => (h ⟨p, hp⟩).elim
  · by_cases h : nhd.Nonempty
    · simpa only [dif_pos h] using hinj h
    · exact fun p hp => (h ⟨p, hp⟩).elim
  · intro p hp
    have h : nhd.Nonempty := ⟨p, hp⟩
    simpa only [dif_pos h] using hpres h p hp
  · rw [InManifold.Drawing.support_graph]
    change (fun p => if h : nhd.Nonempty then chart h p else Classical.arbitrary _) ''
      diagram.support = _
    rw [CobordismGraph.support, hS, hS']
    simp only [Set.image_empty, Set.union_empty]
    rw [hcube]
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h : nhd.Nonempty := ⟨p, hcube ▸ hsupp <| hcube.symm ▸ hp⟩
      exact ⟨h, p, hp, by simp only [dif_pos h]⟩
    · rintro ⟨h, p, hp, rfl⟩
      exact ⟨p, hp, by simp only [dif_pos h]⟩
  · funext p
    change (if h : nhd.Nonempty then chart h p else Classical.arbitrary _) = _
    simp only [dif_pos h]

/-- The figure of a ribbon graph of a bordism that has the diagram, the domain and the embedding
of a drawing in the manifold of the bordism is, up to the parametrisations of its coupons, the
figure of the graph that the drawing draws in the manifold. -/
theorem figure_isSame_of_drawing (T : CobordismGraph (S := S) (S' := S') W)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation)
    (hfig : T.diagram.figure = P.diagram.figure) (hnhd : T.nhd = P.nhd)
    (hchart : ∀ h, T.chart h = P.chart) : T.figure.IsSame P.graph.figure := by
  have hcube : ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2) =
      P.diagram.figure := by
    refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
    refine P.diagram.support_subset_openCube_of_pts_eq_empty rfl rfl ?_
    rw [Diagram.support_eq_figure]
    exact Or.inl ⟨z, hz, rfl⟩
  have hT : T.figure = ⨆ _ : T.nhd.Nonempty, ManifoldFigure.ofChart P.chart P.diagram.figure := by
    rw [CobordismGraph.figure, hfig, hcube]
    exact iSup_congr fun h => by rw [hchart h]
  rw [hT, InManifold.Drawing.figure_graph]
  by_cases h : T.nhd.Nonempty
  · rw [iSup_pos h]
    exact ManifoldFigure.isSame_ofChart_image _ _
  · have hsupp : P.diagram.support = ∅ :=
      subset_empty_iff.1 ((hnhd ▸ P.support_subset_nhd).trans (not_nonempty_iff_eq_empty.1 h).le)
    rw [Diagram.support_eq_figure, union_empty_iff, image_eq_empty] at hsupp
    have h2 : P.diagram.figure.2 = ∅ := by
      refine eq_empty_of_forall_notMem fun w hw => ?_
      exact hsupp.2.le (mem_iUnion₂.2 ⟨w, hw, mem_range_self ⟨(0, 0), by simp [unitSquare]⟩⟩)
    have h0 : P.diagram.figure = (∅, ∅) := Prod.ext hsupp.1 h2
    rw [iSup_neg h, h0]
    refine ⟨?_, fun w hw => absurd hw (notMem_empty w), ?_⟩
    · exact (image_empty _).symm
    · rintro w ⟨w₀, hw₀, -⟩
      exact absurd hw₀ (notMem_empty w₀)

/-- Every ribbon graph of the oriented manifold of a bordism between two decorated surfaces
without marked points is a ribbon graph of the bordism: there is a ribbon graph of the bordism
with the same points and, up to the parametrisations of the coupons, the same ribbons and
coupons. -/
theorem exists_of_inManifold (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : InManifold (WeightModuleB r) W.orientation) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.support = T.support ∧ T'.figure.IsSame T.figure := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨void hS hS' W, (support_void hS hS' W).trans (InManifold.void_support _).symm,
      .of_eq (figure_void hS hS' W)⟩
  · obtain ⟨T', hsupp, hfig, hnhd, hchart⟩ :=
      exists_of_drawing_chart (S := S) (S' := S') hS hS' P
    exact ⟨T', hsupp, T'.figure_isSame_of_drawing P hfig hnhd hchart⟩

/-- Every ribbon graph of a bordism between two decorated surfaces without marked points is a
ribbon graph of the oriented manifold of the bordism: there is a ribbon graph of the manifold
with the same points and, up to the parametrisations of the coupons, the same ribbons and
coupons.  In the bordism without points both are the empty graph. -/
theorem exists_inManifold (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ T' : InManifold (WeightModuleB r) W.orientation,
      T'.support = T.support ∧ T.figure.IsSame T'.figure := by
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · have hw : IsEmpty (unitSquare → W.carrier) :=
      ⟨fun w => hW.false (w ⟨(0, 0), by simp [unitSquare]⟩)⟩
    refine ⟨InManifold.void _,
      (InManifold.void_support _).trans (eq_empty_of_isEmpty _).symm, .of_eq ?_⟩
    exact Prod.ext (eq_empty_of_isEmpty _) (eq_empty_of_isEmpty _)
  · obtain ⟨P, hsupp, hfig, hnhd, hchart⟩ := exists_drawing_chart hS hS' T
    exact ⟨P.graph, hsupp,
      T.figure_isSame_of_drawing P hfig.symm hnhd.symm fun h => (hchart h).symm⟩

end CobordismGraph

end CGP
