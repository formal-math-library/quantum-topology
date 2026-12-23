/-
Ribbon graphs of a bordism between surfaces without marked points.
-/
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Ribbon graphs of a bordism between surfaces without marked points

In a bordism between two decorated surfaces without marked points a ribbon graph has no free
end, and it is drawn as a ribbon graph of the underlying oriented manifold
(`RibbonGraphB.InManifold`) is: the two notions have the same drawings, with the same domains and
the same points.

## Main results

* `CGP.CobordismGraph.exists_of_drawing`: every drawing in the manifold of such a bordism is the
  drawing of a ribbon graph of the bordism.
* `CGP.CobordismGraph.exists_drawing`: conversely, every ribbon graph of such a bordism is drawn
  by a drawing in its manifold.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary without points is the empty boundary. -/
theorem Boundary.eq_empty_of_pts {A : Boundary C} (hA : A.pts = ∅) : A = Boundary.empty := by
  cases A
  simp only [Boundary.empty] at hA ⊢
  subst hA
  rfl

/-- A ribbon diagram between two boundaries without points lies in the open cube. -/
theorem Diagram.support_subset_openCube_of_pts_eq_empty {A B : Boundary C} (D : Diagram A B)
    (hA : A.pts = ∅) (hB : B.pts = ∅) : D.support ⊆ openCube := by
  rintro p (hp | hp)
  · obtain ⟨_, ⟨ρ, rfl⟩, s, hs, rfl⟩ := hp
    refine D.strand_mem_openCube ρ s hs fun e he => ?_
    obtain ⟨top, a, ha, -⟩ := D.free_end (ρ, e) he
    cases top
    · rw [if_neg (by simp), hA] at ha
      exact (Set.notMem_empty a ha).elim
    · rw [if_pos rfl, hB] at ha
      exact (Set.notMem_empty a ha).elim
  · obtain ⟨_, ⟨c, rfl⟩, q, hq, rfl⟩ := hp
    exact D.plaque_mem_openCube c q hq

end RibbonGraphB

namespace CGP

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

namespace CobordismGraph

/-- Every drawing in the oriented manifold of a bordism between two decorated surfaces without
marked points is the drawing of a ribbon graph of the bordism, with the same diagram, the same
domain of its embedding and the points of the graph that it draws in the manifold. -/
theorem exists_of_drawing (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (P : InManifold.Drawing (WeightModuleB r) W.orientation) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.support = P.graph.support ∧ T'.diagram.figure = P.diagram.figure ∧ T'.nhd = P.nhd := by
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
    ?_, rfl, rfl⟩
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

/-- In a bordism between two decorated surfaces without marked points the drawing of a ribbon
graph has no point on the bottom face of the cube. -/
theorem bottom_eq_empty (hS : S.marks = ∅) (T : CobordismGraph (S := S) (S' := S') W) :
    T.bottom = Boundary.empty := by
  refine Boundary.eq_empty_of_pts (Set.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨p, hp, -⟩ := T.bottom_end a ha
  rw [hS] at hp
  exact Set.notMem_empty p hp

/-- In a bordism between two decorated surfaces without marked points the drawing of a ribbon
graph has no point on the top face of the cube. -/
theorem top_eq_empty (hS' : S'.marks = ∅) (T : CobordismGraph (S := S) (S' := S') W) :
    T.top = Boundary.empty := by
  refine Boundary.eq_empty_of_pts (Set.eq_empty_of_forall_notMem fun a ha => ?_)
  obtain ⟨p, hp, -⟩ := T.top_end a ha
  rw [hS'] at hp
  exact Set.notMem_empty p hp

/-- Every ribbon graph of a non-empty bordism between two decorated surfaces without marked
points is drawn by a drawing in the oriented manifold of the bordism, with the same diagram, the
same domain of its embedding and the same points. -/
theorem exists_drawing (hS : S.marks = ∅) (hS' : S'.marks = ∅) [Nonempty W.carrier]
    (T : CobordismGraph (S := S) (S' := S') W) :
    ∃ P : InManifold.Drawing (WeightModuleB r) W.orientation,
      P.graph.support = T.support ∧ P.diagram.figure = T.diagram.figure ∧ P.nhd = T.nhd := by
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
    hopen (hcube ▸ hsupp) ?_ ?_ ?_, ?_, rfl, rfl⟩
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

end CobordismGraph

end CGP
