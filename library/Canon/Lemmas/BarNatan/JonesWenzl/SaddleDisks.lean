/-
Cobordisms without closed components all of whose components reach the boundary.
-/
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarDegree
import Canon.Lemmas.BarNatan.PlanarMapLabel
import Canon.Lemmas.BarNatan.PlanarGenus

/-!
# Components that reach the boundary

A cobordism whose components all meet the boundary of the disk (`Cobordism.MeetsBoundary`) acquires
no closed component when it is composed with another one, and a planar composition of such
cobordisms is again one when one of its two ends has no loops.  Between two smoothings without
loops with the same arcs, a cobordism of degree `0` without closed components is the product
cobordism, so such composites are found from their degree alone.

## Main results

* `BarNatan.Cobordism.MeetsBoundary`: every component meets the boundary of the disk.
* `BarNatan.Cobordism.MeetsBoundary.closed_comp`, `BarNatan.Cobordism.MeetsBoundary.closed_comp'`:
  no closed component appears in a composite.
* `BarNatan.ArcDiagram.meetsBoundary_map`, `BarNatan.ArcDiagram.meetsBoundary_map'`: planar
  compositions.
* `BarNatan.Cobordism.comp_eq_ofIso`: a composite of total degree `0` between pairings is the
  product cobordism.
-/

namespace BarNatan

variable {k : ℕ}

namespace Cobordism

variable {O O' O'' : Smoothing k}

/-- Every component of the cobordism contains the vertical line over some boundary point. -/
def MeetsBoundary (C : Cobordism O O') : Prop :=
  ∀ x, ∃ i, C.rel.r (Sum.inl i) x

/-- A cobordism between smoothings without loops meets the boundary in every component. -/
theorem meetsBoundary_of_isEmpty [IsEmpty O.Loop] [IsEmpty O'.Loop] (C : Cobordism O O') :
    C.MeetsBoundary
  | Sum.inl i => ⟨i, C.rel.refl _⟩
  | Sum.inr (Sum.inl l) => isEmptyElim l
  | Sum.inr (Sum.inr l) => isEmptyElim l

variable {C : Cobordism O O'} {C' : Cobordism O' O''}

/-- No closed component appears atop a cobordism whose components all meet the boundary. -/
theorem MeetsBoundary.closed_comp (h : C.MeetsBoundary) (C' : Cobordism O' O'') :
    (C.comp C').closed = C.closed + C'.closed := by
  refine closed_comp_of_forall_glue _ _ fun z => ?_
  rcases z with i | l | l | l
  · exact ⟨Sum.inl i, (C.glue C').refl _⟩
  · exact ⟨Sum.inr (Sum.inl l), (C.glue C').refl _⟩
  · obtain ⟨i, hi⟩ := h (Sum.inr (Sum.inr l))
    exact ⟨Sum.inl i, Relation.EqvGen.rel _ _
      (Or.inl ⟨Sum.inr (Sum.inr l), rfl, Sum.inl i, rfl, C.rel.symm hi⟩)⟩
  · exact ⟨Sum.inr (Sum.inr l), (C.glue C').refl _⟩

/-- No closed component appears below a cobordism whose components all meet the boundary. -/
theorem MeetsBoundary.closed_comp' (h : C'.MeetsBoundary) (C : Cobordism O O') :
    (C.comp C').closed = C.closed + C'.closed := by
  refine closed_comp_of_forall_glue _ _ fun z => ?_
  rcases z with i | l | l | l
  · exact ⟨Sum.inl i, (C.glue C').refl _⟩
  · exact ⟨Sum.inr (Sum.inl l), (C.glue C').refl _⟩
  · obtain ⟨i, hi⟩ := h (Sum.inr (Sum.inl l))
    exact ⟨Sum.inl i, Relation.EqvGen.rel _ _
      (Or.inr ⟨Sum.inr (Sum.inl l), rfl, Sum.inl i, rfl, C'.rel.symm hi⟩)⟩
  · exact ⟨Sum.inr (Sum.inr l), (C.glue C').refl _⟩

/-- A renamed product cobordism atop a cobordism adds no closed component. -/
theorem closed_comp_ofIso (C : Cobordism O O') (a : O'.Iso O'') :
    (C.comp (ofIso a)).closed = C.closed := by
  rw [comp_ofIso, transport_closed]

/-- A renamed product cobordism below a cobordism adds no closed component. -/
theorem closed_ofIso_comp (a : O.Iso O') (C : Cobordism O' O'') :
    ((ofIso a).comp C).closed = C.closed := by
  rw [ofIso_comp, transport_closed]

/-- A cobordism of degree `0` without closed components between two pairings with the same arcs
is the product cobordism. -/
theorem eq_ofIso (a : O.Iso O') [IsEmpty O.Loop] (C : Cobordism O O') (hc : C.closed = 0)
    (hd : C.degree = 0) : C = ofIso a := by
  have h : C.comp (ofIso a.symm) = Cobordism.id O :=
    eq_id_of_degree_eq_zero _ (by rw [degree_comp, hd, degree_ofIso, add_zero])
      (by rw [closed_comp_ofIso, hc]; simp)
  have h' := congrArg (fun D : Cobordism O O => D.comp (ofIso a)) h
  simpa only [comp_assoc, ofIso_symm_comp_ofIso, comp_id, id_comp] using h'

/-- A composite of total degree `0` between two pairings with the same arcs, one of whose factors
meets the boundary in every component, is the product cobordism. -/
theorem comp_eq_ofIso {B : Smoothing k} (a : O.Iso O') [IsEmpty O.Loop] (C : Cobordism O B)
    (D : Cobordism B O') (hC : C.closed = 0) (hD : D.closed = 0)
    (hm : C.MeetsBoundary ∨ D.MeetsBoundary) (hd : C.degree + D.degree = 0) :
    C.comp D = ofIso a := by
  refine eq_ofIso a _ ?_ ((degree_comp C D).trans hd)
  rcases hm with hm | hm
  · rw [hm.closed_comp, hC, hD, add_zero]
  · rw [hm.closed_comp', hC, hD, add_zero]

end Cobordism

namespace ArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {O O' : ∀ i, Smoothing (ks i)}

/-- A curve that is not closed runs to the outer circle. -/
theorem exists_curve_to_outer (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    [IsEmpty (D.smoothing O).Loop]
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    ∃ q : Fin k, (curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive).r z (Sum.inl (Sum.inl q)) := by
  by_contra h
  simp only [not_exists] at h
  refine IsEmpty.false (α := (D.smoothing O).Loop) (Sum.inr (Sum.inr ⟨Quotient.mk _ z, ?_⟩))
  intro x hx hfix
  obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
  exact h q (Setoid.symm' _ (Quotient.exact hx))

/-- If every marked point reaches the outer circle in the glued surface, every component of a
planar composition of cobordisms that meet the boundary does. -/
theorem meetsBoundary_map_of_forall (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    (hD : D.loops = 0) (hC : ∀ i, (C i).MeetsBoundary)
    (hend : ∀ x, ∃ q, (D.mapGlue C).r (D.outPort O O' (Sum.inl q)) (D.endVertex O O' x)) :
    (D.map C).MeetsBoundary := by
  have hhole : ∀ i p, ∃ q,
      (D.mapGlue C).r (D.outPort O O' (Sum.inl q)) (D.holePort O O' i p) := fun i p => by
    obtain ⟨j, hj⟩ := hC i p
    obtain ⟨q, hq⟩ := hend (Sum.inr ⟨i, j⟩)
    exact ⟨q, (D.mapGlue C).trans hq
      (Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, hj⟩))⟩
  rintro (q | (l | ⟨i, l⟩ | γ) | (l | ⟨i, l⟩ | γ))
  · exact ⟨q, (D.map C).rel.refl _⟩
  · exact (hD ▸ l : Fin 0).elim0
  · obtain ⟨q, hq⟩ := hhole i (Sum.inr (Sum.inl l))
    exact ⟨q, (D.mapGlue C).trans hq ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    obtain ⟨q, hq⟩ := hend (seamEnd z)
    rw [← seamVertex_eq_endVertex] at hq
    exact ⟨q, (D.mapGlue C).trans hq ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))))⟩
  · exact (hD ▸ l : Fin 0).elim0
  · obtain ⟨q, hq⟩ := hhole i (Sum.inr (Sum.inr l))
    exact ⟨q, (D.mapGlue C).trans hq ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))))⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    obtain ⟨q, hq⟩ := hend (seamEnd z)
    rw [← seamVertex_eq_endVertex] at hq
    exact ⟨q, (D.mapGlue C).trans hq ((D.mapGlue C).symm (Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))))⟩

/-- A planar composition of cobordisms that meet the boundary in every component meets it so
when its bottom has no loops. -/
theorem meetsBoundary_map (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    [IsEmpty (D.smoothing O).Loop] (hC : ∀ i, (C i).MeetsBoundary) :
    (D.map C).MeetsBoundary := by
  refine D.meetsBoundary_map_of_forall C ?_ hC fun x => ?_
  · by_contra hD
    exact IsEmpty.false (α := (D.smoothing O).Loop) (Sum.inl ⟨0, Nat.pos_of_ne_zero hD⟩)
  obtain ⟨q, hq⟩ := D.exists_curve_to_outer O (Sum.inl x)
  exact ⟨q, (D.mapGlue C).symm (D.mapGlue_seamVertex_of_curveSetoid C hq)⟩

/-- A planar composition of cobordisms that meet the boundary in every component meets it so
when its top has no loops. -/
theorem meetsBoundary_map' (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))
    [IsEmpty (D.smoothing O').Loop] (hC : ∀ i, (C i).MeetsBoundary) :
    (D.map C).MeetsBoundary := by
  refine D.meetsBoundary_map_of_forall C ?_ hC fun x => ?_
  · by_contra hD
    exact IsEmpty.false (α := (D.smoothing O').Loop) (Sum.inl ⟨0, Nat.pos_of_ne_zero hD⟩)
  obtain ⟨q, hq⟩ := D.exists_curve_to_outer O' (Sum.inl x)
  exact ⟨q, (D.mapGlue C).symm (D.mapGlue_seamVertex_of_curveSetoid' C hq)⟩

end ArcDiagram

end BarNatan
