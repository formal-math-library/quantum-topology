import Canon.Bridge.Proofs.KhovanovRozansky.Marks
import Canon.Lemmas.KhovanovRozansky.MarkAdjacency
import Canon.Lemmas.KhovanovRozansky.Moves.Relabel
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.LocalMap

/-!
# Markings of a link diagram and of its translation

A marking of an oriented code is a marking of the translated code: the same numbers of marks on
the same arcs and circles.  The marks next to the slots correspond, and so do the arcs between
marks, head and tail exchanged in the pairs and up to their order.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.toLinkMarking`: the marking of the translated code.
* `Canon.Bridge.KhovanovRozansky.internalMarkEquiv`: its marks are the marks of the code.

## Main results

* `Canon.Bridge.KhovanovRozansky.slotVariable_toLinkMarking`: the marks next to the slots.
* `Canon.Bridge.KhovanovRozansky.cornerVariable_toLinkMarking`: those next to a crossing.
* `Canon.Bridge.KhovanovRozansky.arcs_toLinkMarking_perm`: the arcs.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (LinkMarking isSource DiagramEdge cornerSlot)
open _root_.KhovanovRozansky (Marking linkOrientation allDarts)

/-- The rotation of `Fin N` adds one modulo `N`. -/
theorem mk_add_one_mod_eq_finRotate {N : ℕ} (r : Fin N) (h : (r.1 + 1) % N < N) :
    (⟨(r.1 + 1) % N, h⟩ : Fin N) = finRotate N r := by
  cases N with
  | zero => exact r.elim0
  | succ N => exact Fin.ext (by simp [finRotate_apply, Fin.val_add])

variable {D : Diagram.PD} (o : D.Orientation) (m : Marking (TangleB.PD.ofLinkCode D))

/-- An edge of the translated code as the dart at which it starts. -/
def sourceDart (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o))) :
    {d : (TangleB.PD.ofLinkCode D).Dart // (linkOrientation D o).out d = true} :=
  ⟨Sum.map (D.slotDart o) Fin.elim0 x.1, by
    obtain ⟨y | i, h⟩ := x
    · exact (D.out_slotDart o y).trans h
    · exact i.elim0⟩

theorem sourceDart_bijective : Function.Bijective (sourceDart o) := by
  constructor
  · rintro ⟨y | i, h⟩ ⟨z | j, h'⟩ he
    · obtain rfl := (D.slotDart o).injective (Sum.inl_injective (congrArg Subtype.val he))
      rfl
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  · rintro ⟨d | p, hd⟩
    · obtain ⟨y, rfl⟩ := (D.slotDart o).surjective d
      exact ⟨⟨.inl y, (D.out_slotDart o y).symm.trans hd⟩, rfl⟩
    · exact isEmptyElim p

/-- The edges of the translated code are the oriented arcs of the code. -/
def edgeDartEquiv : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o)) ≃
    {d : (TangleB.PD.ofLinkCode D).Dart // (linkOrientation D o).out d = true} :=
  Equiv.ofBijective _ (sourceDart_bijective o)

/-- The marking of the translated code: the same numbers of marks. -/
def toLinkMarking : LinkMarking (D.toLinkDiagram o) where
  edgeMarks x := m.marks (sourceDart o x).1
  circleMarks := m.loopMarks
  edgeMarks_pos x y z hx hz := by
    obtain ⟨w | i, hw⟩ := x
    · exact m.marks_pos (D.slotDart o w) (D.edge (D.slotDart o w)) rfl
    · exact i.elim0

/-- The marks of the translated marking are the marks of the code. -/
def internalMarkEquiv : (toLinkMarking o m).InternalMark ≃ m.Mark (linkOrientation D o) :=
  (Equiv.sumCongr ((edgeDartEquiv o).sigmaCongrLeft
      (β := fun e : {d // (linkOrientation D o).out d = true} => Fin (m.marks e.1)))
    (Equiv.refl _)).trans
    (Equiv.emptySum (Fin 0 ⊕ Fin 0) _).symm

theorem internalMarkEquiv_inr (f : Fin D.loops) (k : Fin (m.loopMarks f)) :
    internalMarkEquiv o m (.inr ⟨f, k⟩) = m.loopMark (linkOrientation D o) f k :=
  rfl

/-- The variable of the translated marking at a mark of the code. -/
def markVariable (x : m.Mark (linkOrientation D o)) : (toLinkMarking o m).Ring :=
  MvPolynomial.X ((internalMarkEquiv o m).symm x)

theorem markVariable_internalMarkEquiv (u : (toLinkMarking o m).InternalMark) :
    markVariable o m (internalMarkEquiv o m u) = MvPolynomial.X u := by
  rw [markVariable, Equiv.symm_apply_apply]

/-- The marks along an edge correspond. -/
theorem edgePoints_toLinkMarking
    (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o))) :
    (toLinkMarking o m).edgePoints x =
      (m.arcMarks (linkOrientation D o) (sourceDart o x)).map (markVariable o m) := by
  obtain ⟨y | i, h⟩ := x
  · show [] ++ List.ofFn _ ++ [] = List.map _ ([] ++ List.ofFn _ ++ [])
    simp only [List.nil_append, List.append_nil, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k =>
      (markVariable_internalMarkEquiv o m (.inl ⟨⟨.inl y, h⟩, k⟩)).symm)
  · exact i.elim0

/-- The marks next to the slots correspond. -/
theorem slotVariable_toLinkMarking (y : Fin D.numCrossings × Fin 4) :
    (toLinkMarking o m).slotVariable y =
      markVariable o m (m.nearMark (linkOrientation D o) (Sum.inl (D.slotDart o y))) := by
  unfold Canon.LinkHomology.KhovanovRozansky.Marking.slotVariable Marking.nearMark
  by_cases h : isSource (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o)) (.inl y) = true
  · rw [dif_pos h, dif_pos (show (linkOrientation D o).out (Sum.inl (D.slotDart o y)) = true from
      (D.out_slotDart o y).trans h)]
    simp only [edgePoints_toLinkMarking, List.head_map]
    rfl
  · rw [dif_neg h, dif_neg (show ¬(linkOrientation D o).out (Sum.inl (D.slotDart o y)) = true from
      fun h' => h ((D.out_slotDart o y).symm.trans h'))]
    simp only [edgePoints_toLinkMarking, List.getLast_map]
    refine congrArg _ ?_
    unfold Marking.lastMark
    congr 1
    exact congrArg (m.arcMarks (linkOrientation D o))
      (Subtype.ext (congrArg Sum.inl (D.slotDart_toLinkDiagram_edge o y)))

/-- The marks next to a crossing, seen with both strands upwards, correspond. -/
theorem cornerVariable_toLinkMarking (c : D.Crossing) (k : Fin 4) :
    (toLinkMarking o m).cornerVariable c k =
      markVariable o m (m.nearMark (linkOrientation D o)
        (Sum.inl (c, _root_.KhovanovRozansky.outIndex (linkOrientation D o) c +
          ![1, 0, 3, 2] k))) := by
  refine (slotVariable_toLinkMarking o m _).trans ?_
  exact congrArg (fun d => markVariable o m (m.nearMark (linkOrientation D o) (Sum.inl d)))
    (slotDart_cornerSlot D o c k)

/-- An arc, given by tail and head, as a pair of variables, given by head and tail. -/
def arcVariables (p : m.Mark (linkOrientation D o) × m.Mark (linkOrientation D o)) :
    (toLinkMarking o m).Ring × (toLinkMarking o m).Ring :=
  (markVariable o m p.2, markVariable o m p.1)

theorem edgeArcs_toLinkMarking
    (x : DiagramEdge (VirtualTangleDiagram.ofLinkDiagram (D.toLinkDiagram o))) :
    (toLinkMarking o m).edgeArcs x =
      (m.arcsAt (linkOrientation D o) (sourceDart o x).1).map (arcVariables o m) := by
  rw [Canon.LinkHomology.KhovanovRozansky.Marking.edgeArcs, edgePoints_toLinkMarking,
    Marking.arcsAt, dif_pos (sourceDart o x).2, ← List.map_tail, List.zip_map]
  rw [← List.zip_swap (m.arcMarks (linkOrientation D o) (sourceDart o x)), List.map_map]
  rfl

theorem circleArcs_toLinkMarking (f : Fin D.loops) :
    (toLinkMarking o m).circleArcs f =
      (m.loopArcs (linkOrientation D o) f).map (arcVariables o m) := by
  have h : ∀ k, (MvPolynomial.X (.inr ⟨f, k⟩) : (toLinkMarking o m).Ring) =
      markVariable o m (m.loopMark (linkOrientation D o) f k) := fun k =>
    (markVariable_internalMarkEquiv o m (.inr ⟨f, k⟩)).symm
  refine List.ext_getElem (by simp [Canon.LinkHomology.KhovanovRozansky.Marking.circleArcs,
    Canon.LinkHomology.KhovanovRozansky.Marking.circlePoints, Marking.loopArcs]; rfl)
    fun r h₁ h₂ => ?_
  have hr : r < m.loopMarks f := by simpa [Marking.loopArcs] using h₂
  simp only [Canon.LinkHomology.KhovanovRozansky.Marking.circleArcs, List.getElem_zip,
    List.getElem_rotate, Canon.LinkHomology.KhovanovRozansky.Marking.circlePoints,
    List.getElem_ofFn, List.length_ofFn, List.getElem_map, Marking.loopArcs, arcVariables, h]
  congr 3
  exact mk_add_one_mod_eq_finRotate ⟨r, hr⟩ _

/-- The arcs of the translated marking are the arcs of the code, up to their order. -/
theorem arcs_toLinkMarking_perm :
    (toLinkMarking o m).arcs.Perm
      ((m.arcs (linkOrientation D o)).map (arcVariables o m)) := by
  classical
  rw [Canon.LinkHomology.KhovanovRozansky.Marking.arcs, Marking.arcs, List.map_append,
    List.map_flatMap, List.map_flatten, List.map_ofFn]
  refine List.Perm.append ?_ (List.Perm.of_eq ?_)
  · refine (List.Perm.of_eq (List.flatMap_congr fun x _ => edgeArcs_toLinkMarking o m x)).trans ?_
    refine (List.Perm.of_eq (List.flatMap_map (fun x => (sourceDart o x).1)
      (fun d => (m.arcsAt (linkOrientation D o) d).map (arcVariables o m)) _).symm).trans ?_
    refine List.Perm.trans ?_ ((List.Perm.flatMap_right _
      (List.filter_append_perm (fun d => (linkOrientation D o).out d)
        (allDarts (TangleB.PD.ofLinkCode D)))))
    rw [List.flatMap_append]
    refine List.Perm.trans ?_ (List.Perm.of_eq ((List.append_nil _).symm.trans
      (congrArg (_ ++ ·) (List.flatMap_eq_nil_iff.2 fun d hd => ?_).symm)))
    · refine List.Perm.flatMap_right _ ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun d => ?_)
      · refine List.Nodup.map (Subtype.val_injective.comp (sourceDart_bijective o).1) ?_
        unfold Canon.LinkHomology.KhovanovRozansky.Marking.edgeList
        refine List.Nodup.filterMap ?_ ?_
        · intro a b c ha hb
          simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at ha hb
          obtain ⟨_, rfl⟩ := ha
          obtain ⟨_, hb⟩ := hb
          exact (congrArg Subtype.val hb).symm
        · rw [List.finRange_zero, List.map_nil, List.append_nil, List.nodup_flatMap]
          refine ⟨fun c _ => (List.nodup_finRange 4).map fun a b h =>
            (Prod.ext_iff.1 (Sum.inl_injective h)).2,
            (List.nodup_finRange _).imp fun {a b} hab => ?_⟩
          simp only [Function.onFun, List.disjoint_left, List.mem_map]
          rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩
          exact hab (Prod.ext_iff.1 (Sum.inl_injective h)).1.symm
      · exact List.Nodup.filter _
          (_root_.KhovanovRozansky.nodup_allDarts (TangleB.PD.ofLinkCode D).toRaw)
      · simp only [List.mem_filter, _root_.KhovanovRozansky.mem_allDarts, true_and, List.mem_map]
        constructor
        · rintro ⟨x, -, rfl⟩
          exact (sourceDart o x).2
        · intro hd
          obtain ⟨x, hx⟩ := (sourceDart_bijective o).2 ⟨d, hd⟩
          refine ⟨x, ?_, congrArg Subtype.val hx⟩
          obtain ⟨y | i, hy⟩ := x
          · simp [Canon.LinkHomology.KhovanovRozansky.Marking.edgeList, List.mem_filterMap, hy]
          · exact i.elim0
    · simp only [List.mem_filter, Bool.not_eq_true'] at hd
      simp [Marking.arcsAt, hd.2]
  · rw [List.flatMap_def, List.ofFn_eq_map]
    exact congrArg List.flatten (List.map_congr_left fun f _ => circleArcs_toLinkMarking o m f)

end Canon.Bridge.KhovanovRozansky
