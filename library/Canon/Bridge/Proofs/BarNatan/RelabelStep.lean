/-
The reading of a relabelling of the record of a link diagram.
-/
import Canon.Bridge.Proofs.BarNatan.StepReading
import Canon.Bridge.Proofs.BarNatan.StepSurface
import Canon.Lemmas.BarNatan.RelabelCode

/-!
# Relabellings of records

A relabelling of a record turns the darts and renumbers; on the codes, whose slots start at the
incoming under strand, it is a relabelling, with the same signed cylinders as chain map.

## Main results

* `BarNatan.OrientedTangleDiagram.IsRelabelling.relabelling`: the relabelling of the codes;
* `BarNatan.MovieStep.hasReading_relabel`: the reading of the step.
-/

namespace BarNatan

open CategoryTheory
open Canon.LinkHomology (inversionsOn)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

namespace OrientedTangleDiagram

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

theorem IsRelabelling.slotDart_map (h : X.IsRelabelling Y e r π)
    (x : Fin X.numCrossings × Fin 4) :
    (toPD Y).slotDart (toOrientation Y) (Prod.map e id x) =
      dartOf (TangleDiagram.relabel e r (Sum.inr ⟨((toPD X).slotDart (toOrientation X) x).1,
        ((toPD X).slotDart (toOrientation X) x).2⟩)) :=
  (Diagram.PD.IsIsoVia.dartEquiv_slotDart h.isIsoVia
    (fun d => h.2.2.1 (Sum.inr ⟨d.1, d.2⟩)) x).symm

theorem IsRelabelling.dartSlot_map (h : X.IsRelabelling Y e r π) (c : Fin X.numCrossings)
    (p : Fin 4) : Y.dartSlot (e c) (p + r c) = Prod.map e id (X.dartSlot c p) := by
  apply ((toPD Y).slotDart (toOrientation Y)).injective
  refine (Y.slotDart_dartSlot _ _).trans (Eq.trans ?_ (h.slotDart_map _).symm)
  erw [X.slotDart_dartSlot]
  rfl

theorem IsRelabelling.isPositiveAt_eq (h : X.IsRelabelling Y e r π) (c : Fin X.numCrossings) :
    (toPD Y).isPositiveAt (toOrientation Y) (e c) =
      (toPD X).isPositiveAt (toOrientation X) c := by
  have h1 := h.2.2.1 (Sum.inr ⟨((toPD X).slotDart (toOrientation X) (c, 1)).1,
    ((toPD X).slotDart (toOrientation X) (c, 1)).2⟩)
  have hY := (toPD Y).out_slotDart (toOrientation Y) (Prod.map e id (c, 1))
  have hX := (toPD X).out_slotDart (toOrientation X) (c, 1)
  erw [h.slotDart_map] at hY
  exact hY.symm.trans (h1.trans hX)

/-- The relabelling of the codes under a relabelling of records. -/
def IsRelabelling.relabelling (h : X.IsRelabelling Y e r π) :
    X.linkCode.Relabelling Y.linkCode where
  crossing := e
  circle := π
  isPositive_eq := h.isPositiveAt_eq
  edge_eq x := by
    apply ((toPD Y).slotDart (toOrientation Y)).injective
    erw [Diagram.PD.slotDart_toLinkDiagram_edge, h.slotDart_map, h.slotDart_map,
      Diagram.PD.slotDart_toLinkDiagram_edge]
    exact (h.isIsoVia.2.1 _ _).symm

/-- The colours of the regions of a relabelled record. -/
theorem IsRelabelling.leftColour_point (h : X.IsRelabelling Y e r π)
    (p : Canon.LinkHomology.MarkedPoint X.linkCode.toUnorientedDiagram) :
    Y.leftColour (h.relabelling.point p) = X.leftColour p := by
  obtain ⟨hp, -, hs, eR, hR, hb, hside, hleft⟩ := id h
  have hf : (fun i => Y.regionColour (eR i)) = X.regionColour := by
    refine X.eq_regionColour ?_ (fun x => ?_) fun l => ?_
    · rw [← hb]
      exact Y.regionColour_base
    · rw [← hR, ← hR, ← hp]
      exact Y.regionColour_pair _
    · have := Y.not_isDiag_regionColour_sides (π l)
      rwa [hside, Sym2.map_map] at this
  rcases p with x | l
  · show Y.pointLeftColour (Sum.inr ⟨((toPD Y).slotDart (toOrientation Y) (Prod.map e id x)).1,
      ((toPD Y).slotDart (toOrientation Y) (Prod.map e id x)).2⟩) = _
    erw [h.slotDart_map, leftColour_inl]
    erw [inr_dartOf]
    unfold pointLeftColour
    erw [hR, hs]
    exact congrArg (· ^^ _) (congrFun hf _)
  · show Y.regionColour (Y.left (π l)) = _
    erw [hleft, leftColour_inr]
    exact congrFun hf _

/-- The sign of a renumbering of crossings counts the reversed pairs. -/
theorem cubeInvSign_eq_inversionsOn (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (s : X.State) :
    cubeInvSign inferInstance (LinearOrder.lift' e e.injective) s =
      (-1) ^ inversionsOn e (X.stateSet s) := by
  classical
  unfold cubeInvSign cubeInv inversionsOn
  congr 1
  rw [← Finset.sum_product', ← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.coe_filter, Finset.mem_product, mem_stateSet, Set.mem_ofPred_eq, and_assoc]
  exact Iff.rfl

theorem image_stateSet_eq_iff {s : X.State} {t : Y.State} :
    Y.stateSet t = (X.stateSet s).image e ↔ ∀ c, t (e c) = s c := by
  simp only [Finset.ext_iff, Finset.mem_image, mem_stateSet, e.surjective.forall]
  refine forall_congr' fun c => ?_
  simp only [e.injective.eq_iff, exists_eq_right]
  exact Bool.eq_iff_iff.symm

/-- The entries of a relabelling on the codes. -/
theorem IsRelabelling.codeEntry_relabelEntry (h : X.IsRelabelling Y e r π)
    (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar) (s : X.State) (t : Y.State) :
    Canon.LinkHomology.MovieStep.relabelEntry ℤ hX hY h.relabelling (X.stateSet s) (Y.stateSet t) =
      codeEntry hX hY (relabelEntry e r π s t) := by
  classical
  by_cases hst : ∀ c, t (e c) = s c
  swap
  · refine (if_neg fun hB => hst (image_stateSet_eq_iff.1 hB)).trans ?_
    rw [relabelEntry, if_neg hst, codeEntry_zero]
  refine (if_pos (image_stateSet_eq_iff.2 hst)).trans ?_
  rw [relabelEntry, if_pos hst, cubeInvSign_eq_inversionsOn]
  unfold codeEntry
  rw [Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine (int_smul_eq_zsmul _ _ _).trans (congrArg _ (Eq.symm ?_))
  refine codeEntry_ofRel_graph hX hY (φ := h.relabelling.point) (fun l l' hl => ?_)
    fun p l l' hl hl' => ?_
  · rcases l with n | ⟨_, l⟩ | γ <;> rcases l' with n' | ⟨_, l'⟩ | γ' <;>
      first | exact hl.elim | exact Fin.elim0 l | exact Fin.elim0 l' | skip
    · exact ⟨Sum.inr n, rfl, congrArg (fun k => closedCircleOf hY _ (Sum.inr k)) hl⟩
    · obtain ⟨c, p, hγ, hγ'⟩ := hl
      refine ⟨Sum.inl (X.dartSlot c p), ?_, ?_⟩
      · rw [← loopCircleEquiv_dartLoop]
        exact congrArg _ (congrArg (fun q => Sum.inr (Sum.inr q)) (Subtype.ext hγ))
      · refine (congrArg (fun d => closedCircleOf hY _ (Sum.inl d)) (h.dartSlot_map c p).symm).trans
          ((Y.loopCircleEquiv_dartLoop hY t _ _).symm.trans ?_)
        exact congrArg _ (congrArg (fun q => Sum.inr (Sum.inr q)) (Subtype.ext hγ'))
  · refine .rel _ _ ⟨l, l', rfl, rfl, ?_⟩
    rcases p with x | k
    · obtain ⟨⟨c, p⟩, rfl⟩ : ∃ d : Fin X.numCrossings × Fin 4, X.dartSlot d.1 d.2 = x :=
        ⟨(toPD X).slotDart (toOrientation X) x, Equiv.symm_apply_apply _ x⟩
      obtain rfl := (X.loopCircleEquiv hX s).injective
        (hl.trans (X.loopCircleEquiv_dartLoop hX s c p).symm)
      obtain rfl := (Y.loopCircleEquiv hY t).injective ((hl'.trans
        (congrArg (fun d => closedCircleOf hY _ (Sum.inl d)) (h.dartSlot_map c p).symm)).trans
          (Y.loopCircleEquiv_dartLoop hY t _ _).symm)
      exact ⟨c, p, rfl, rfl⟩
    · obtain rfl := (X.loopCircleEquiv hX s).injective
        (hl.trans (X.loopCircleEquiv_inl hX s k).symm)
      obtain rfl := (Y.loopCircleEquiv hY t).injective
        (hl'.trans (Y.loopCircleEquiv_inl hY t (π k)).symm)
      exact rfl

end OrientedTangleDiagram

namespace MovieStep

open OrientedTangleDiagram

/-- The relabelling of the codes underlies a relabelling of a record. -/
theorem underlies_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    (Canon.LinkHomology.DressedStep.plain (.relabel h.relabelling)).Underlies
      (MovieStep.relabel e r π h).toKnot := by
  refine Canon.LinkHomology.DressedStep.underlies_plain (P := X.toCode) (Q := Y.toCode)
    rfl (fun x y => ?_) (fun k l => eq_comm) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  constructor
  · intro hy
    have : y = Prod.map e id x := ((toPD Y).slotDart (toOrientation Y)).injective
      ((show (toPD Y).slotDart (toOrientation Y) y = _ from hy).trans (h.slotDart_map x).symm)
    subst this
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain rfl : y = Prod.map e id x := Prod.ext h1 h2
    exact h.slotDart_map x

/-- A relabelling of a record is read as the relabelling of the codes. -/
theorem hasReading_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    (MovieStep.relabel e r π h).HasReading := by
  refine .of_step (.relabel h.relabelling) ?_ h.leftColour_point fun hX hY so so' r' B B' => ?_
  · exact underlies_relabel e r π h
  · exact chainEntry_codeMap hX hY _ _
      (E := Canon.LinkHomology.MovieStep.relabelEntry ℤ hX hY h.relabelling)
      (fun s t => h.codeEntry_relabelEntry hX hY s t) r' B B'

end MovieStep

end BarNatan
