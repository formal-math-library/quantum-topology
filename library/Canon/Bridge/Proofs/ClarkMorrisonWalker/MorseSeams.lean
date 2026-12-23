/-
The seams of births, deaths and saddles, and of relabellings, on the crossings.
-/
import Canon.Bridge.Proofs.BarNatan.EqualArcs
import Canon.Bridge.Proofs.BarNatan.RelabelStep
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeStateSurface
import Canon.Bridge.Proofs.ClarkMorrisonWalker.OutsideMarks
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# The seams of Morse steps and relabellings

In a hole without crossings two states agree outside when they are one state under the renumbering
of the crossings, and then every mark lies on a vertical seam to its copy.  The same holds for the
states of a relabelling.

## Main results

* `ClarkMorrisonWalker.isDisoriented_iff_isPositive`: the disoriented crossings of a state by the
  signs of the code;
* `ClarkMorrisonWalker.agreesOutside_iff`: the states of a Morse step;
* `ClarkMorrisonWalker.actMate_id_inl`, `actMate_id_inr`, `relabelMate_inl`, `relabelMate_inr`:
  the seams;
* `ClarkMorrisonWalker.codeMate_actMate`, `codeMate_relabelMate`: on the codes with fixed slots
  they are the seams along the bijection of the crossings.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode

/-- Seams that take every mark of a state to its copy are, on the codes with fixed slots, those
along the bijection of the crossings. -/
theorem codeMate_eq_crossingMate {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    {s : P.State} {s' : P'.State} {B : Finset (Fin P.numCrossings)}
    {B' : Finset (Fin P'.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ s' c = true)
    (e : Fin P.numCrossings ≃ Fin P'.numCrossings)
    (mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s')
    (hl : ∀ x, ∃ hx, mate (Sum.inl x) = Sum.inr (⟨e x.1.1, hx⟩, x.2))
    (hr : ∀ x, ∃ hx, mate (Sum.inr x) = Sum.inl (⟨e.symm x.1.1, hx⟩, x.2)) :
    Diagram.PD.codeMate hB hB' mate =
      Canon.ClarkMorrisonWalker.crossingMate (D := P.toLinkDiagram o) (D' := P'.toLinkDiagram o')
        e B B' := by
  funext n
  rcases n with n | n
  · obtain ⟨x, rfl⟩ := (P.codeMark o hB).surjective n
    obtain ⟨hx, h⟩ := hl x
    show Sum.map _ _ (mate (Sum.inl ((P.codeMark o hB).symm (P.codeMark o hB x)))) = _
    rw [Equiv.symm_apply_apply, h]
    refine Eq.symm ?_
    unfold Canon.ClarkMorrisonWalker.crossingMate
    exact dif_pos ((P'.isDisorientedAt_toLinkDiagram o' hB' _).2 hx)
  · obtain ⟨x, rfl⟩ := (P'.codeMark o' hB').surjective n
    obtain ⟨hx, h⟩ := hr x
    show Sum.map _ _ (mate (Sum.inr ((P'.codeMark o' hB').symm (P'.codeMark o' hB' x)))) = _
    rw [Equiv.symm_apply_apply, h]
    refine Eq.symm ?_
    unfold Canon.ClarkMorrisonWalker.crossingMate
    exact dif_pos ((P.isDisorientedAt_toLinkDiagram o hB _).2 hx)

/-- A state resolves a crossing in the disoriented way if it has the `B`-smoothing exactly at a
positive crossing. -/
theorem isDisoriented_iff_isPositive (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool) (c : Fin X.numCrossings) :
    IsDisoriented X a c ↔ a c = X.linkCode.isPositive c := by
  rw [← isDisorientedAt_linkCode_iff]
  show decide (c ∈ X.stateSet a) = _ ↔ _
  rw [congrFun (X.decide_mem_stateSet a) c]

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J') (h : L.numCrossings = L'.numCrossings)
  (hL : L.numCrossings = 0)

/-- A crossing outside the hole is its copy. -/
theorem actCrossingEquiv_outside (y : Σ j, Fin (T j).numCrossings) :
    actCrossingEquiv T h ((holeCrossing L T).symm (Sum.inr y)) =
      (holeCrossing L' T).symm (Sum.inr y) :=
  actCrossingEquiv_apply (L := L) (L' := L') T h y.1.succ y.2

include hL in
/-- Every crossing is outside the hole. -/
theorem exists_outside (c : Fin (∑ j, (withActive L T j).numCrossings)) :
    ∃ y, c = (holeCrossing L T).symm (Sum.inr y) := by
  rcases hc : holeCrossing L T c with z | y
  · exact (hL ▸ z : Fin 0).elim0
  · exact ⟨y, ((holeCrossing L T).symm_apply_eq.2 hc.symm).symm⟩

include hL in
/-- The states agree outside the hole exactly if they are one state. -/
theorem agreesOutside_iff (a : Fin (∑ j, (withActive L T j).numCrossings) → Bool)
    (a' : Fin (∑ j, (withActive L' T j).numCrossings) → Bool) :
    AgreesOutside L L' T a a' ↔ ∀ c, a' (actCrossingEquiv T h c) = a c := by
  constructor
  · intro ha c
    obtain ⟨y, rfl⟩ := exists_outside T hL c
    rw [actCrossingEquiv_outside]
    exact (ha y).symm
  · intro ha y
    rw [← ha, actCrossingEquiv_outside]

variable {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

include hL in
/-- The copy of a disoriented crossing is disoriented. -/
theorem isDisoriented_actCrossingEquiv_iff (ha : AgreesOutside L L' T a a')
    (c : Fin (D.composite (withActive L T) J ν hJ).numCrossings) :
    IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a' (actCrossingEquiv T h c) ↔
      IsDisoriented (D.composite (withActive L T) J ν hJ) a c := by
  rw [isDisoriented_iff_isPositive, isDisoriented_iff_isPositive]
  exact Iff.of_eq (congrArg₂ (fun x y : Bool => x = y) ((agreesOutside_iff T h hL a a').1 ha c)
    (D.isPositiveAt_actCrossingEquiv J ν hJ J' ν' hJ' hL c))

include hL in
/-- Before a Morse step every mark lies on the vertical seam to its copy. -/
theorem actMate_id_inl (ha : AgreesOutside L L' T a a')
    (x : RecordMark (D.composite (withActive L T) J ν hJ) a) :
    ∃ hx, actMate D T J ν hJ J' ν' hJ' id (Sum.inl x) =
      (Sum.inr (⟨actCrossingEquiv T h x.1.1, hx⟩, x.2) :
        RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
          RecordMark (D.composite (withActive L' T) J' ν' hJ') a') := by
  obtain ⟨y, hy⟩ := exists_outside T hL x.1.1
  have hx := (isDisoriented_actCrossingEquiv_iff D T J ν hJ J' ν' hJ' h hL ha x.1.1).2 x.1.2
  refine ⟨hx, ?_⟩
  have e : holeCrossing L T x.1.1 = Sum.inr y := by rw [hy, Equiv.apply_symm_apply]
  have hc : (holeCrossing L' T).symm (Sum.inr y) = actCrossingEquiv T h x.1.1 := by
    rw [hy, actCrossingEquiv_outside]
  have hd : IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
      ((holeCrossing L' T).symm (Sum.inr y)) := hc ▸ hx
  simp only [actMate, e, Sum.elim_inr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
  exact congrArg Sum.inr (Prod.ext (Subtype.ext hc) rfl)

include hL in
/-- After a Morse step every mark lies on the vertical seam from its original. -/
theorem actMate_id_inr (ha : AgreesOutside L L' T a a')
    (x : RecordMark (D.composite (withActive L' T) J' ν' hJ') a') :
    ∃ hx, actMate D T J ν hJ J' ν' hJ' id (Sum.inr x) =
      (Sum.inl (⟨(actCrossingEquiv T h).symm x.1.1, hx⟩, x.2) :
        RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
          RecordMark (D.composite (withActive L' T) J' ν' hJ') a') := by
  obtain ⟨y, hy⟩ := exists_outside T hL ((actCrossingEquiv T h).symm x.1.1)
  have hx' : x.1.1 = (holeCrossing L' T).symm (Sum.inr y) := by
    rw [← actCrossingEquiv_outside T h y, ← hy, Equiv.apply_symm_apply]
  have hx := (isDisoriented_actCrossingEquiv_iff D T J ν hJ J' ν' hJ' h hL ha
    ((actCrossingEquiv T h).symm x.1.1)).1 (by rw [Equiv.apply_symm_apply]; exact x.1.2)
  refine ⟨hx, ?_⟩
  have e : holeCrossing L' T x.1.1 = Sum.inr y := by rw [hx', Equiv.apply_symm_apply]
  have hd : IsDisoriented (D.composite (withActive L T) J ν hJ) a
      ((holeCrossing L T).symm (Sum.inr y)) := hy ▸ hx
  simp only [actMate, e, Sum.elim_inr, markAt, dif_pos hd, Option.map_some, Option.getD_some]
  exact congrArg Sum.inl (Prod.ext (Subtype.ext hy.symm) rfl)

include hL in
/-- **The seams of a birth, a death or a saddle** are those along the bijection of the
crossings. -/
theorem codeMate_actMate (ha : AgreesOutside L L' T a a')
    {B : Finset (Fin (D.composite (withActive L T) J ν hJ).numCrossings)}
    {B' : Finset (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings)}
    (hB : ∀ c, c ∈ B ↔ a c = true) (hB' : ∀ c, c ∈ B' ↔ a' c = true) :
    Diagram.PD.codeMate hB hB' (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a')) =
      Canon.ClarkMorrisonWalker.crossingMate
        (D := (D.composite (withActive L T) J ν hJ).linkCode)
        (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode)
        (actCrossingEquiv T h) B B' :=
  codeMate_eq_crossingMate (o := (D.composite (withActive L T) J ν hJ).toCode.2)
    (o' := (D.composite (withActive L' T) J' ν' hJ').toCode.2) hB hB' (actCrossingEquiv T h) _
    (actMate_id_inl D T J ν hJ J' ν' hJ' h hL ha) (actMate_id_inr D T J ν hJ J' ν' hJ' h hL ha)

end Act

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
  {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}

/-- The copy of a disoriented crossing under a relabelling is disoriented. -/
theorem isDisoriented_relabel_iff (h : X.IsRelabelling Y e r π) (ha : ∀ c, a' (e c) = a c)
    (c : Fin X.numCrossings) : IsDisoriented Y a' (e c) ↔ IsDisoriented X a c := by
  rw [isDisoriented_iff_isPositive, isDisoriented_iff_isPositive, ha]
  exact Iff.of_eq (congrArg (a c = ·) (h.isPositiveAt_eq c))

/-- Before a relabelling every mark lies on the vertical seam to its copy. -/
theorem relabelMate_inl (h : X.IsRelabelling Y e r π) (ha : ∀ c, a' (e c) = a c)
    (x : RecordMark X a) :
    ∃ hx, relabelMate e (Sum.inl x) =
      (Sum.inr (⟨e x.1.1, hx⟩, x.2) : RecordMark X a ⊕ RecordMark Y a') := by
  have hx := (isDisoriented_relabel_iff h ha x.1.1).2 x.1.2
  refine ⟨hx, ?_⟩
  simp only [relabelMate, markAt, dif_pos hx, Option.map_some, Option.getD_some]

/-- After a relabelling every mark lies on the vertical seam from its original. -/
theorem relabelMate_inr (h : X.IsRelabelling Y e r π) (ha : ∀ c, a' (e c) = a c)
    (x : RecordMark Y a') :
    ∃ hx, relabelMate e (Sum.inr x) =
      (Sum.inl (⟨e.symm x.1.1, hx⟩, x.2) : RecordMark X a ⊕ RecordMark Y a') := by
  have hx := (isDisoriented_relabel_iff h ha (e.symm x.1.1)).1
    (by rw [Equiv.apply_symm_apply]; exact x.1.2)
  refine ⟨hx, ?_⟩
  simp only [relabelMate, markAt, dif_pos hx, Option.map_some, Option.getD_some]

/-- **The seams of a relabelling** are those along the bijection of the crossings. -/
theorem codeMate_relabelMate (h : X.IsRelabelling Y e r π) (ha : ∀ c, a' (e c) = a c)
    {B : Finset (Fin X.numCrossings)} {B' : Finset (Fin Y.numCrossings)}
    (hB : ∀ c, c ∈ B ↔ a c = true) (hB' : ∀ c, c ∈ B' ↔ a' c = true) :
    Diagram.PD.codeMate hB hB' (relabelMate e (a := a) (a' := a')) =
      Canon.ClarkMorrisonWalker.crossingMate (D := X.linkCode) (D' := Y.linkCode) e B B' :=
  codeMate_eq_crossingMate (o := X.toCode.2) (o' := Y.toCode.2) hB hB' e _
    (relabelMate_inl h ha) (relabelMate_inr h ha)

end ClarkMorrisonWalker
