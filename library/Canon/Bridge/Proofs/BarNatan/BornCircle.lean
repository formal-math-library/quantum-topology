/-
A circle born in an empty hole, on the codes of the two composites.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeColour
import Canon.Bridge.Proofs.BarNatan.EqualArcs
import Canon.Bridge.Proofs.BarNatan.StepReading
import Canon.Bridge.Proofs.BarNatan.MoveTransfer

/-!
# A circle born in an empty hole

The code of a composite with one circle in the hole `0` is, up to a relabelling, the code of the
composite with nothing there, with one more free circle.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.bornRelabelling`, `bornPoint`: the relabelling and the points;
* `BarNatan.OrientedPlanarArcCode.leftColour_bornPoint`: the colours on the left are kept.
-/

set_option backward.isDefEq.respectTransparency false

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open Canon.LinkHomology (MarkedPoint keptPoint)

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)

theorem sameArcs_circles : SameArcs (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
    ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl := by
  intro x
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · exact c.elim0

variable {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) →
    Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) →
      Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
      T))) ≃
    D.SeamLoop (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T))
  (hJ' : D.IsRegionGluing (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J')

/-- The kinds of closed curves of the two composites: one more is the circle born. -/
def bornKinds :
    ((Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive
        (OrientedTangleDiagram.circles 0 Fin.elim0) T i).arcs.loops) ⊕
        D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)) ⊕ Fin 1 ≃
      (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕
          Σ i, Fin (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T i).arcs.loops) ⊕
        D.SeamLoop (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) where
  toFun := Sum.elim
    (Sum.map
      (Sum.map id fun y => ⟨y.1, Fin.cases (motive := fun i =>
          Fin (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T i).arcs.loops → Fin
              (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T i).arcs.loops)
        (fun l => l.elim0) (fun _ => id) y.1 y.2⟩)
      (seamLoopEquiv D (sameArcs_circles T b)))
    fun _ => Sum.inl (Sum.inr ⟨0, (0 : Fin 1)⟩)
  invFun := Sum.elim
    (Sum.elim (fun l => Sum.inl (Sum.inl (Sum.inl l))) fun y => Fin.cases (motive := fun i =>
        Fin (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T i).arcs.loops → _)
      (fun _ => Sum.inr 0) (fun j l => Sum.inl (Sum.inl (Sum.inr ⟨j.succ, l⟩))) y.1 y.2)
    fun γ => Sum.inl (Sum.inr ((seamLoopEquiv D (sameArcs_circles T b)).symm γ))
  left_inv := by
    rintro (((l | ⟨i, l⟩) | γ) | o)
    · rfl
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 l
      | succ j => rfl
    · exact congrArg (fun γ => Sum.inl (Sum.inr γ)) (Equiv.symm_apply_apply _ γ)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  right_inv := by
    rintro ((l | ⟨i, l⟩) | γ)
    · rfl
    · cases i using Fin.cases with
      | zero =>
        obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) l 0
        rfl
      | succ j => rfl
    · exact congrArg Sum.inr (Equiv.apply_symm_apply _ γ)

/-- The free circles of the composite with the circle, the last being the circle born. -/
def bornCircle : Fin (((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
    hJ)).arcs.loops + 1) ≃ Fin ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _
        => b))) T) J' ν' hJ')).arcs.loops :=
  finSumFinEquiv.symm.trans (((D.loopKind (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
      T) ν).sumCongr (Equiv.refl _)).trans
    ((D.bornKinds T b).trans (D.loopKind (withActive ((OrientedTangleDiagram.circles 1 (fun _ =>
        b))) T) ν').symm))

/-- The relabelling of the code with one more free circle. -/
def bornRelabelling : ((D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
    hJ)).linkCode.addCircle.Relabelling ((D.composite (withActive ((OrientedTangleDiagram.circles 1
        (fun _ => b))) T) J' ν' hJ')).linkCode where
  crossing := actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
      ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl
  circle := D.bornCircle T b J ν hJ J' ν' hJ'
  isPositive_eq := D.isPositiveAt_actCrossingEquiv J ν hJ J' ν' hJ' rfl
  edge_eq := D.edge_actCrossingEquiv J ν hJ J' ν' hJ' rfl (sameArcs_circles T b)

/-- The point after the birth at a point before it. -/
def bornPoint (p : MarkedPoint ((D.composite (withActive (OrientedTangleDiagram.circles 0
    Fin.elim0) T) J ν hJ)).linkCode.toUnorientedDiagram) :
    MarkedPoint ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
        hJ')).linkCode.toUnorientedDiagram :=
  (D.bornRelabelling T b J ν hJ J' ν' hJ').point (keptPoint _ p)

theorem bornPoint_inl (x : Fin ((D.composite (withActive (OrientedTangleDiagram.circles 0
    Fin.elim0) T) J ν hJ)).numCrossings × Fin 4) :
    D.bornPoint T b J ν hJ J' ν' hJ' (Sum.inl x) =
      Sum.inl (Prod.map (actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
          ((OrientedTangleDiagram.circles 1 (fun _ => b)))) T rfl) id x) :=
  rfl

theorem loopKind_bornCircle_castSucc (n : Fin ((D.composite (withActive
    (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).arcs.loops) :
    D.loopKind (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) ν' (D.bornCircle T b
        J ν hJ J' ν' hJ' n.castSucc) =
      D.bornKinds T b (Sum.inl (D.loopKind (withActive (OrientedTangleDiagram.circles 0 Fin.elim0)
          T) ν n)) := by
  rw [bornCircle, Fin.castSucc]
  simp [Equiv.trans_apply]
  exact Equiv.apply_symm_apply _ _

theorem bornPoint_arcLoop (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    D.bornPoint T b J ν hJ J' ν' hJ'
        (Sum.inr (D.arcLoopNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
            l)) =
      Sum.inr (D.arcLoopNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J'
          ν' hJ' l) := by
  refine congrArg Sum.inr ((D.loopKind (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
      T) ν').injective ?_)
  erw [loopKind_bornCircle_castSucc, loopKind_arcLoopNumber, loopKind_arcLoopNumber]
  rfl

theorem bornPoint_pieceLoop (j : Fin d) (l : Fin (T j).arcs.loops) :
    D.bornPoint T b J ν hJ J' ν' hJ'
        (Sum.inr (D.pieceLoopNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν
            hJ j.succ l)) =
      Sum.inr (D.pieceLoopNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J'
          ν' hJ' j.succ l) := by
  refine congrArg Sum.inr ((D.loopKind (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
      T) ν').injective ?_)
  erw [loopKind_bornCircle_castSucc, loopKind_pieceLoopNumber, loopKind_pieceLoopNumber]
  rfl

theorem bornPoint_seam (γ : D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)) :
    D.bornPoint T b J ν hJ J' ν' hJ'
        (Sum.inr (D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
            γ)) =
      Sum.inr (D.seamNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
          hJ'
        (seamLoopEquiv D (sameArcs_circles T b) γ)) := by
  refine congrArg Sum.inr ((D.loopKind (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b)))
      T) ν').injective ?_)
  erw [loopKind_bornCircle_castSucc, loopKind_seamNumber, loopKind_seamNumber]
  rfl

/-- A free circle before the birth, by its kind. -/
theorem exists_bornLoop_cases (n : Fin ((D.composite (withActive (OrientedTangleDiagram.circles 0
    Fin.elim0) T) J ν hJ)).arcs.loops) :
    (∃ l, n = D.arcLoopNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ l) ∨
      (∃ (j : Fin d) (l : Fin (T j).arcs.loops),
        n = D.pieceLoopNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
            j.succ l) ∨
      ∃ γ, n = D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ γ :=
          by
  have hinj := (D.loopKind (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) ν).injective
  rcases hn : D.loopKind (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) ν n with (l |
      ⟨i, l⟩) | γ
  · exact .inl ⟨l, hinj (hn.trans (D.loopKind_arcLoopNumber _ J ν hJ l).symm)⟩
  · cases i using Fin.cases with
    | zero => exact Fin.elim0 l
    | succ j =>
      exact .inr (.inl ⟨j, l, hinj (hn.trans (D.loopKind_pieceLoopNumber _ J ν hJ j.succ l).symm)⟩)
  · exact .inr (.inr ⟨γ, hinj (hn.trans (D.loopKind_seamNumber _ J ν hJ γ).symm)⟩)

/-! ### Colours -/

include hJ in
/-- The colours on the left are kept. -/
theorem leftColour_bornPoint (p : MarkedPoint ((D.composite (withActive
    (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).linkCode.toUnorientedDiagram) :
    ((D.composite (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
        hJ')).leftColour (D.bornPoint T b J ν hJ J' ν' hJ' p) = ((D.composite (withActive
            (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)).leftColour p := by
  rcases p with x | n
  · obtain ⟨c, q, rfl⟩ : ∃ c q, ((D.composite (withActive (OrientedTangleDiagram.circles 0
      Fin.elim0) T) J ν hJ)).dartSlot c q = x :=
      ⟨_, _, Equiv.symm_apply_apply _ x⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    cases i using Fin.cases with
    | zero => exact c.elim0
    | succ j =>
      rw [bornPoint_inl]
      erw [← D.dartSlot_actCrossingEquiv (L := (OrientedTangleDiagram.circles 0 Fin.elim0)) (L' :=
          ((OrientedTangleDiagram.circles 1 (fun _ => b)))) (T := T) (h := rfl)
        J ν hJ J' ν' hJ' rfl, actCrossingEquiv_apply]
      exact D.leftColour_dart_eq T J ν hJ J' ν' hJ' j c q
  · rcases D.exists_bornLoop_cases T J ν hJ n with ⟨l, rfl⟩ | ⟨j, l, rfl⟩ | ⟨γ, rfl⟩
    · rw [bornPoint_arcLoop]
      exact D.leftColour_arcLoopNumber_eq T J ν hJ J' ν' hJ' l
    · rw [bornPoint_pieceLoop]
      exact D.leftColour_pieceLoopNumber_eq T J ν hJ J' ν' hJ' j l
    · obtain ⟨z, hz⟩ := D.exists_inl_of_seamLoop γ
      have hz' : D.placePoint (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J' ν'
          hJ' (Sum.inl z) =
          Sum.inr (D.seamNumber (withActive ((OrientedTangleDiagram.circles 1 (fun _ => b))) T) J'
              ν' hJ'
            (seamLoopEquiv D (sameArcs_circles T b) γ)) := by
        rw [placePoint, (substEndOf_eq_inr_iff _ _).2
          (show Quotient.mk _ (Sum.inl z : Place (withActive ((OrientedTangleDiagram.circles 1 (fun
              _ => b))) T)) = _ from
            seamLoopEquiv_mk D (sameArcs_circles T b) hz)]
        rfl
      have hz₀ : D.placePoint (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
          (Sum.inl z) =
          Sum.inr (D.seamNumber (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ
              γ) := by
        rw [placePoint, (substEndOf_eq_inr_iff _ _).2 hz]
        rfl
      rw [bornPoint_seam, ← hz', ← hz₀]
      exact D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' z

end BarNatan.OrientedPlanarArcCode
