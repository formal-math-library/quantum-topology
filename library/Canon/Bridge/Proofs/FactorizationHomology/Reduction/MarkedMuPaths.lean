/-
The isotopy that carries a disc attached at a marked point to one attached at the puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBeside

/-!
# The shift in the marked surface

In the marked surface glued from the punctured surface and the marked plane, a disc attached at
the marked point is carried to one attached along the collar of the puncture: moved into the glued
punctured plane, exchanged between the two sides and carried through the south. The loops at the
two ends correspond along it.

* `FactorizationHomology.Bridge.muShiftPath`: the isotopy.
* `inTurnBeside`, `outTurnBeside`: the loops of the attached disc, anticlockwise.
* `muShiftPath_loop`: the isotopy carries one loop to the other.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap

/-- Carrying once round commutes with a path of embedded planes. -/
theorem turnLoop_trans_path {g g' : Surface.plane.{u} false ⟶ puncturedPlane.{u}}
    (P : Path g g') : ((turnLoop g).trans P).Homotopic (P.trans (turnLoop g')) :=
  Canon.trans_homotopic_trans_of_square
    ⟨fun p => turned (P p.2) ((p.1 : ℝ) * (2 * π)),
      continuous_turned (P.continuous.comp continuous_snd) (by fun_prop)⟩
    (turnLoop g) (turnLoop g') P P
    (fun t => by simp [turnLoop, turnPath_apply])
    (fun t => by simp [turnLoop, turnPath_apply])
    (fun s => by simp [turned_zero]) (fun s => by simp [turned_two_pi])

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- A disc of the punctured plane glued to the marked plane, beside the punctured surface. -/
abbrev inDiscGlue (g : Surface.plane.{u} false ⟶ puncturedPlane.{u}) :
    markedTriple (unmarked S') (unmarked (Surface.plane.{u} false)) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  discBeside (unmarked S') markedPlane g ≫ glueInBesideSurface S'

/-- A disc of the punctured plane glued to the punctured surface, beside the marked plane. -/
abbrev outDiscGlue (g : Surface.plane.{u} false ⟶ puncturedPlane.{u}) :
    markedTriple (unmarked S') (unmarked (Surface.plane.{u} false)) markedPlane ⟶
      markedPair (unmarked S') markedPlane :=
  discBeside (unmarked S') markedPlane g ≫ glueOutBesideMarked hr

theorem continuous_discGlue
    (F : markedTriple (unmarked S') (unmarked puncturedPlane.{u}) markedPlane ⟶
      markedPair (unmarked S') markedPlane) :
    Continuous fun g : Surface.plane.{u} false ⟶ puncturedPlane.{u} =>
      discBeside (unmarked S') markedPlane g ≫ F :=
  (coveringClass.continuous_comp _ _ _).comp
    ((continuous_discBeside _ _).prodMk continuous_const)

/-- A family of morphisms to the marked surface glued, continuously. -/
def muGlue : C((markedTriple (unmarked S') (unmarked (Surface.plane.{u} false)) markedPlane ⟶
      markedPair (unmarked S') markedPlane),
    (markedTriple (unmarked S') (unmarked (Surface.plane.{u} false)) markedPlane ⟶
      markedOne (ofChart e))) :=
  ⟨fun F => F ≫ glueMu hr,
    (coveringClass.continuous_comp _ _ _).comp (continuous_id.prodMk continuous_const)⟩

/-- A disc glued on either side, in the marked surface. -/
def interchangeAt (g : Surface.plane.{u} false ⟶ puncturedPlane.{u}) :
    Path (muGlue hr (inDiscGlue g)) (muGlue hr (outDiscGlue hr g)) :=
  ((interchangePath hr).symm.map ((coveringClass.continuous_comp _ _ _).comp
      (continuous_const (y := discBeside (unmarked S') markedPlane g) |>.prodMk
        continuous_id))).cast
    (Category.assoc (discBeside (unmarked S') markedPlane g) (glueInBesideSurface S') (glueMu hr))
    (Category.assoc (discBeside (unmarked S') markedPlane g) (glueOutBesideMarked hr) (glueMu hr))

/-- **The shift**: a disc attached at the marked point carried to one attached at the puncture. -/
def muShiftPath : Path (muGlue hr (dotBeside (unmarked S')))
    (muGlue hr (insBeside hr markedPlane)) :=
  (((dotBesidePath S').symm.map (muGlue hr).continuous).trans
    ((interchangeAt hr attachSector).trans
      ((southShift.symm.map (continuous_discGlue (glueOutBesideMarked hr))).map
        (muGlue hr).continuous))).trans
    ((insBesidePath hr).map (muGlue hr).continuous)

/-- The loop of the disc attached at the marked point, beside the punctured surface. -/
def inTurnBeside (S' : Surface.{u} false) :
    Path (dotBeside (unmarked S')) (dotBeside (unmarked S')) :=
  ((dotBesidePath S').symm.trans
    ((turnLoop attachSector).map (continuous_discGlue (glueInBesideSurface S')))).trans
      (dotBesidePath S')

/-- The loop of the disc attached at the puncture, beside the marked plane. -/
def outTurnBeside : Path (insBeside hr markedPlane) (insBeside hr markedPlane) :=
  ((insBesidePath hr).symm.trans
    ((turnLoop westAttach).map (continuous_discGlue (glueOutBesideMarked hr)))).trans
      (insBesidePath hr)

/-- Carrying round commutes with exchanging the sides. -/
theorem turn_trans_interchangeAt (g : Surface.plane.{u} false ⟶ puncturedPlane.{u}) :
    ((((turnLoop g).map (continuous_discGlue (glueInBesideSurface S'))).map
        (muGlue hr).continuous).trans (interchangeAt hr g)).Homotopic
      ((interchangeAt hr g).trans
        (((turnLoop g).map (continuous_discGlue (glueOutBesideMarked hr))).map
          (muGlue hr).continuous)) :=
  Canon.trans_homotopic_trans_of_square
    ⟨fun p => discBeside (unmarked S') markedPlane (turnLoop g p.1) ≫
        (interchangePath hr).symm p.2,
      (coveringClass.continuous_comp _ _ _).comp (((continuous_discBeside _ _).comp
        ((turnLoop g).continuous.comp continuous_fst)).prodMk
          ((interchangePath hr).symm.continuous.comp continuous_snd))⟩
    _ _ _ _
    (fun _ => (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (interchangePath hr).symm.source.symm))
    (fun _ => (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (interchangePath hr).symm.target.symm))
    (fun s => congrArg (fun f => discBeside (unmarked S') markedPlane f ≫
      (interchangePath hr).symm s) (turnLoop g).source.symm)
    (fun s => congrArg (fun f => discBeside (unmarked S') markedPlane f ≫
      (interchangePath hr).symm s) (turnLoop g).target.symm)

/-- Conjugated loops correspond along a path joining the conjugations. -/
theorem trans_homotopic_of_conj {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path c d) (m : Path b c) (l : Path b b) (r : Path c c)
    (h : (l.trans m).Homotopic (m.trans r)) :
    (((p.trans l).trans p.symm).trans ((p.trans m).trans q)).Homotopic
      (((p.trans m).trans q).trans ((q.symm.trans r).trans q)) := by
  refine Path.Homotopic.Quotient.exact ?_
  replace h := Path.Homotopic.Quotient.eq.2 h
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk l)
      (Path.Homotopic.Quotient.mk m), h, Path.Homotopic.Quotient.trans_assoc]

/-- The middle of the shift carries one turn to the other. -/
theorem middle_turn :
    ((((turnLoop attachSector).map (continuous_discGlue (glueInBesideSurface S'))).map
        (muGlue hr).continuous).trans ((interchangeAt hr attachSector).trans
          ((southShift.symm.map (continuous_discGlue (glueOutBesideMarked hr))).map
            (muGlue hr).continuous))).Homotopic
      (((interchangeAt hr attachSector).trans
          ((southShift.symm.map (continuous_discGlue (glueOutBesideMarked hr))).map
            (muGlue hr).continuous)).trans
        (((turnLoop westAttach).map (continuous_discGlue (glueOutBesideMarked hr))).map
          (muGlue hr).continuous)) := by
  refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
  refine ((turn_trans_interchangeAt hr attachSector).hcomp (Path.Homotopic.refl _)).trans ?_
  refine (Path.Homotopic.trans_assoc _ _ _).trans (Path.Homotopic.trans ?_
    (Path.Homotopic.trans_assoc _ _ _).symm)
  refine (Path.Homotopic.refl _).hcomp ?_
  have h := (turnLoop_trans_path southShift.symm).map
    ((muGlue hr).comp ⟨_, continuous_discGlue (glueOutBesideMarked hr)⟩)
  simp only [Path.map_trans] at h
  exact h

/-- **The shift carries the loop at the marked point to the loop at the puncture.** -/
theorem muShiftPath_loop :
    (((inTurnBeside S').map (muGlue hr).continuous).trans (muShiftPath hr)).Homotopic
      ((muShiftPath hr).trans ((outTurnBeside hr).map (muGlue hr).continuous)) := by
  have h := trans_homotopic_of_conj ((dotBesidePath S').symm.map (muGlue hr).continuous)
    ((insBesidePath hr).map (muGlue hr).continuous) _ _ _ (middle_turn hr)
  simpa only [inTurnBeside, outTurnBeside, muShiftPath, Path.map_trans, Path.map_symm,
    Path.symm_symm] using h

end FactorizationHomology.Bridge

end
