/-
The readings of all steps between records from those of third moves.
-/
import Canon.BarNatan.MovieMap.Proofs.Readings
import Canon.Bridge.Proofs.BarNatan.KinkStep
import Canon.Bridge.Proofs.BarNatan.ReversedMap
import Canon.Bridge.Proofs.BarNatan.SaddleStep

/-!
# The readings of all steps from those of third moves

A reading of a third move by a move of codes, read backwards, is one of its inverse.  First
moves and saddles have readings, so those of the third moves give every step a reading with its
points off the bigon.

## Main definitions

* `BarNatan.MovieStep.HasMoveReading`: a reading by a Reidemeister move between relabellings.

## Main results

* `BarNatan.MovieStep.hasReading_thirdStepInv`: the inverse of a third move;
* `BarNatan.hasReadings_of_thirdSteps`: all steps.
-/

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (DressedStep ReidemeisterMove)

noncomputable section

namespace BarNatan

open OrientedTangleDiagram (codeMap triangle triangle')

namespace MovieStep

/-- The step has a reading by a move, not undone, between relabellings. -/
def HasMoveReading {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : Prop :=
  ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State),
    ∃ (S S' : Canon.LinkDiagram) (m : ReidemeisterMove S S') (pre : X.linkCode.Relabelling S)
      (post : S'.Relabelling Y.linkCode),
      let μ : DressedStep X.linkCode Y.linkCode := ⟨S, S', pre, .move m, post⟩
      μ.Underlies σ.toKnot ∧ μ.Compat X.leftColour Y.leftColour ∧
        μ.IsKobMap hX hY ((toKobUpToSign ℤ).map (codeMap hX hY so so' (σ.map so so')))

theorem HasMoveReading.hasReading {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (h : σ.HasMoveReading) : σ.HasReading := fun hX hY so so' => by
  obtain ⟨S, S', m, pre, post, hu, hc, hg⟩ := h hX hY so so'
  exact ⟨⟨S, S', pre, .move m, post⟩, hu, hc, hg⟩

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')

/-- A reading of a third move by a move, read backwards, is a reading of its inverse. -/
theorem hasReading_thirdStepInv (hr : (thirdStep D T J ν hJ J' ν' hJ').HasMoveReading) :
    (thirdStepInv D T J ν hJ J' ν' hJ').HasReading := by
  intro hY hX so' so
  obtain ⟨S, S', M, pre, post, hu, hc, hg⟩ := hr hX hY so so'
  exact ⟨DressedStep.reversed M pre post,
    underlies_thirdStepInv D T J ν hJ J' ν' hJ' hu hu.1
      (DressedStep.reversed_stepRel M pre post),
    DressedStep.compat_reversed M pre post hc,
    DressedStep.isKobMap_reversed hg
      (toKobUpToSign_thirdStepInv_comp D T J ν hJ J' ν' hJ' hX hY so so')⟩

end MovieStep

/-- Every step between records has a reading with its points off the bigon as soon as every
third move between records has a reading by a move. -/
theorem hasReadings_of_thirdSteps
    (h : ∀ {d : ℕ} {p : Equiv.Perm (Fin 3)} {a b c : Bool} {ss : Fin d → List Bool}
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive (triangle p a b c) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle p a b c) T))) ≃
        D.SeamLoop (withActive (triangle p a b c) T))
      (hJ : D.IsRegionGluing (withActive (triangle p a b c) T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive (triangle' p a b c) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' p a b c) T))) ≃
        D.SeamLoop (withActive (triangle' p a b c) T))
      (hJ' : D.IsRegionGluing (withActive (triangle' p a b c) T) J'),
      (MovieStep.thirdStep D T J ν hJ J' ν' hJ').HasMoveReading) :
    HasReadings :=
  hasReadings_of_cases fun D _ _ lσ T _ J ν hJ _ J' ν' hJ' hl => by
    cases lσ with
    | r1 b a => exact MovieStep.hasReading_act_r1 D T J' ν' hJ' J ν hJ
    | r1Inv b a => exact MovieStep.hasReading_act_r1Inv D T J ν hJ J' ν' hJ'
    | r3 p a b c => exact (h D T J ν hJ J' ν' hJ').hasReading
    | r3Inv p a b c =>
      exact MovieStep.hasReading_thirdStepInv D T J' ν' hJ' J ν hJ (h D T J' ν' hJ' J ν hJ)
    | saddle a => exact MovieStep.hasReading_saddle D T J ν hJ J' ν' hJ'
    | _ => exact hl.elim

end BarNatan

end
