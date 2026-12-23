/-
The readings of all steps of movies.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonStepReading
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkChain
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseStepReadings

/-!
# The readings of the steps of movies

Each step of a movie is a relabelling, a birth, a death, a saddle or a Reidemeister move, so every
step has a reading once third moves have theirs: the removals and the inverse third move are read
by the moves undone.

## Main result

* `ClarkMorrisonWalker.hasStepReading_of_thirdMove`.
-/

noncomputable section

open BarNatan
open BarNatan.OrientedTangleDiagram (triangle triangle')

namespace ClarkMorrisonWalker


/-- **Every step has a reading**, if third moves inside diagrams are read by third moves of the
codes. -/
theorem hasStepReading_of_thirdMove
    (h₃ : ∀ {d : ℕ} {ss : Fin d → List Bool} {p : Equiv.Perm (Fin 3)} {a b c : Bool}
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
      (T : ∀ j, OrientedTangleDiagram (ss j))
      {m : ℕ} (J : D.PieceRegion (withActive (triangle p a b c) T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle p a b c) T))) ≃
        D.SeamLoop (withActive (triangle p a b c) T))
      (hJ : D.IsRegionGluing (withActive (triangle p a b c) T) J)
      {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' p a b c) T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' p a b c) T))) ≃
        D.SeamLoop (withActive (triangle' p a b c) T))
      (hJ' : D.IsRegionGluing (withActive (triangle' p a b c) T) J'),
      HasMoveStepReading (MovieStep.act D (.r3 p a b c) T J ν hJ J' ν' hJ'))
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : HasStepReading σ := by
  cases σ with
  | relabel e r π h => exact hasStepReading_relabel e r π h
  | act D σ T J ν hJ J' ν' hJ' =>
    cases σ with
    | r1 b a =>
      exact hasStepReading_r1 D T J' ν' hJ' J ν hJ
        (hasMoveStepReading_r1Inv D T J' ν' hJ' J ν hJ)
    | r1Inv b a => exact (hasMoveStepReading_r1Inv D T J ν hJ J' ν' hJ').hasStepReading
    | r2 a c =>
      exact hasStepReading_r2 D T J' ν' hJ' J ν hJ
        (hasMoveStepReading_r2Inv D T J' ν' hJ' J ν hJ)
    | r2Inv a c => exact (hasMoveStepReading_r2Inv D T J ν hJ J' ν' hJ').hasStepReading
    | r3 p a b c => exact (h₃ D T J ν hJ J' ν' hJ').hasStepReading
    | r3Inv p a b c =>
      exact hasStepReading_r3Inv D T J' ν' hJ' J ν hJ (h₃ D T J' ν' hJ' J ν hJ)
    | birth b => exact hasStepReading_birth D T b J ν hJ J' ν' hJ'
    | death b => exact hasStepReading_death D T b J' ν' hJ' J ν hJ
    | saddle s => exact hasStepReading_saddle D T J ν hJ J' ν' hJ'

end ClarkMorrisonWalker

end
