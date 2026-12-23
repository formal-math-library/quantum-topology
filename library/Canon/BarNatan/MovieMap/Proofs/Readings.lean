/-
The readings of the steps between records from the readings of the local moves.
-/
import Canon.BarNatan.MovieMap.Proofs.Functoriality
import Canon.Bridge.Proofs.BarNatan.BigonStep
import Canon.Bridge.Proofs.BarNatan.BirthStep
import Canon.Bridge.Proofs.BarNatan.RelabelStep

/-!
# The readings of the steps between records

A reading of a step that is no second move has its points off the bigon, there being none: a
second move changes the number of crossings by two.  So the readings of relabellings, births and
deaths and of the second move give those of all steps once the first and the third move and the
saddle are read.

## Main results

* `BarNatan.MovieStep.HasReading.hasOuterPoints_of_numCrossings`;
* `BarNatan.hasReadings_of_cases`.
-/

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (DressedStep)

noncomputable section

namespace Canon.LinkHomology.DressedStep

variable {D D' : LinkDiagram}

/-- A dressed step that does not change the number of crossings by two is no second move, so that
its points are off the bigon. -/
theorem hasOuterPoints_of_numCrossings (μ : DressedStep D D')
    (h : D'.numCrossings ≠ D.numCrossings + 2) (h' : D.numCrossings ≠ D'.numCrossings + 2) :
    μ.HasOuterPoints := by
  rcases μ with ⟨S, S', pre, step, post⟩
  have hpre := Fintype.card_congr pre.crossing
  have hpost := Fintype.card_congr post.crossing
  simp only [Fintype.card_fin] at hpre hpost
  cases step with
  | move m =>
    cases m with
    | two M => exact absurd (M.numCrossings_eq) (by omega)
    | _ => trivial
  | unmove m =>
    cases m with
    | two M => exact absurd (M.numCrossings_eq) (by omega)
    | _ => trivial
  | _ => trivial

end Canon.LinkHomology.DressedStep

namespace BarNatan

/-- The crossings of a composite are those in the hole `0` and those in the other holes. -/
theorem OrientedPlanarArcCode.numCrossings_composite_withActive {d : ℕ} {s₀ : List Bool}
    {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J) :
    (D.composite (withActive L T) J ν hJ).numCrossings =
      L.numCrossings + ∑ j, (T j).numCrossings :=
  Fin.sum_univ_succ fun i => (withActive L T i).numCrossings

/-- The local moves whose readings are not a consequence of the others: the first and the third
move and the saddle. -/
def IsFirstThirdOrSaddle {s : List Bool} {L L' : OrientedTangleDiagram s} :
    LocalStep L L' → Prop
  | .r1 .. | .r1Inv .. | .r3 .. | .r3Inv .. | .saddle .. => True
  | _ => False

/-- Every step has a reading with its points off the bigon as soon as every first and third move
and every saddle between records has a reading. -/
theorem hasReadings_of_cases
    (h : ∀ {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
      (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
      {L L' : OrientedTangleDiagram s₀} (lσ : LocalStep L L')
      (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
      (J : D.PieceRegion (withActive L T) → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
      (hJ : D.IsRegionGluing (withActive L T) J) {m' : ℕ}
      (J' : D.PieceRegion (withActive L' T) → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
      (hJ' : D.IsRegionGluing (withActive L' T) J'),
      IsFirstThirdOrSaddle lσ → (MovieStep.act D lσ T J ν hJ J' ν' hJ').HasReading) :
    HasReadings := by
  intro X Y σ hX hY so so'
  have key : σ.HasReading → Y.numCrossings ≠ X.numCrossings + 2 →
      X.numCrossings ≠ Y.numCrossings + 2 → ∃ μ : DressedStep X.linkCode Y.linkCode,
      μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧ μ.Compat X.leftColour Y.leftColour ∧
        μ.IsKobMap hX hY ((toKobUpToSign ℤ).map
          (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so'))) := fun hσ h1 h2 => by
    obtain ⟨μ, hu, hc, hg⟩ := hσ hX hY so so'
    exact ⟨μ, hu, μ.hasOuterPoints_of_numCrossings h1 h2, hc, hg⟩
  cases σ with
  | relabel e r π he =>
    have hn := Fintype.card_congr e
    simp only [Fintype.card_fin] at hn
    exact key (MovieStep.hasReading_relabel e r π he) (by omega) (by omega)
  | act D lσ T J ν hJ J' ν' hJ' =>
    have hn := D.numCrossings_composite_withActive _ T J ν hJ
    have hn' := D.numCrossings_composite_withActive _ T J' ν' hJ'
    cases lσ with
    | r1 b a =>
      exact key (h D _ T J ν hJ J' ν' hJ' trivial)
        (by rw [hn, hn', show (OrientedTangleDiagram.kink b a).numCrossings = 1 from rfl,
          show (OrientedTangleDiagram.strand a).numCrossings = 0 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.kink b a).numCrossings = 1 from rfl,
          show (OrientedTangleDiagram.strand a).numCrossings = 0 from rfl]; omega)
    | r1Inv b a =>
      exact key (h D _ T J ν hJ J' ν' hJ' trivial)
        (by rw [hn, hn', show (OrientedTangleDiagram.kink b a).numCrossings = 1 from rfl,
          show (OrientedTangleDiagram.strand a).numCrossings = 0 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.kink b a).numCrossings = 1 from rfl,
          show (OrientedTangleDiagram.strand a).numCrossings = 0 from rfl]; omega)
    | r2 a c => exact MovieStep.exists_reading_r2 D T J' ν' hJ' J ν hJ hX hY so so'
    | r2Inv a c => exact MovieStep.exists_reading_r2Inv D T J ν hJ J' ν' hJ' hX hY so so'
    | r3 p a b c =>
      exact key (h D _ T J ν hJ J' ν' hJ' trivial)
        (by rw [hn, hn', show (OrientedTangleDiagram.triangle p a b c).numCrossings = 3 from rfl,
          show (OrientedTangleDiagram.triangle' p a b c).numCrossings = 3 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.triangle p a b c).numCrossings = 3 from rfl,
          show (OrientedTangleDiagram.triangle' p a b c).numCrossings = 3 from rfl]; omega)
    | r3Inv p a b c =>
      exact key (h D _ T J ν hJ J' ν' hJ' trivial)
        (by rw [hn, hn', show (OrientedTangleDiagram.triangle p a b c).numCrossings = 3 from rfl,
          show (OrientedTangleDiagram.triangle' p a b c).numCrossings = 3 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.triangle p a b c).numCrossings = 3 from rfl,
          show (OrientedTangleDiagram.triangle' p a b c).numCrossings = 3 from rfl]; omega)
    | birth b =>
      exact key (MovieStep.hasReading_birth D T b J ν hJ J' ν' hJ')
        (by rw [hn, hn', show (OrientedTangleDiagram.circles 0 Fin.elim0).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.circles 1 fun _ => b).numCrossings = 0 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.circles 0 Fin.elim0).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.circles 1 fun _ => b).numCrossings = 0 from rfl]; omega)
    | death b =>
      exact key (MovieStep.hasReading_death D T b J' ν' hJ' J ν hJ)
        (by rw [hn, hn', show (OrientedTangleDiagram.circles 0 Fin.elim0).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.circles 1 fun _ => b).numCrossings = 0 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.circles 0 Fin.elim0).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.circles 1 fun _ => b).numCrossings = 0 from rfl]; omega)
    | saddle a =>
      exact key (h D _ T J ν hJ J' ν' hJ' trivial)
        (by rw [hn, hn', show (OrientedTangleDiagram.flat a).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.turnback a).numCrossings = 0 from rfl]; omega)
        (by rw [hn, hn', show (OrientedTangleDiagram.flat a).numCrossings = 0 from rfl,
          show (OrientedTangleDiagram.turnback a).numCrossings = 0 from rfl]; omega)

end BarNatan

end
