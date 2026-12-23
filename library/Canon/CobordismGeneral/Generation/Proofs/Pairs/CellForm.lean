import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMorse
import Canon.CobordismGeneral.Generation.Proofs.Pairs.CellRead
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseSlot
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCell

/-!
# The upper left boxes attach the middle of a step

Over the upper left box of a configuration of pairs the standard cubic is a profile concave
everywhere, so the members there have the Morse form of the upper index, and their Morse points
have the framings of the models as rows.  So these boxes attach the middle of the step as soon as
the new families of each slot of the step are read by weak equivalences.

## Main results

* `CobordismGeneral.Generation.morseFormPart_upperLeft`: the form.
* `CobordismGeneral.Generation.exists_attached_upperLeft`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub IsLocal boundary part corep)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile cellProfile singReading)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j k : ℕ} (hk : k + 1 ≤ j + 2)

/-- **The members over the upper left box have the Morse form** of the upper index. -/
theorem morseFormPart_upperLeft {l : SimplexCategoryᵒᵖ}
    (u : (framingSimplices (k + 1) (j + 2)).obj l) :
    morseFormPart (j + 1) (k + 1) (upperLeftFamily j k hk u) univ := by
  refine ((isBirthModel_pairFamilies j k (((upperLeftRegion j).app _).app l (𝟙 _))
    ).isProfileModel_standardFrame (pairFraming j k) k.succ_pos hk).morseFormPart_birth
      ((singReading _).read u) ?_ k.succ_pos
      (G := fun q ↦ cellProfile q.1)
      (IsSmoothAlongFibres.of_contDiff Sites.contDiff_cellProfile) (fun _ X ↦ ?_) fun p X hX ↦ ?_
  · rw [show colour (k := cubePairIndex j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1 =
      some (0 : Fin 1) from (colour_faceHom_comp (cubeBox j Local.upperLeftVertices)
        (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).trans (finSuccEquiv_succ (n := 1) (0 : Fin 1))]
    rfl
  · have h := Sites.isConcave_cellProfile X
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  · rw [(upperLeft_intervals (l := l) p).1.2] at hX
    exact (Sites.eqOn_cellProfile (show X ≤ -1 / 64 from hX.2.le)).symm

/-- **The upper left boxes attach the middle of the step.** -/
theorem exists_attached_upperLeft
    (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (framingSimplices (k + 1) (j + 2)) ⟶
      (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).toDiagram)
    (hΦ : Φ ≫ (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).ι =
      Functor.whiskerRight (upperLeftRegion j) (tensorRight _) ≫ pairFamilies j k hk)
    (hslot : ∀ (d : Index (j + 2))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).ι ≫
            morseReading (morseStepSub_le_beforeBirths _) (isCentredStep_morseStep hk) d)) :
    ∃ (P : Local.Diagram (j + 2))
      (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙
        tensorRight (framingSimplices (k + 1) (j + 2)) ⟶ (filtration (j + 1) (k + 1)).toDiagram)
      (a : (filtration (j + 1) (k + 1)).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
        tensorRight (framingSimplices (k + 1) (j + 2)) ⟶ P)
      (e : P ⟶ (criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
          (tensorRight (framingSimplices (k + 1) (j + 2)))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (filtration_le_beforeBirths (j + 1) (k + 1)) ∧
          c ≫ e = Φ := by
  refine exists_attached_morse hk (pairReading j k) Φ (fun l u ↦ ?_) (fun l u ↦ ?_)
    (fun l u ↦ ?_) (isWeakEquivalence_readingMap_pairReading j k) hslot
  all_goals rw [hΦ]
  · exact morseFormPart_upperLeft hk u
  · exact hasCriticalPointsIn_isMorseStepData_upperLeft hk u
  · exact exists_morseChart_upperLeft hk u

end CobordismGeneral.Generation
