import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthExistence
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthWindow
import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Generation.Proofs.Pairs.CellForm
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairStar
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairStep
import Canon.CobordismGeneral.Generation.Proofs.Slopes.AxisOpen

/-!
# The step by pairs of standard cubics

The standard cubics over the configuration of a pair and the moving long boxes are the data of a
step by pairs: their upper left boxes attach the middle of the step when the new families of each
slot are read by weak equivalences, and the moving boxes are stars off the boundary.  So the old
data of the cubics make the step, given the two legs of the star families.

## Main results

* `CobordismGeneral.Generation.isPairAttached_filtration_pairOldMap`: the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Canon.Bordism HigherCat
  CobordismLow
open CobordismLow.Local (Index Sub part boundary corep IsPairAttached)
open CobordismLow.Local.DiagonalCylinder (start finish)

noncomputable section

namespace CobordismGeneral.Generation

variable {j k : ℕ} (hk : k + 1 ≤ j + 2)

/-- **The step by pairs of standard cubics.** -/
theorem isPairAttached_filtration_pairOldMap
    (hslot : ∀ (d : Index (j + 2))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (j + 2)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).ι ≫
            morseReading (morseStepSub_le_beforeBirths _) (isCentredStep_morseStep hk) d))
    (hold : ∀ d : Index (j + 2),
      Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_left (a := starPart
          (⟨k, hk⟩ : Fin (j + 2)) (fun J ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d)
        (b := (filtration (j + 1) 0).set d))))
    (hpair : ∀ d, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (pairPart (⟨k, hk⟩ : Fin (j + 2))
          (fun J ↦ J.IsAllowed (k + 1) ∧ J.IsAxisSlope k) d)
        ((start _ ≫ bendFamilies j k hk).app d))) :
    IsPairAttached (pairOldMap j k)
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeOld_le_long j))) (tensorRight _))
      (Functor.whiskerRight (Sub.homOfLE (Local.part_mono (cubeLong_le j))) (tensorRight _))
      (Sub.homOfLE (monotone_filtration (n := j + 1) (Nat.le_succ (k + 1)))) := by
  refine isPairAttached_filtration_birthForm (p := ⟨k, hk⟩) (fun J h ↦ h.1)
    (isPartProperty_birthFormPart (isOpenCondition_axisStep k)) exists_birthFormPart_nhds
    (pairMap j k) (whiskerRight_pairMap j k) ?_ (bendFamilies j k hk) ?_
    (bendFamilies_mem_birthStepSub hk _)
    (fun z hz ↦ bendFamilies_boundary hk z hz _) (fun u ↦ finish_bendFamilies_mem hk _ _)
    (bendFamilies_middle hk)
    (fun z ↦ mem_boundary_of_start_bendFamilies hk z) (bendFamilies_mem_starPart hk) hold hpair
  · exact exists_attached_upperLeft hk _ (by rw [Category.assoc, pairMap_ι j k hk]) hslot
  · rw [start_bendFamilies, pairMap_ι j k hk]

end CobordismGeneral.Generation
