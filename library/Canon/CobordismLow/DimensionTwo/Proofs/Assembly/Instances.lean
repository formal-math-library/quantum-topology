import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Composition
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MaximumClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MiddleScalars
import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.MinimumAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.RightInverse
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.BirthsAttached
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Comparison
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Deformed
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCell
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairCellMaximum
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension

/-!
# The composition at the standard cap and pairs

The composition of the proof in dimension two at its data: the cap is the corner of the births of
indices zero and one over one direction, its classes are the universal caps, the two families are
the standard pairs of births and the chosen old data are the unit configurations.  The one
hypothesis is the comparison at the cap, the base of the induction.

## Main results

* `CobordismLow.DimensionTwo.cobordism_hypothesis_framed_dimension_two_of_values`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord
  HomotopicalAlgebra
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace CobordismLow.DimensionTwo

open Framed Local Generation
open Slices (directionSimplices)
open Sites (birthZeroOneOld birthOneTwoOld signSimplices cornerCapBoundary)

/-- Classes given for a proof of a proposition are those for any proof of it. -/
theorem setOf_exists_eq {α : Type*} {p : Prop} (hp : p) (T : p → Set α) :
    {c | ∃ h, c ∈ T h} = T hp :=
  Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hp, h⟩⟩

/-- **The hypothesis from the values at the generators.** -/
theorem cobordism_hypothesis_framed_dimension_two_of_values (s : directionSimplices _⦋0⦌)
    (hA0 : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C),
      HasDuals C → Canon.IsWeakEquivalence
        ((componentsSubcomplex (pullback (mapSpace.precomp (cornerCapBoundary s) (model C))
          (mapSpace.precomp (Sub.homOfLE (part_mono cornerBoundary_le)) (model C)))
            (SSet.mapπ₀ (pullback.snd _ _) ⁻¹' capClasses hC)).ι ≫ pullback.fst _ _ ≫
              mapSpace.precomp (Slices.elementMap (labelledPoint fun _ ↦ False)) (model C)))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 2 C ∧
          HigherCat.IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint 2 C)) := by
  refine cobordism_hypothesis_framed_dimension_two_of isLocal_framedSub_forgetLabels
    (Sites.exists_attached_cornerCap s)
    (Sites.isPairAttached_birthZeroOneOld Sites.exists_attached_rotatedFrames fun d ↦
      Sites.isWeakEquivalence_attachComparison_rotatedFrames
        (Sites.isWeakEquivalence_homOfLE_starPart_minimum (d := d))
        Sites.isWeakEquivalence_pairReading_valueDirection)
    (Sites.isPairAttached_birthOneTwoOld Sites.exists_attached_signFrames fun d ↦
      Sites.isWeakEquivalence_attachComparison_signFrames
        (Sites.isWeakEquivalence_homOfLE_starPart_birth (d := d))
        Sites.isWeakEquivalence_pairReading_valueSigns)
    (fun C ↦ {c | ∃ h : IsSymmetricMonoidalComplete C, c ∈ capClasses h})
    (fun C ↦ {c | ∃ h : IsSymmetricMonoidalComplete C, c ∈ adjunctionClasses h})
    (fun C hC hd ↦ ?_) (fun C hC hd ↦ ?_) (fun C hC hd y ↦ ?_) (fun C hC hd y ↦ ?_)
    (fun C hC hd ↦ ?_) C hC
  all_goals rw [setOf_exists_eq hC]
  · exact hA0 C hC hd
  · exact extendsOver_pairLong hC
  · exact mk_mem_classesOver_birthOneTwo hC hd y
  · exact mk_mem_classesOver_birthZeroOne hC hd y
  · rw [setOf_exists_eq hC]
    exact classesOver_birthZeroOneOld hC s

end CobordismLow.DimensionTwo
