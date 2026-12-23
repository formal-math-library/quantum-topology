/-
The values of lifted theories at downward points.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairClasses

/-!
# The value at the second point

When the strict values of a lifted theory take the point to the class realised from the first
object of an exact pairing under the unit, they take every curve whose list is a single downward
point, such as the second point of the middle of a cut circle, to the class realised from the
second object of the pairing.

## Main results

* `FusionFieldTheory.CircleValue.nonempty_valueClass_downward`: **the value at the second
  point.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding decalage
open CobordismLow
open CobordismLow.Local (model)
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (familyVertex singlePoint Name)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (decalage realiseUnder unitPoint)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **The value at the second point.** -/
theorem nonempty_valueClass_downward (hC : IsSymmetricMonoidalComplete C)
    (pp : (((modelCells C).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (f : curves ⟶ modelUnder C) {n : Name}
    {d : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hd : (toListBord.app _).app (op ⦋0⦌) d = familyVertex (singlePoint false n)) :
    letI hM : IsSymmetricMonoidalComplete (modelCells C) :=
      Local.isSymmetricMonoidalComplete_curry_model hC
    ∀ {X Y : gammaLevel (UnderUnits.diagram
        (U := fun r ↦ (⟨unitPoint (modelCells C) pp r⟩ : LabelBicat hM r))
        (Codiagonal.labelMap_unitPoint pp hM)) 1}
      (_ : ExactPairing X Y)
      (_ : valueClass f (framesPoint 1) ≅
        (hoCat.map ((DimensionOne.modelUnit
          (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))).obj
          ((realiseUnder pp hM (1 : ℕ)).obj X)),
      Nonempty (valueClass f ((openCurves.app _).app (op ⦋0⦌) d) ≅
        (hoCat.map ((DimensionOne.modelUnit
          (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))).obj
          ((realiseUnder pp hM (1 : ℕ)).obj Y)) := by
  intro X Y P e
  have hM : IsSymmetricMonoidalComplete (modelCells C) :=
    Local.isSymmetricMonoidalComplete_curry_model hC
  have hU := Codiagonal.isSymmetricMonoidalComplete_under hM
  obtain ⟨P', -, -, -, -⟩ := Codiagonal.exists_realisedPairing pp hM P
  have hT := DimensionOne.isSymmetricMonoidalComplete_model hU
  let M₀ : MonoidalCategory (hoCat ((Codiagonal.obj (decalage (modelCells C))).obj (1 : ℕ))) :=
    (DualLink.segalDiagram_hoDiagram hU.1).monoidalCategory
  let : @SymmetricCategory (hoCat ((Codiagonal.obj (decalage (modelCells C))).obj (1 : ℕ))) _ M₀ :=
    (DualLink.segalDiagram_hoDiagram hU.1).symmetricCategory
  let := (hoSymmMonoidal hT.1).1
  let := (hoSymmMonoidal hT.1).2
  obtain ⟨h⟩ := hoSymmMonoidal_nonempty_comparisons hT.1
  let Φ := hoCat.map ((DimensionOne.modelUnit
    (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))
  obtain ⟨br⟩ := InducedComparisons.nonempty_braided_map
    (DualLink.nonempty_inducedComparisons_hoDiagram hU.1) hU.1 ⟨h⟩
    (DimensionOne.modelUnit (Codiagonal.obj (decalage (modelCells C))))
  let _ : Φ.Braided := br
  exact nonempty_valueClass_iso_of_downward (Local.isInjectivelyFibrant_model
    (Local.isTarget_of_isSymmetricMonoidalComplete hU)) h f hd
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ Φ _ _ _ P') e

end FusionFieldTheory.CircleValue
