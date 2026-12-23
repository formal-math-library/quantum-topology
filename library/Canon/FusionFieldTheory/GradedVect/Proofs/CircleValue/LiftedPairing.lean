/-
Exact pairings of the images of objects under the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.DualizableLift
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedPairing
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TargetCoslice
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ZigzagReading
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.GammaDiagramMap

/-!
# Exact pairings of images

In a target with duals an object under the unit is one of an exact pairing among the objects under
the units. A map of targets is braided monoidal on these objects, so it carries the pairing to one
of the image of the object under the images of the units.

## Main results

* `FusionFieldTheory.CircleValue.exists_liftedPairing`: **the pairing of the image.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pointIndex unitLabel labelMap_unitPoint)
open FusionFieldTheory.Extension (targetMap)
open scoped FusionFieldTheory.UnderUnits

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- A map of targets carries the first component of a pairing with folded snakes to one of an
exact pairing. -/
private theorem exists_exactPairing_map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')
    {U : ∀ m : SegalGamma, LabelBicat hC m} {U' : ∀ m : SegalGamma, LabelBicat hC' m}
    (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
    (hU' : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC' g).obj (U' m) = U' m')
    (hF : ∀ m, (targetMap hC hC' F m).obj (U m) = U' m)
    {W : gammaLevel (UnderUnits.diagram hU) 2}
    {ε : (UnderUnits.push hU gammaFold).obj W ⟶ UnderUnits.base oneLabel}
    (h : UnderUnits.HasFoldedSnake hU W ε)
    (h' : UnderUnits.HasFoldedSnake hU ((UnderUnits.push hU TensorObj.swapLabel).obj W)
      (eqToHom (UnderUnits.push_swap_gammaFold hU W) ≫ ε))
    {X : gammaLevel (UnderUnits.diagram hU) 1}
    (k : X ≅ (gammaPr (UnderUnits.diagram hU) (SegalGamma.segalMorphism 2 0)).obj W) :
    ∃ Y, Nonempty (ExactPairing
      ((SegalDiagram.levelFunctor (UnderUnits.targetDiagram F hU hU' hF) 1).obj X) Y) := by
  let := (UnderUnits.segalDiagram hU).symmetricCategory
  let := (UnderUnits.segalDiagram hU').symmetricCategory
  let Y := (gammaPr (UnderUnits.diagram hU) (SegalGamma.segalMorphism 2 1)).obj W
  obtain ⟨p, -⟩ := UnderUnits.exists_exactPairing_of_hasFoldedSnake hU h h' k (Iso.refl Y)
    (UnderUnits.unitBaseIso hU)
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (UnderUnits.targetDiagram F hU hU' hF)
    (UnderUnits.segalDiagram hU) (UnderUnits.segalDiagram hU')
  let _ := b
  let _ := p
  let _ : ExactPairing X Y := BraidedCategory.exactPairing_swap Y X
  exact ⟨_, ⟨Functor.Monoidal.mapExactPairing
    (SegalDiagram.levelFunctor (UnderUnits.targetDiagram F hU hU' hF) 1) X Y⟩⟩

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} (hC : IsSymmetricMonoidalComplete C)
  {hC' : IsSymmetricMonoidalComplete C'}

/-- **The pairing of the image.** A map out of a target with duals carries an object under the
unit to one of an exact pairing under the images of the units. -/
theorem exists_liftedPairing (hd : HasDuals C) {a : LabelBicat hC oneLabel}
    (f : unitLabel e hC oneLabel ⟶ a) (F : C ⟶ C')
    (hU' : ∀ {r r' : SegalGamma} (g : r ⟶ r'),
      (labelMap hC' g).obj ((targetMap hC hC' F r).obj (unitLabel e hC r)) =
        (targetMap hC hC' F r').obj (unitLabel e hC r')) :
    ∃ Y : gammaLevel
        (UnderUnits.diagram (U := fun r ↦ (targetMap hC hC' F r).obj (unitLabel e hC r)) hU') 1,
      Nonempty (ExactPairing
        ((SegalDiagram.levelFunctor
          (UnderUnits.targetDiagram F (U := unitLabel e hC)
            (U' := fun r ↦ (targetMap hC hC' F r).obj (unitLabel e hC r))
            (labelMap_unitPoint e hC) hU' fun _ ↦ rfl) 1).obj
          (⟨a, f⟩ : BicatCoslice (unitLabel e hC oneLabel))) Y) := by
  obtain ⟨P, ε, ⟨k⟩, hP, hP'⟩ := exists_foldedSnake_under hC hd f
  exact exists_exactPairing_map F (U := unitLabel e hC)
    (U' := fun r ↦ (targetMap hC hC' F r).obj (unitLabel e hC r)) (labelMap_unitPoint e hC) hU'
    (fun _ ↦ rfl) hP hP' k

end FusionFieldTheory.CircleValue
