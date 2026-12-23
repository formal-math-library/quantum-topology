/-
Dualizable objects of the undercategory from folded snakes under the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Realisation
import Canon.FusionFieldTheory.Proofs.LaxCoslice.SnakeDualizable

/-!
# Dualizable realised objects

The categories under the unit map to the homotopy categories of the undercategory naturally in
the label, so pairings with folded snakes give dualizable objects there.

## Main results

* `FusionFieldTheory.Codiagonal.isDualizable_realiseUnder`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (hC : IsSymmetricMonoidalComplete C)

/-- The unit points as units of the labels. -/
abbrev unitLabel (r : SegalGamma) : LabelBicat hC r :=
  ⟨unitPoint C e r⟩

/-- **A realised object with folded snakes on both sides is dualizable.** -/
theorem isDualizable_realiseUnder
    {P : BicatCoslice (unitLabel e hC twoLabel)}
    {ε : (UnderUnits.push (labelMap_unitPoint e hC) gammaFold).obj P ⟶
      UnderUnits.base (U := unitLabel e hC) oneLabel}
    (hP : UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC) P ε)
    (hP' : UnderUnits.HasFoldedSnake (labelMap_unitPoint e hC)
      ((UnderUnits.push (labelMap_unitPoint e hC) TensorObj.swapLabel).obj P)
      (eqToHom (UnderUnits.push_swap_gammaFold (labelMap_unitPoint e hC) P) ≫ ε))
    {x : ((obj (decalage C)).obj (1 : ℕ)).Obj}
    (i : hoCat.mk x ≅ (realiseUnder e hC oneLabel).obj
      ((UnderUnits.push (labelMap_unitPoint e hC) fstLabel).obj P)) :
    CobordismLow.IsDualizable (isSymmetricMonoidalComplete_under hC).1 x :=
  UnderUnits.isDualizable_of_hasFoldedSnake (labelMap_unitPoint e hC)
    (R := fun m ↦ realiseUnder e hC m) (fun g ↦ realiseUnder_natural e hC g _) _ hP hP' i

end FusionFieldTheory.Codiagonal
