/-
Families of arrows between constant families over the circle.
-/
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyLift

/-!
# Families of arrows between constant families

The arrows between two constant families over the circle are the families of arrows, so they are
read at the base point and as paths of arrows with equal ends.

## Main definitions

* `FusionFieldTheory.constArrows`: the arrows between two constant families.
* `FusionFieldTheory.restrictArrows`: an arrow between constant families as a path of arrows.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (pt arr zeroArrow)
open FusionFieldTheory.Boundary
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)} (x y : Y.Obj)

/-- The arrows between two constant families over the circle. -/
abbrev constArrows : NUpleSimplicialSpace.{0} (n + 2) :=
  (powerSpace circle Y).homSpace (constObj circle x) (constObj circle y)

/-- Arrows between constant families read at the base point. -/
abbrev arrowValue : constArrows x y ⟶ Y.homSpace x y :=
  homSpaceMapOfEq (evalPower Y circleBase) (objMap_evalPower_constObj circleBase x)
    (objMap_evalPower_constObj circleBase y)

/-- Arrows as constant arrows between constant families. -/
abbrev constArrow : Y.homSpace x y ⟶ constArrows x y :=
  homSpaceMap (constPower Y circle) x y

/-- Arrows between constant families as paths of arrows with equal ends. -/
abbrev restrictArrows : constArrows x y ⟶ pathUple (Y.homSpace x y) :=
  inv (powerHomSpace circle Y x y) ≫ circleRestrict (Y.homSpace x y)

/-- Constant arrows have their values. -/
theorem constArrow_arrowValue : constArrow x y ≫ arrowValue x y = 𝟙 _ :=
  (congrArg (· ≫ arrowValue x y) (constPower_powerHomSpace circle Y x y).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (constPower (Y.homSpace x y) circle ≫ ·)
      (powerHomSpace_evalPower circle Y circleBase x y _ _)).trans constPower_evalPower))

end FusionFieldTheory
