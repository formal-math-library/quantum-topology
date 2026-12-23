/-
Arrows between objects along a map of targets.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedAdjoint
import Canon.FusionFieldTheory.Proofs.Powers.PowerTarget

/-!
# Arrows along a map of targets

A map of targets carries the arrows between two objects to those between their images, and the
cells over an edge read through it are those read directly. Maps of targets used so are the
constant families over a space of parameters and the values of families at a point.

## Main definitions and results

* `FusionFieldTheory.Extension.constantFamilies`, `pointValue`: constant families of a target and
  values of families at a point.
* `FusionFieldTheory.Extension.homSpaceMap_comp_arrowForget`,
  `FusionFieldTheory.Extension.cellsMap_comp_forgetCells`: the readings agree.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (arr pt)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Constant

variable (K : SSet.{0}) (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The constant families of a target. -/
def constantFamilies : D ⟶ (powerTarget K).obj D where
  app m := constPower (D.obj m) K
  naturality _ _ θ := NatTrans.ext (funext fun j ↦
    (constPower (D ⋙ (evaluation _ _).obj j) K).naturality θ)

variable {K}

/-- The values at a point of the families of a target. -/
def pointValue (pt : K _⦋0⦌) : (powerTarget K).obj D ⟶ D where
  app m := evalPower (D.obj m) pt
  naturality _ _ θ := NatTrans.ext (funext fun j ↦
    (evalPower (D ⋙ (evaluation _ _).obj j) pt).naturality θ)

end Constant

section Forget

variable {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {Z : Local.Diagram 3} (η : D ⟶ D')
  (σ' : D' ⟶ Functor.curry.obj Z) (x y : (D.obj (1 : ℕ)).Obj)

/-- Arrows carried along a map of targets and forgotten are read through the composite. -/
theorem homSpaceMap_comp_arrowForget :
    homSpaceMap (η.app (1 : ℕ)) x y ≫ arrowForget σ' (objMap (η.app (1 : ℕ)) x)
      (objMap (η.app (1 : ℕ)) y) = arrowForget (η ≫ σ') x y := by
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (hoPullbackFunctor.map_fst _ _ _ _ _))).trans ?_
  exact Category.assoc _ _ _

/-- The cells carried along a map of targets are read through the composite. -/
theorem cellsMap_comp_forgetCells :
    Bridge.cellsMap 1 (homSpaceMap (η.app (1 : ℕ)) x y) ≫
      forgetCells σ' (objMap (η.app (1 : ℕ)) x) (objMap (η.app (1 : ℕ)) y) =
        forgetCells (η ≫ σ') x y :=
  (Functor.map_comp _ _ _).symm.trans
    (congrArg (Bridge.cellsMap 1) (homSpaceMap_comp_arrowForget η σ' x y))

end Forget

end FusionFieldTheory.Extension
