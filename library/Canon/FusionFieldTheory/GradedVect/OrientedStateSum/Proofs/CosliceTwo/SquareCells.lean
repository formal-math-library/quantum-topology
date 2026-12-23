import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Forget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictLift

/-!
# The levels over the strict base

The projection of the levels to the base family factors through the levels of the strict base.

## Main results

* `FusionFieldTheory.CosliceTwo.levelsBase_eq`: the factorisation.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The projection of the levels to the base family goes through the strict base. -/
theorem levelsBase_eq (Z : Canon.GammaSpace.{0} 3) :
    levelsBase Z =
      toBase Z ≫ (flipFunctor _ _ _).map (byLength.map (baseEval Z)) ≫
        baseRelabel (firstTwo.obj Z) := by
  have h : basePinnedBase Z =
      Functor.curry.map (Functor.curry.map (hoPullbackFunctor.snd _ _)) ≫
        Functor.curry.map (Functor.currying.unitIso.inv.app
          (Functor.uncurry.obj (byLength.obj (Codiagonal.colLevels.op ⋙ gridBase Z)))) ≫
          Functor.currying.unitIso.inv.app (byLength.obj (Codiagonal.colLevels.op ⋙ gridBase Z)) :=
    (congrArg (· ≫ _) (Functor.curry.map_comp _ _)).trans (Category.assoc _ _ _)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ baseRelabel (firstTwo.obj Z))
    (Eq.trans ?_ ((flipFunctor _ _ _).map_comp _ _))
  exact congrArg (flipFunctor _ _ _).map (((congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) h)))).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)))

end FusionFieldTheory.CosliceTwo
