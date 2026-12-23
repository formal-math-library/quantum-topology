import Canon.Lemmas.Bordism.Higher.LinearAction
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Lemmas.CobordismGeneral.TheoriesKan

/-!
# The space of framed field theories with the two actions

The orthogonal group acts on framed field theories through the general linear group.

## Main results

* `CobordismGeneral.isSemilinear_symmMonoidalFun_core`: the two actions on framed theories.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral

variable {n : ℕ}

/-- The action of the orthogonal group on framed field theories is the action of the general
linear group along the inclusion. -/
theorem isSemilinear_symmMonoidalFun_core (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    IsSemilinear (orthogonalToGL n) (𝟙 (symmMonoidalFun (PBordFrGamma n n) C).core) := by
  intro c h y
  exact (congrArg (fun m : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin n) ℝ)) (symmMonoidalFun (PBordFrGamma n n) C).core =>
        m.smul.app c (h, y))
    (PBordFrGamma.scalarRestriction_orthogonalToGL n C)).symm

end CobordismGeneral
