/-
The sides of a composition witness as arrows.
-/
import Canon.TensorCat.TC.Presentation

/-!
# The sides of a composition witness

A witness of a composition has a triangle in the first direction; the arrows of its first side and
of its composite are two sides of that triangle.

* `HigherFusion.compFirst_app_comp_fst`: the first side.
* `HigherFusion.compComposite_app_comp_fst`: the composite.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

universe u

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y z : X.Obj)
  (K : (Fin n → SimplexCategory)ᵒᵖ)

/-- The arrow of the first side of a witness is the first side of its triangle. -/
theorem compFirst_app_comp_fst :
    (X.compFirst x y z).app K ≫ (TCPresentation.homSpaceArrow X x y).app K =
      hoPullback.fst _ _ ≫ (X.curry.δ 2).app K := by
  dsimp only [compFirst, TCPresentation.homSpaceArrow, hoPullbackFunctor.map]
  exact hoPullback.map_fst _ _ _ _ _

/-- The arrow of the composite of a witness is the long side of its triangle. -/
theorem compComposite_app_comp_fst :
    (X.compComposite x y z).app K ≫ (TCPresentation.homSpaceArrow X x z).app K =
      hoPullback.fst _ _ ≫ (X.curry.δ 1).app K := by
  dsimp only [compComposite, TCPresentation.homSpaceArrow, hoPullbackFunctor.map]
  exact hoPullback.map_fst _ _ _ _ _

end HigherFusion
