/-
The twist II is linear for a multiplication on the left.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TwistNatural
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# II is linear on the left

The segment twists of `m ≫ Δ` commute with a multiplication on the left in the form which the
loops of a torus consume.

## Main results

* `BordismPresentation.Planar.isLinearLeft_dehnTwistIIInv`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- A twist of the middle circle, read on `m ≫ Δ`, is linear on the left. -/
theorem isLinearLeft_middleCircle (h : D.IsRibbon) (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    IsLinearLeft D (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) := by
  have e := segment_left_natural D (rigidityLaw_of_isRibbon h) (biadjointLaw_of_isRibbon h)
      (pentagonLaw_of_isRibbon h) x
  have ha : (leftAssoc D).hom =
      (α_ _ _ _).hom ≫ (Pseudomonoid.assocInv D.mul D.assoc).inv := by
    simp only [leftAssoc, invAssoc, Pseudomonoid.assocInv, Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  rw [ha] at e
  unfold IsLinearLeft
  calc _ = 𝟙 _ ⊗≫ _ ◁ (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ⊗≫
        ((α_ _ _ _).hom ≫ (Pseudomonoid.assocInv D.mul D.assoc).inv) ▷ D.comul ⊗≫
          𝟙 (N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ D.mul ≫ D.comul) := by bicategory
    _ = _ := e
    _ = _ := by bicategory

/-- The inverse of II is linear on the left. -/
theorem isLinearLeft_dehnTwistIIInv (h : D.IsRibbon) : IsLinearLeft D D.dehnTwistIIInv :=
  isLinearLeft_middleCircle h _

end BordismPresentation.Planar
