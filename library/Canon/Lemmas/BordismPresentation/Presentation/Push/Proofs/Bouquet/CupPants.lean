/-
A cup followed by pants at the head of a nested product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# A cup followed by pants

A cup at the head followed by pants is a 1-cell on the first factor.

## Main definitions

* `Push.Forest.cupPants`: a cup followed by pants.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- A cup followed by pants at the head is a 1-cell on the first factor. -/
def cupPants (x : unit ⟶ a) (c : M) :
    cupHead x (tensorObj a c) ≫ pantsHead m c ≅
      tensorHom (((leftUnitor a).inv ≫ tensorHom x (𝟙 a)) ≫ m) (𝟙 c) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (leftUnitor (tensorObj a c)).inv
      (whiskerRightIso (associatorInvNatFirst x a c) (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj a c)).inv ≫ (associator unit a c).inv)
      (compTensorRight (tensorHom x (𝟙 a)) m c) ≪⊗≫
    whiskerRightIso (leftUnitorInvTensor a c).symm (tensorHom (tensorHom x (𝟙 a) ≫ m) (𝟙 c)) ≪⊗≫
    (compTensorRight _ _ _ ≪≫ tensorIso (α_ _ _ _).symm (Iso.refl _))

end BordismPresentation.Push.Forest
