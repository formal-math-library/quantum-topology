import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp

/-!
# Identity and composite module transformations

The identity of a module 2-functor is a module transformation with the unitors as comparison, and
module transformations compose by pasting their comparisons.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.Transformation.id`, `HigherFusion.ModuleTwoFunctor.Transformation.comp`:
  identity and composite module transformations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

namespace Transformation

/-- The identity transformation of a module 2-functor: the identity transformation with the
unitors as comparison.

See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
def id (F : ModuleTwoFunctor A B) : Transformation F F where
  trans := 𝟙 F.toPseudofunctor
  comparison := idComparison F
  comparison_naturality := idComparison_naturality F
  assoc_axiom := idComparison_assoc_axiom F
  unit_axiom := idComparison_unit_axiom F

/-- The composite of two module transformations: the composite of the transformations with the
pasting of their comparisons.

See more: Décoppet, Finite semisimple module 2-categories, §2.1 -/
def comp {F G H : ModuleTwoFunctor A B} (θ : Transformation F G) (φ : Transformation G H) :
    Transformation F H where
  trans := θ.trans ≫ φ.trans
  comparison := θ.compComparison φ
  comparison_naturality := compComparison_naturality θ φ
  assoc_axiom := compComparison_assoc_axiom θ φ
  unit_axiom := compComparison_unit_axiom θ φ

end Transformation

end HigherFusion.ModuleTwoFunctor
