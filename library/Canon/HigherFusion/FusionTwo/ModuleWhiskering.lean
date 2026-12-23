import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerNaturality

/-!
# Whiskered module transformations

A module transformation composes with a module 2-functor on either side.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.Transformation.postWhisker`,
  `HigherFusion.ModuleTwoFunctor.Transformation.preWhisker`: whiskered module transformations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The image `Gθ` of a module transformation under a module 2-functor.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: composites are in diagrammatic order. -/
def Transformation.postWhisker {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) : Transformation (F.comp G) (F'.comp G) where
  trans := Pseudofunctor.StrongTrans.postWhisker θ.trans G.toPseudofunctor
  comparison := postComparison θ G
  comparison_naturality := postComparison_naturality θ G
  assoc_axiom := postComparison_assoc_axiom θ G
  unit_axiom := postComparison_unit_axiom θ G

/-- The restriction `θF` of a module transformation along a module 2-functor.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: composites are in diagrammatic order. -/
def Transformation.preWhisker (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') : Transformation (F.comp G) (F.comp G') where
  trans := Pseudofunctor.StrongTrans.preWhisker F.toPseudofunctor θ.trans
  comparison := preComparison F θ
  comparison_naturality := preComparison_naturality F θ
  assoc_axiom := preComparison_assoc_axiom F θ
  unit_axiom := preComparison_unit_axiom F θ

end HigherFusion.ModuleTwoFunctor
