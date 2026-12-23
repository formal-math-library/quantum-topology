import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer
import Canon.CategoryTheory.Monoidal.Center.Modularization

noncomputable section

universe w w' v u

namespace CategoryTheory

open MonoidalCategory Limits

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- The quotient functor `F : C ⥤ C̄` to the modularization (modular closure) `C̄ = C ⋊ Z₂(C)`.
It is the identity on objects, and it sends `f : X ⟶ Y` to `f ⊗ η : X ≅ X ⊗ 𝟙 ⟶ Y ⊗ A` (Kleisli),
then into the subobject closure. `A` is the algebra of the Müger centre. This is the underlying
functor only: the braided monoidal structure of `C̄` and of `F` is not yet defined.
See more: muger-structure-modular-categories, Remark 2.17, item 2 (fourth part), used without
re-definition.
Catalogue: qt-def-modularization-modular-closure-of-a-braided-tensor-category. -/
def modularClosureFunctor (A : C) [MonObj A] (hA : IsModularizationAlgebra A) :
    C ⥤ ModularClosure A hA :=
  Kleisli.Adjunction.toKleisli (MonObj.tensorRightMonad A) ⋙ Idempotents.toKaroubi _

end RibbonCategory

end CategoryTheory
