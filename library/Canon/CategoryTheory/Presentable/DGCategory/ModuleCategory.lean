import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Products.Associator

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.MonoidalCategory

structure CategoricalAction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] where
  act : C × D ⥤ D
  assoc : (tensor C).prod (𝟭 D) ⋙ act ≅ prod.associator C C D ⋙ (𝟭 C).prod act ⋙ act
  pentagon (a₁ a₂ a₃ : C) (d : D) :
    act.map ((α_ a₁ a₂ a₃).hom ×ₘ 𝟙 d) ≫ assoc.hom.app ((a₁, a₂ ⊗ a₃), d) ≫
        act.map (𝟙 a₁ ×ₘ assoc.hom.app ((a₂, a₃), d)) =
      assoc.hom.app ((a₁ ⊗ a₂, a₃), d) ≫ assoc.hom.app ((a₁, a₂), act.obj (a₃, d))
  full : (Prod.sectR (𝟙_ C) D ⋙ act).Full
  faithful : (Prod.sectR (𝟙_ C) D ⋙ act).Faithful

end CategoryTheory.MonoidalCategory
