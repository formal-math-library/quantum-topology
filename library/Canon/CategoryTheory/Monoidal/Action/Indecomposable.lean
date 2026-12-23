/-
Direct sums of module categories and indecomposable module categories.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Products.Basic

/-!
# Indecomposable module categories

A monoidal category acts on a product of two categories on which it acts, componentwise: this
is the direct sum of the two module categories. A module category is indecomposable when it
is not zero and is not equivalent, as a module category, to a direct sum of two nonzero ones.

* `CategoryTheory.MonoidalCategory.prodLeftAction`: the direct sum `M₁ ⊕ M₂` of two module
  categories, on the product category `M₁ × M₂`.
* `CategoryTheory.MonoidalCategory.IsIndecomposableModuleCategory C M`: the module category
  `M` over `C` is indecomposable.

A module category is here an action of `C` in the sense of Mathlib; for a semisimple module
category over a multitensor category the condition agrees with the one by subcategories
(`TensorCat.IsIndecomposableAction`).
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction Limits

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- The direct sum of two module categories over `C`: the product category, on which `C` acts
componentwise, with the componentwise associativity and unit constraints. -/
instance prodLeftAction (M₁ : Type u₂) [Category.{v₂} M₁] [MonoidalLeftAction C M₁]
    (M₂ : Type u₃) [Category.{v₃} M₂] [MonoidalLeftAction C M₂] :
    MonoidalLeftAction C (M₁ × M₂) where
  actionObj c m := (c ⊙ₗ m.1, c ⊙ₗ m.2)
  actionHomLeft f m := (f ⊵ₗ m.1, f ⊵ₗ m.2)
  actionHomRight c _ _ g := (c ⊴ₗ g.1, c ⊴ₗ g.2)
  actionHom f g := (f ⊙ₗₘ g.1, f ⊙ₗₘ g.2)
  actionAssocIso c c' m := Iso.prod (αₗ c c' m.1) (αₗ c c' m.2)
  actionUnitIso m := Iso.prod (λₗ m.1) (λₗ m.2)
  actionHom_def f g := Prod.hom_ext (actionHom_def f g.1) (actionHom_def f g.2)
  actionHomRight_id c m := Prod.hom_ext (actionHomRight_id c m.1) (actionHomRight_id c m.2)
  id_actionHomLeft c m := Prod.hom_ext (id_actionHomLeft c m.1) (id_actionHomLeft c m.2)
  actionHom_comp f₁ f₂ g₁ g₂ :=
    Prod.hom_ext (actionHom_comp f₁ f₂ g₁.1 g₂.1) (actionHom_comp f₁ f₂ g₁.2 g₂.2)
  actionAssocIso_hom_naturality f g h := Prod.hom_ext
    (actionAssocIso_hom_naturality f g h.1) (actionAssocIso_hom_naturality f g h.2)
  actionUnitIso_hom_naturality f := Prod.hom_ext
    (actionUnitIso_hom_naturality (C := C) f.1) (actionUnitIso_hom_naturality (C := C) f.2)
  whiskerLeft_actionHomLeft c _ _ f m := Prod.hom_ext
    (whiskerLeft_actionHomLeft c f m.1) (whiskerLeft_actionHomLeft c f m.2)
  whiskerRight_actionHomLeft c f m := Prod.hom_ext
    (whiskerRight_actionHomLeft c f m.1) (whiskerRight_actionHomLeft c f m.2)
  associator_actionHom c₁ c₂ c₃ m := Prod.hom_ext
    (associator_actionHom c₁ c₂ c₃ m.1) (associator_actionHom c₁ c₂ c₃ m.2)
  leftUnitor_actionHom c m := Prod.hom_ext (leftUnitor_actionHom c m.1) (leftUnitor_actionHom c m.2)
  rightUnitor_actionHom c m :=
    Prod.hom_ext (rightUnitor_actionHom c m.1) (rightUnitor_actionHom c m.2)

/-- A module category `M` over `C` is **indecomposable** when it is not zero (some object of
it is not a zero object) and it is not equivalent as a module category to the direct sum of
two nonzero module categories: whenever a `C`-module functor `M ⥤ M₁ × M₂` is an equivalence
of categories, all objects of `M₁` are zero or all objects of `M₂` are.

Convention: the multitensor category and module category are widened to any monoidal category acting on any category, products and zero objects standing for direct sums and zero; in the source's setting this is its condition. The zero category is not indecomposable; summands are in `M`'s universes.

See more: standard textbooks
See more: egno-tensor-categories p.152 -/
def IsIndecomposableModuleCategory (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] :
    Prop :=
  (¬ ∀ m : M, IsZero m) ∧
    ∀ (M₁ M₂ : Type u₂) [Category.{v₂} M₁] [Category.{v₂} M₂] [MonoidalLeftAction C M₁]
      [MonoidalLeftAction C M₂] (F : M ⥤ M₁ × M₂) [F.IsEquivalence] [F.LeftLinear C],
      (∀ m : M₁, IsZero m) ∨ (∀ m : M₂, IsZero m)

end CategoryTheory.MonoidalCategory
