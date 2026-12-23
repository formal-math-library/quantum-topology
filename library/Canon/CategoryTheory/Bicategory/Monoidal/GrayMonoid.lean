import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Nudged tensor products in a Gray monoid

The tensor product of two 1-morphisms, and of two 2-morphisms, in which the factor on the right is
applied first.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

namespace TensorAssociator

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] (S : TensorAssociator B)

/-- The *nudged* tensor `f ⊗ g := (f ⊗ D) ∘ (A ⊗ g)` of `f : A ⟶ A'`, `g : C ⟶ D`: first `A ⊗ g`,
then `f ⊗ D` (first the map on the right).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Notation 2.1.2.
Catalogue: qt-not-nudging-interchange-based-horizontal-tensor-of-morphisms. -/
def nudgeHom {A A' C D : B} (f : A ⟶ A') (g : C ⟶ D) : S.tensorObj A C ⟶ S.tensorObj A' D :=
  S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 D)

/-- The nudged tensor `α ⊗ β` of 2-morphisms `α : f ⟶ f'`, `β : g ⟶ g'`: the horizontal
composite of `A ⊗ β` and `α ⊗ D`, a 2-morphism `nudgeHom f g ⟶ nudgeHom f' g'`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Notation 2.1.2.
Catalogue: qt-not-nudging-interchange-based-horizontal-tensor-of-morphisms. -/
def nudgeMap₂ {A A' C D : B} {f f' : A ⟶ A'} {g g' : C ⟶ D} (α : f ⟶ f') (β : g ⟶ g') :
    S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 D) ⟶ S.tensorHom (𝟙 A) g' ≫ S.tensorHom f' (𝟙 D) :=
  S.tensor.map₂ (𝟙 (𝟙 A) ×ₘ β) ▷ S.tensorHom f (𝟙 D) ≫
    S.tensorHom (𝟙 A) g' ◁ S.tensor.map₂ (α ×ₘ 𝟙 (𝟙 D))

end TensorAssociator

end CategoryTheory.Bicategory
