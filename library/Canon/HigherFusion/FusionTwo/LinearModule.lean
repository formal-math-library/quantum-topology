import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Linear and indecomposable module 2-categories

A module 2-category on a linear 2-category is linear when its action is linear in each variable
on 2-morphisms. It is indecomposable when the underlying 2-category is not zero and is not the
direct sum of two nonzero parts that the action preserves.

## Main definitions

* `HigherFusion.ModuleTwoCategory.IsLinear k A`: linear module 2-categories.
* `HigherFusion.ModuleTwoCategory.IsSplitting A P Q`: a decomposition into two invariant parts.
* `HigherFusion.ModuleTwoCategory.IsIndecomposable A`: indecomposable module 2-categories.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The value `η ▷ θ` of the action at two 2-morphisms. -/
abbrev actHom₂ (A : ModuleTwoCategory MC M) {c c' : C} {m m' : M} {f f' : c ⟶ c'}
    {g g' : m ⟶ m'} (η : f ⟶ f') (θ : g ⟶ g') : A.actHom f g ⟶ A.actHom f' g' :=
  A.act.map₂ (f := f ×ₘ g) (g := f' ×ₘ g') (η ×ₘ θ)

variable [∀ a b : M, Preadditive (a ⟶ b)]

section Linear

variable (k : Type w) [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- A module 2-category over a `k`-linear monoidal 2-category on a `k`-linear 2-category is
*linear* when its action is `k`-linear in each of the two variables on 2-morphisms.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: linearity of the two 2-categories themselves is a condition on them, not on the action. -/
class IsLinear (A : ModuleTwoCategory MC M) : Prop where
  /-- The action of a fixed 2-morphism of `C` is linear. -/
  map₂_add_smul_right {c c' : C} {m m' : M} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (η : f ⟶ f')
    (θ θ' : g ⟶ g') (r : k) :
    A.actHom₂ η (θ + r • θ') = A.actHom₂ η θ + r • A.actHom₂ η θ'
  /-- The action on a fixed 2-morphism of `M` is linear. -/
  map₂_add_smul_left {c c' : C} {m m' : M} {f f' : c ⟶ c'} {g g' : m ⟶ m'} (η η' : f ⟶ f')
    (θ : g ⟶ g') (r : k) :
    A.actHom₂ (η + r • η') θ = A.actHom₂ η θ + r • A.actHom₂ η' θ

end Linear

/-- Two families `P`, `Q` of objects *split* a module 2-category into a direct sum: the action
preserves each, every 1-morphism between an object of `P` and an object of `Q` is zero, in either
direction, and every object is equivalent to a direct sum of an object of `P` and an object of
`Q`. -/
structure IsSplitting (A : ModuleTwoCategory MC M) (P Q : M → Prop) : Prop where
  /-- The action preserves the first family. -/
  act_left (c : C) {m : M} : P m → P (A.actObj c m)
  /-- The action preserves the second family. -/
  act_right (c : C) {m : M} : Q m → Q (A.actObj c m)
  /-- There are only zero 1-morphisms from the first family to the second. -/
  isZero_of_left {x y : M} (f : x ⟶ y) : P x → Q y → IsZero f
  /-- There are only zero 1-morphisms from the second family to the first. -/
  isZero_of_right {x y : M} (f : x ⟶ y) : Q x → P y → IsZero f
  /-- Every object is a direct sum of objects of the two families. -/
  exists_directSum (m : M) : ∃ (p q : M) (S : BinaryDirectSum p q),
    P p ∧ Q q ∧ Nonempty (Bicategory.Equivalence S.pt m)

/-- A module 2-category is *indecomposable* when the 2-category is not zero and in every
splitting of it into a direct sum of two module 2-categories one of the two summands is zero.

See more: Décoppet, Finite semisimple module 2-categories, §2.1
Convention: a summand is given by the family of its objects, which need not be closed under equivalence; an object is zero when its identity 1-morphism is a zero object. Linearity of the action is not required. -/
def IsIndecomposable (A : ModuleTwoCategory MC M) : Prop :=
  (∃ m : M, ¬IsZero (𝟙 m)) ∧ ∀ P Q : M → Prop, A.IsSplitting P Q →
    (∀ m, P m → IsZero (𝟙 m)) ∨ ∀ m, Q m → IsZero (𝟙 m)

end HigherFusion.ModuleTwoCategory
