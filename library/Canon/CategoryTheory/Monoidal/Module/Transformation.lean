/-
Module natural transformations between module functors.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Module natural transformations

Let a monoidal category `C` act on the left on categories `M` and `N`: these are left
`C`-module categories (Mathlib's `MonoidalLeftAction`, with `c ⊙ₗ m` for the action). A left
`C`-module functor `F : M ⥤ N` carries natural isomorphisms
`δₗ F c m : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m`, its structure isomorphisms, subject to an associativity
and a unit law (Mathlib's `Functor.LeftLinear`).

## Main definitions

* `CategoryTheory.NatTrans.IsLeftModuleTransformation C η`: the natural transformation `η`
  between left `C`-module functors is a left `C`-module transformation.
-/

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction Functor.OplaxLeftLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- A natural transformation `η : F ⟶ G` between left `C`-module functors `F G : M ⥤ N` is a
**left `C`-module transformation** when, for all objects `c` of `C` and `m` of `M`, the two
morphisms `F (c ⊙ₗ m) ⟶ c ⊙ₗ G m` agree: the structure isomorphism
`δₗ F c m : F (c ⊙ₗ m) ⟶ c ⊙ₗ F m` of `F` followed by `c ⊙ₗ η_m`, and `η_{c ⊙ₗ m}` followed by
the structure isomorphism `δₗ G c m : G (c ⊙ₗ m) ⟶ c ⊙ₗ G m` of `G`.

See more: dsps-dualizable-tensor-categories p.40
See more: dsps-dualizable-tensor-categories p.40 -/
def NatTrans.IsLeftModuleTransformation {F G : M ⥤ N} [F.LeftLinear C] [G.LeftLinear C]
    (η : F ⟶ G) : Prop :=
  ∀ (c : C) (m : M), δₗ F c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δₗ G c m

end CategoryTheory
