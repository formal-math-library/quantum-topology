import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Module functors

Let a monoidal category `A` act on two categories `M` and `N`. A module functor from `M` to
`N`, also called an `A`-linear functor, is a functor `F` from `M` to `N` together with a natural
isomorphism from `F(a ⊙ m)` to `a ⊙ F(m)` that is compatible with the associativity and the
unit constraints of the two actions.

* `CategoryTheory.MonoidalCategory.LeftModuleFunctor A M N`: the module functors for left
  actions of `A`.
* `CategoryTheory.MonoidalCategory.RightModuleFunctor A M N`: the module functors for right
  actions of `A`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.MonoidalCategory

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
  (M : Type u₂) [Category.{v₂} M] (N : Type u₃) [Category.{v₃} N]

/-- A *left module functor*, or `A`-linear functor, from `M` to `N`, where the monoidal category
`A` acts on the left on the categories `M` and `N`: a pair of a functor `F` from `M` to `N` and
a family of isomorphisms from `F(a ⊙ₗ m)` to `a ⊙ₗ F(m)`, natural in the object `a` of `A` and
in the object `m` of `M`, that is compatible with the associativity constraints of the two
actions and with their unit constraints.

Convention: the family with its naturality and the two compatibilities is Mathlib's `Functor.OplaxLeftLinear`, whose maps `δₗ` go from `F(a ⊙ₗ m)` to `a ⊙ₗ F(m)` as in the source; `A`, `M`, `N` are any categories with actions, where the source has module categories in `Pr`.

See more: brochier-jordan-snyder-dualizability p.26 -/
structure LeftModuleFunctor [MonoidalLeftAction A M] [MonoidalLeftAction A N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  /-- The maps from `F(a ⊙ₗ m)` to `a ⊙ₗ F(m)`, with their naturality and their compatibility
  with the associativity and unit constraints. -/
  [oplaxLeftLinear : functor.OplaxLeftLinear A]
  /-- The maps from `F(a ⊙ₗ m)` to `a ⊙ₗ F(m)` are isomorphisms. -/
  isIso_δₗ (a : A) (m : M) : IsIso (Functor.OplaxLeftLinear.δₗ functor a m)

/-- A *right module functor* from `M` to `N`, where the monoidal category `A` acts on the right
on the categories `M` and `N`: a pair of a functor `F` from `M` to `N` and a family of
isomorphisms from `F(m ⊙ᵣ a)` to `F(m) ⊙ᵣ a`, natural in the object `m` of `M` and in the
object `a` of `A`, that is compatible with the associativity constraints of the two actions
and with their unit constraints.

Convention: the family with its naturality and the two compatibilities is Mathlib's `Functor.OplaxRightLinear`, whose maps `δᵣ` go from `F(m ⊙ᵣ a)` to `F(m) ⊙ᵣ a` as in the source; `A`, `M`, `N` are any categories with actions, where the source has module categories in `Pr`.

See more: brochier-jordan-snyder-dualizability p.26 -/
structure RightModuleFunctor [MonoidalRightAction A M] [MonoidalRightAction A N] where
  /-- The underlying functor. -/
  functor : M ⥤ N
  /-- The maps from `F(m ⊙ᵣ a)` to `F(m) ⊙ᵣ a`, with their naturality and their compatibility
  with the associativity and unit constraints. -/
  [oplaxRightLinear : functor.OplaxRightLinear A]
  /-- The maps from `F(m ⊙ᵣ a)` to `F(m) ⊙ᵣ a` are isomorphisms. -/
  isIso_δᵣ (m : M) (a : A) : IsIso (Functor.OplaxRightLinear.δᵣ functor m a)

variable {A M N}

/-- The maps of a left module functor, as a structure on its functor. -/
instance LeftModuleFunctor.instOplaxLeftLinear [MonoidalLeftAction A M] [MonoidalLeftAction A N]
    (F : LeftModuleFunctor A M N) : F.functor.OplaxLeftLinear A :=
  F.oplaxLeftLinear

/-- The maps of a right module functor, as a structure on its functor. -/
instance RightModuleFunctor.instOplaxRightLinear [MonoidalRightAction A M]
    [MonoidalRightAction A N] (F : RightModuleFunctor A M N) : F.functor.OplaxRightLinear A :=
  F.oplaxRightLinear

end CategoryTheory.MonoidalCategory
