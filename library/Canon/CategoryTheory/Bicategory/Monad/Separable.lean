import Canon.CategoryTheory.Bicategory.IdempotentCompletion
import Mathlib.CategoryTheory.Idempotents.Basic

universe w v u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]

/-- A left lodule for an endomorphism `g : Y ⟶ Y`: a morphism `f : X ⟶ Y` absorbing `g` on the
codomain side, `g ∘ f = f`, i.e. `f ≫ g = f`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Construction 1.3.8.
Catalogue: qt-def-left-lodule-right-lodule-for-an-idempotent-endomorphism. -/
def IsLeftLodule {X Y : C} (g : Y ⟶ Y) (f : X ⟶ Y) : Prop :=
  f ≫ g = f

/-- A right lodule for an endomorphism `g : Y ⟶ Y`: a morphism `h : Y ⟶ Z` absorbing `g` on the
domain side, `h ∘ g = h`, i.e. `g ≫ h = h`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Construction 1.3.8.
Catalogue: qt-def-left-lodule-right-lodule-for-an-idempotent-endomorphism. -/
def IsRightLodule {Y Z : C} (g : Y ⟶ Y) (h : Y ⟶ Z) : Prop :=
  g ≫ h = h

/-- A bilodule from `e : X ⟶ X` to `e' : Y ⟶ Y`: a morphism `j : X ⟶ Y` that is both a left lodule
for `e'` and a right lodule for `e`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Construction 1.3.8.
Catalogue: qt-def-bilodule-between-idempotents. -/
def IsBilodule {X Y : C} (e : X ⟶ X) (e' : Y ⟶ Y) (j : X ⟶ Y) : Prop :=
  IsRightLodule e j ∧ IsLeftLodule e' j

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An idempotent monad: a monad `p : a ⟶ a` (a monoid in `a ⟶ a`) whose multiplication
`p ≫ p ⟶ p` is an isomorphism.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§1.3.1.
Catalogue: qt-def-idempotent-monad. -/
def IsIdempotentMonad {a : B} (p : a ⟶ a) [MonObj p] : Prop :=
  IsIso (monadMul p)

namespace Adjunction

variable {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- A reflective adjunction `l ⊣ r` (the source's `ι ⊣ ρ` with `ι = r` fully faithful): the counit
`r ≫ l ⟶ 𝟙 b` is an isomorphism.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§1.3.1.
Catalogue: qt-def-reflectively-split-able-idempotent-monad. -/
def IsReflective (adj : Bicategory.Adjunction l r) : Prop :=
  IsIso adj.counit

/-- A separable adjunction `l ⊣ r`: the counit `r ≫ l ⟶ 𝟙 b` has a right inverse
`φ : 𝟙 b ⟶ r ≫ l`, `φ ≫ counit = 𝟙`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.2.
Catalogue: qt-def-separable-adjunction. -/
def IsSeparable (adj : Bicategory.Adjunction l r) : Prop :=
  IsSplitEpi adj.counit

end Adjunction

/-- A monad `p : a ⟶ a` is reflectively split: some reflective adjunction `l ⊣ r` and monad
isomorphism `l ≫ r ≅ p` (a `MonadSplitting`) exist. A reflective splitting is such a
`MonadSplitting` whose adjunction is reflective.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
§1.3.1.
Catalogue: qt-def-reflectively-split-able-idempotent-monad. -/
def IsReflectivelySplit {a : B} (p : a ⟶ a) [MonObj p] : Prop :=
  ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), S.adj.IsReflective

/-- A monad `p : a ⟶ a` is separably split: some separable adjunction `l ⊣ r` and monad
isomorphism `l ≫ r ≅ p` exist. A separable splitting is such a `MonadSplitting` whose
adjunction is separable.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.3.
Catalogue: qt-def-separably-split-able-monad. -/
def IsSeparablySplit {a : B} (p : a ⟶ a) [MonObj p] : Prop :=
  ∃ (b : B) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r), S.adj.IsSeparable

variable (B) in
/-- An idempotent complete 2-category: every hom-category `a ⟶ b` is idempotent complete, and
every separable monad (one with a `SeparabilitySection`) admits a separable splitting.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 1.3.6.
Catalogue: qt-def-idempotent-complete-2-category. -/
class IsIdempotentComplete : Prop where
  isIdempotentComplete_hom : ∀ a b : B, _root_.CategoryTheory.IsIdempotentComplete (a ⟶ b)
  isSeparablySplit : ∀ (a : B) (p : a ⟶ a) [MonObj p],
    Nonempty (SeparabilitySection p) → IsSeparablySplit p

end Bicategory

end CategoryTheory
