import Mathlib.CategoryTheory.Functor.Basic

/-!
# Fully faithful functors

`CategoryTheory.Functor.IsFullyFaithful F` says that the functor `F` induces a bijection on every
set of morphisms. It is the conjunction of Mathlib's `Functor.Full` and `Functor.Faithful`, and it
holds exactly when Mathlib's structure `Functor.FullyFaithful F` has an element; both facts are
proved with the tests.
-/

namespace CategoryTheory

namespace Functor

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- A functor `F : A ⥤ B` is *fully faithful* when, for all objects `a` and `a'` of `A`, the map
from the morphisms `a ⟶ a'` to the morphisms `F.obj a ⟶ F.obj a'` that sends `f` to `F.map f` is
a bijection.

See more: clay-harmonic-analysis-trace-formula p.279
See more: milne-intro-shimura-varieties p.3 -/
def IsFullyFaithful (F : A ⥤ B) : Prop :=
  ∀ a a' : A, Function.Bijective (F.map : (a ⟶ a') → (F.obj a ⟶ F.obj a'))

end Functor

end CategoryTheory
