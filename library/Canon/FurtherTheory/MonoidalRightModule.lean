/-
Monoidal right modules over a braided monoidal category.
-/
import Canon.TensorCat.DrinfeldCenterCat
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Monoidal right modules over a braided category

For a linear braided monoidal category `A`, the structure of a monoidal right `A`-module on a
linear monoidal category `P` is a right exact linear braided monoidal functor from `A` to the
Drinfeld centre of `P`. A monoidal left `A`-module is a monoidal right module over `A` with the
reversed braiding.

* `FurtherTheory.MonoidalRightModule k A P`: such structures.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat

universe w v u v₁ u₁

set_option linter.checkUnivs false in
/-- The structure of a monoidal right module over the `k`-linear braided monoidal category `A`
on the linear monoidal category `P`: a functor `A ⥤ Z(P)` to the Drinfeld centre that is
`k`-linear (additive, linear on morphisms and right exact), monoidal and braided.

For a monoidal left module the braiding of `A` is reversed.

See more: kong-zheng-center-functor-fully p.18
Convention: finiteness of the source's categories is dropped (any linear monoidal `P`, any linear braided `A`) and colimits are taken in `Z(P)`; `k`-linear is read as right exact and linear on morphisms, as the source does; `P` is a parameter, and the structure on it is what is recorded. -/
structure MonoidalRightModule (k : Type w) [Field k] (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
    (P : LinearMonoidalCat.{w, v, u} k) where
  /-- The functor to the centre. -/
  functor : A ⥤ DrinfeldCenter P
  /-- The monoidal structure of the functor. -/
  [monoidal : functor.Monoidal]
  /-- The functor is additive. -/
  additive : functor.Additive
  /-- The functor is linear on morphisms. -/
  linear : functor.Linear k
  /-- The functor is right exact. -/
  preservesFiniteColimits : Limits.PreservesFiniteColimits functor
  /-- The functor carries the braiding of `A` to the braiding of the centre. -/
  braided : ∀ X Y : A, μ functor X Y ≫ functor.map (β_ X Y).hom =
    (β_ (functor.obj X) (functor.obj Y)).hom ≫ μ functor Y X

namespace MonoidalRightModule

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] {_ : BraidedCategory A} {P : LinearMonoidalCat.{w, v, u} k}

/-- The functor of a monoidal right module is monoidal. -/
instance instMonoidal (S : MonoidalRightModule k A P) : S.functor.Monoidal :=
  S.monoidal

end MonoidalRightModule

end FurtherTheory

end
