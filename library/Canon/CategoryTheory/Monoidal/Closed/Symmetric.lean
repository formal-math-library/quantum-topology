import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Closed symmetric monoidal categories

A closed symmetric monoidal category is a symmetric monoidal category with an internal hom: for
every object `Y` a right adjoint `F(Y, -)` of the product with `Y`.

## Main definition

* `CategoryTheory.ClosedSymmetricMonoidalCategory C`: the closed structures of the symmetric
  monoidal category `C`.
-/

namespace CategoryTheory

universe v u

/-- A closed symmetric monoidal category: a symmetric monoidal category `C`, with product `⊗`
and unit object `𝟙_ C`, together with an internal hom, that is, for every object `Y` a functor
`F(Y, -)` right adjoint to the product with `Y`, so that `Hom(X ⊗ Y, Z) ≅ Hom(X, F(Y, Z))`.  The
symmetric monoidal category is given by Mathlib's classes, and the internal hom is a term of
Mathlib's class `MonoidalClosed C`, of which this is another name.

Convention: as in Mathlib the right adjoints `F(Y, -)` are given for the functors `Y ⊗ -`; by the symmetry they are right adjoints of the functors `- ⊗ Y` of the sources, and the dependence of `F(Y, Z)` on `Y`, with the naturality in `Y`, is the one that these adjunctions determine.
See more: lms-equivariant-stable p.65 -/
abbrev ClosedSymmetricMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Type (max u v) :=
  MonoidalClosed C

end CategoryTheory
