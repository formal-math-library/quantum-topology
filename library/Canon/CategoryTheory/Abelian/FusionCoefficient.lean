/-
The fusion coefficients of a family of objects of an abelian monoidal category.
-/
import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Fusion coefficients

Let `X : I → C` be a family of objects of an abelian monoidal category, for instance a system
of representatives of the isomorphism classes of simple objects of a multitensor category. The
fusion coefficient `N_{jk}^i` is the multiplicity `[X_j ⊗ X_k : X_i]` of `X_i` in a
Jordan–Hölder series of the tensor product `X_j ⊗ X_k`.

* `CategoryTheory.Abelian.fusionCoeff X i j k`: the number `N_{jk}^i`.
-/

namespace CategoryTheory.Abelian

open MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- The **fusion coefficient** `N_{jk}^i` of a family `X : I → C` of objects of an abelian
monoidal category: the multiplicity `[X_j ⊗ X_k : X_i]` of `X_i` in the tensor product
`X_j ⊗ X_k`, that is the number of quotients isomorphic to `X_i` in a Jordan–Hölder series of
`X_j ⊗ X_k`. By the Jordan–Hölder theorem the number does not depend on the series. In the
source the category is a multitensor category and the family consists of one simple object
from each isomorphism class of simple objects.

Convention: the upper index is the first argument, `fusionCoeff X i j k` is `N_{jk}^i`. The family may be any family of objects of any abelian monoidal category: `N_{jk}^i = 0` when `X_j ⊗ X_k` has no Jordan–Hölder series, which does not happen in a multitensor category, and when `X_i` is not simple.

See more: egno-tensor-categories p.136 -/
noncomputable def fusionCoeff {I : Type w} (X : I → C) (i j k : I) : ℕ :=
  compositionMultiplicity (X j ⊗ X k) (X i)

end CategoryTheory.Abelian
