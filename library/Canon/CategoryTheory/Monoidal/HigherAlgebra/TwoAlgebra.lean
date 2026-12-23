/-
2-algebras and their morphisms.
-/
import Canon.CategoryTheory.Monoidal.HigherAlgebra.TwoAlgebraLaws
import Canon.Morita.SymmetricMonoidal

/-!
# 2-algebras

A 2-algebra is an algebra `A` with a bimodule that multiplies left `A`-modules, so that the category
of left `A`-modules becomes a tensor category. It is an algebra object in the symmetric monoidal
bicategory of algebras, bimodules and maps of bimodules, and a morphism of 2-algebras is a bimodule
object there.

## Main definitions

* `CategoryTheory.TwoAlgebra k`: the 2-algebras over a commutative ring `k`.
* `CategoryTheory.TwoAlgebra.Hom A B`: the morphisms from `A` to `B`.
-/

universe u

open CategoryTheory Bicategory Morita.Alg2

namespace ComplementaryLemmas.TwoAlgebraLaws

/-- The monoidal bicategory of `k`-algebras, bimodules and maps of bimodules. A 1-cell `A ⟶ B` is an
`(A, B)`-bimodule. -/
abbrev bimodules (k : Type u) [CommRing k] : MonoidalBicategory (symMonBicat.{u} k) :=
  (symMonBicat k).monoidal

end ComplementaryLemmas.TwoAlgebraLaws

open ComplementaryLemmas.TwoAlgebraLaws

namespace CategoryTheory

/-- A *2-algebra* over a commutative ring `k`: a `k`-algebra `A` with an `(A, A ⊗ A)`-bimodule `M`,
the 2-multiplication, and a left `A`-module `E`, the identity. The product of two left `A`-modules
`V` and `W` is the left `A`-module `M ⊗ (V ⊗ W)`, the first tensor product being over `A ⊗ A`.
Isomorphisms of bimodules express that this product is associative and that `E` is neutral for it,
and they satisfy the pentagon and the triangle equation of a tensor category.

Convention: the compatibility rules, which the source does not write out, are the pentagon and the triangle equation. The algebras are over any commutative ring `k`, in the source over the complex numbers. The associativity isomorphism goes from `U(VW)` to `(UV)W`.

See more: standard textbooks
See more: fhlt-tqft-compact-lie-groups p.26 -/
structure TwoAlgebra (k : Type u) [CommRing k] where
  /-- The algebra `A`. -/
  A : symMonBicat.{u} k
  /-- The `(A, A ⊗ A)`-bimodule `M`. -/
  mul : A ⟶ (bimodules k).tensorObj A A
  /-- The left `A`-module `E`, as an `(A, k)`-bimodule. -/
  unit : A ⟶ (bimodules k).tensorUnit.unit
  /-- The product is associative: `M ⊗ (A ⊗ M)` and `M ⊗ (M ⊗ A)` are isomorphic. -/
  assoc : mul ≫ (bimodules k).tensorHom (𝟙 A) mul ≅
    mul ≫ (bimodules k).tensorHom mul (𝟙 A) ≫ (bimodules k).assocApp A A A
  /-- The module `E` is neutral on the left: `M ⊗ (E ⊗ A)` is isomorphic to `A`. -/
  leftUnit : mul ≫ (bimodules k).tensorHom unit (𝟙 A) ≫ (bimodules k).tensorUnit.lApp A ≅ 𝟙 A
  /-- The module `E` is neutral on the right: `M ⊗ (A ⊗ E)` is isomorphic to `A`. -/
  rightUnit : mul ≫ (bimodules k).tensorHom (𝟙 A) unit ≫ (bimodules k).tensorUnit.rApp A ≅ 𝟙 A
  /-- The pentagon equation for a product of four factors. -/
  pentagon : Pentagon (bimodules k).pentagonator assoc assoc assoc assoc assoc
  /-- The triangle equation for the identity between two factors. -/
  triangle : Triangle (bimodules k).twoUnitors assoc leftUnit rightUnit

variable {k : Type u} [CommRing k]

/-- A *morphism of 2-algebras* from `A` to `B`: a `(B, A)`-bimodule in the bicategory of algebras.
This is an algebra `N` with an `(N, B ⊗ N)`-bimodule `P`, by which left `B`-modules act on left
`N`-modules from the left, and an `(N, N ⊗ A)`-bimodule `Q`, by which left `A`-modules act on them
from the right. Isomorphisms of bimodules express that both are actions and that they commute. They
satisfy the pentagon equations for three factors from `B`, for two from `B` and one from `A`, for
one from `B` and two from `A`, and for three from `A`, and the triangle equations for the identities
of `B` and of `A`.

Convention: the compatibility isomorphisms, of which the source gives no list, are those of a bimodule category with its pentagon and triangle equations.

See more: standard textbooks
See more: fhlt-tqft-compact-lie-groups p.26 -/
structure TwoAlgebra.Hom (A B : TwoAlgebra k) where
  /-- The algebra `N`. -/
  N : symMonBicat.{u} k
  /-- The `(N, B ⊗ N)`-bimodule `P`. -/
  left : N ⟶ (bimodules k).tensorObj B.A N
  /-- The `(N, N ⊗ A)`-bimodule `Q`. -/
  right : N ⟶ (bimodules k).tensorObj N A.A
  /-- The left action is associative. -/
  left_assoc : left ≫ (bimodules k).tensorHom (𝟙 B.A) left ≅
    left ≫ (bimodules k).tensorHom B.mul (𝟙 N) ≫ (bimodules k).assocApp B.A B.A N
  /-- The two actions commute. -/
  middle_assoc : left ≫ (bimodules k).tensorHom (𝟙 B.A) right ≅
    right ≫ (bimodules k).tensorHom left (𝟙 A.A) ≫ (bimodules k).assocApp B.A N A.A
  /-- The right action is associative. -/
  right_assoc : right ≫ (bimodules k).tensorHom (𝟙 N) A.mul ≅
    right ≫ (bimodules k).tensorHom right (𝟙 A.A) ≫ (bimodules k).assocApp N A.A A.A
  /-- The identity of `B` acts as an identity. -/
  left_unit : left ≫ (bimodules k).tensorHom B.unit (𝟙 N) ≫ (bimodules k).tensorUnit.lApp N ≅ 𝟙 N
  /-- The identity of `A` acts as an identity. -/
  right_unit : right ≫ (bimodules k).tensorHom (𝟙 N) A.unit ≫ (bimodules k).tensorUnit.rApp N ≅ 𝟙 N
  /-- The pentagon equation for three factors from `B` and one from `N`. -/
  pentagon_left : Pentagon (bimodules k).pentagonator
    B.assoc left_assoc left_assoc left_assoc left_assoc
  /-- The pentagon equation for two factors from `B`, one from `N` and one from `A`. -/
  pentagon_middle_left : Pentagon (bimodules k).pentagonator
    left_assoc middle_assoc middle_assoc middle_assoc left_assoc
  /-- The pentagon equation for one factor from `B`, one from `N` and two from `A`. -/
  pentagon_middle_right : Pentagon (bimodules k).pentagonator
    middle_assoc right_assoc right_assoc middle_assoc middle_assoc
  /-- The pentagon equation for one factor from `N` and three from `A`. -/
  pentagon_right : Pentagon (bimodules k).pentagonator
    right_assoc A.assoc right_assoc right_assoc right_assoc
  /-- The triangle equation for the identity of `B` between `B` and `N`. -/
  triangle_left : Triangle (bimodules k).twoUnitors left_assoc left_unit B.rightUnit
  /-- The triangle equation for the identity of `A` between `N` and `A`. -/
  triangle_right : Triangle (bimodules k).twoUnitors right_assoc A.leftUnit right_unit

end CategoryTheory
