/-
The category of commutative Frobenius algebras over a commutative ring.
-/
import Canon.Frobenius.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The category of commutative Frobenius algebras

For a commutative ring `R`, `CommFrobAlgCat R` is the type of commutative Frobenius algebras over
`R`, and `CommFrobAlgCat.category` makes it a category whose morphisms are the `R`-linear maps
that preserve the product, the unit, the coproduct and the counit, that is Mathlib's
`A →ₐc[R] B`.

## Main definitions

* `CommFrobAlgCat R`: the type of commutative Frobenius algebras over `R`, bundled.
* `CommFrobAlgCat.category`: the category structure, with morphisms `A →ₐc[R] B`.
* `CommFrobAlgCat.of R A`: the object given by a commutative ring `A` with an algebra and a
  coalgebra structure over `R` satisfying the Frobenius law.
-/

open CategoryTheory

universe u v

/-- A **commutative Frobenius algebra** over a commutative ring `R`, bundled: a type with a
commutative ring structure, an `R`-algebra structure and an `R`-coalgebra structure that satisfy
the Frobenius law (`FrobeniusAlgebra`).  These are the objects of the category of commutative
Frobenius algebras over `R`, whose morphisms are given by `CommFrobAlgCat.category`.

See more: carqueville-runkel-introductory-lectures-tqft p.29 -/
structure CommFrobAlgCat (R : Type u) [CommRing R] where
  /-- The underlying type. -/
  carrier : Type v
  /-- The commutative ring structure. -/
  [commRing : CommRing carrier]
  /-- The algebra structure over `R`. -/
  [algebra : Algebra R carrier]
  /-- The coalgebra structure over `R`. -/
  [coalgebra : Coalgebra R carrier]
  /-- The Frobenius law. -/
  [frobenius : FrobeniusAlgebra R carrier]

namespace CommFrobAlgCat

variable {R : Type u} [CommRing R]

instance : CoeSort (CommFrobAlgCat.{u, v} R) (Type v) :=
  ⟨carrier⟩

instance (A : CommFrobAlgCat.{u, v} R) : CommRing A :=
  A.commRing

instance (A : CommFrobAlgCat.{u, v} R) : Algebra R A :=
  A.algebra

instance (A : CommFrobAlgCat.{u, v} R) : Coalgebra R A :=
  A.coalgebra

instance (A : CommFrobAlgCat.{u, v} R) : FrobeniusAlgebra R A :=
  A.frobenius

/-- The **category of commutative Frobenius algebras** over `R`: a morphism from `A` to `B` is a
map `A →ₐc[R] B`, that is an `R`-linear map from `A` to `B` that preserves the product, the unit,
the coproduct and the counit.  The identity of `A` is the identity map, and `f ≫ g` is the map
`g` after `f`.

See more: carqueville-runkel-introductory-lectures-tqft p.29 -/
instance category : Category.{v} (CommFrobAlgCat.{u, v} R) where
  Hom A B := A →ₐc[R] B
  id A := BialgHom.id R A
  comp f g := g.comp f
  id_comp f := BialgHom.comp_id f
  comp_id f := BialgHom.id_comp f
  assoc _ _ _ := rfl

/-- The morphisms of `CommFrobAlgCat R` are maps of the underlying types. -/
instance : ConcreteCategory (CommFrobAlgCat.{u, v} R) (fun A B => A →ₐc[R] B) where
  hom f := f
  ofHom f := f

variable (R) in
/-- The object of `CommFrobAlgCat R` given by a commutative ring `A` with an `R`-algebra and an
`R`-coalgebra structure satisfying the Frobenius law. -/
abbrev of (A : Type v) [CommRing A] [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] :
    CommFrobAlgCat.{u, v} R :=
  ⟨A⟩

end CommFrobAlgCat
