/-
Restriction of scalars of commutative algebras along the structure map of an algebra `K → L`.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Restriction of scalars for commutative algebras

For a `K`-algebra `L`, an algebra over `L` is one over `K` through the map `K → L`.

## Main definitions

* `CommAlgCat.restrictScalarsAlgebraMap K L`: the functor from `L`-algebras to `K`-algebras;
  composed with a functor of points on `K`-algebras it is the base change of that functor to `L`.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace CommAlgCat

variable (K L : Type u) [CommRing K] [CommRing L] [Algebra K L]

/-- Restriction of scalars along `K → L`: an `L`-algebra `A` goes to the ring `A` with the
structure map `K → L → A`, and a map of `L`-algebras to the same map, now `K`-linear.  A functor
of points `X` on `K`-algebras has as base change to `L` the composite
`restrictScalarsAlgebraMap K L ⋙ X`, whose value at `A` is `X A`.

See more: standard textbooks -/
def restrictScalarsAlgebraMap : CommAlgCat.{u} L ⥤ CommAlgCat.{u} K where
  obj A := letI : Algebra K A := Algebra.compHom A (algebraMap K L); of K A
  map {A B} g :=
    letI : Algebra K A := Algebra.compHom A (algebraMap K L)
    letI : Algebra K B := Algebra.compHom B (algebraMap K L)
    haveI : IsScalarTower K L A := .of_algebraMap_eq' rfl
    haveI : IsScalarTower K L B := .of_algebraMap_eq' rfl
    ofHom (g.hom.restrictScalars K)
  map_id _ := rfl
  map_comp _ _ := rfl

end CommAlgCat
