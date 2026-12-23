/-
The braided monoidal category that a three-dimensional extended field theory assigns to the
circle.
-/
import Canon.Bordism.BordismBicatCells
import Canon.Bordism.CircleCells
import Canon.CategoryTheory.Bicategory.Linear.PseudomonoidCategory

/-!
# The category of the circle of an extended field theory

A three-dimensional extended field theory is a symmetric monoidal homomorphism `Z` from the
oriented bordism bicategory of dimensions one, two and three to the bicategory of finite
semisimple `k`-linear categories with the Deligne product.  The category `Z(S¹)` which it assigns to the
circle is braided monoidal: the pair of pants gives the tensor product, the disc gives the unit
object, and the associativity, unit and braiding isomorphisms are the images under `Z` of
classes of three-dimensional bordisms, namely of mapping cylinders of diffeomorphisms of
surfaces.

This file does not build that structure on the category `Z(S¹)`.  It defines the relation which
says that a given braided monoidal `k`-linear category is the category `Z(S¹)` with this
structure, up to a `k`-linear braided monoidal equivalence.

## Main definitions

* `BordismB.BordismBicat.IsBraidedCircleCategory V Z C`: for a Deligne symmetric monoidal
  structure `V` and a symmetric monoidal homomorphism `Z` from `BordismB.BordismBicat 1`, the
  braided monoidal `k`-linear category `C` is the braided monoidal category `Z(S¹)`.

## Implementation notes

The circle, the pair of pants, the disc and the classes of bordisms form a balanced
pseudomonoid of the bordism bicategory (`BordismB.MonoidalCells.IsCirclePseudomonoid`), and the
homomorphism `Z` carries it to cells on the object `Z(S¹)` which make a braided monoidal
category of it
(`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat.IsBraidedEquivalenceOfImage`).  With
the twist, which is the image of the Dehn twist of the cylinder, the relation for a fixed
balanced pseudomonoid is
`CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat.IsBalancedCategoryOfImage`.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory

namespace BordismB.BordismBicat

variable {k : Type w} [Field k]
  (V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, u} k)
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
  (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The braided monoidal `k`-linear category `C` is the *braided monoidal category of the
field theory* `Z`, a symmetric monoidal homomorphism from the oriented bordism bicategory of
dimensions one, two and three (closed oriented 1-manifolds, oriented surfaces between them,
classes of oriented 3-manifolds with corners between those) to the bicategory of finite
semisimple `k`-linear categories with the Deligne product.  Up to a `k`-linear braided monoidal
equivalence, `C` is the category `Z(S¹)` with

* the tensor product `X ⊗ Y = T (X ⊠ Y)`, where `T : Z(S¹) ⊠ Z(S¹) → Z(S¹)` is the functor of
  the pair of pants after the equivalence `Z(S¹) ⊠ Z(S¹) ≃ Z(S¹ ⊔ S¹)` of `Z`;
* the unit object `Z(D)(1)`, where `Z(D)` is the functor of the disc after the equivalence of
  the unit category with `Z(∅)`, and `1` is the generator of the unit category;
* the associativity isomorphism which is the image under `Z` of the class of bordisms between
  the two decompositions of the sphere with four holes into pairs of pants, and the unit
  isomorphisms which are the images of the classes of bordisms from the pair of pants with a
  disc glued into a leg to the cylinder;
* the braiding which is the image under `Z` of the class of the braided pair of pants, a bordism
  from the pair of pants to the pair of pants with its two incoming circles exchanged.

In the definition, the circle with these bordisms is a balanced pseudomonoid `P` of the bordism
bicategory, and `C` is equivalent to the category `Z(S¹)` with the structure given by the
image of `P` under `Z`.  The classes of bordisms are classes of mapping cylinders
(`BordismB.MonoidalCells.IsCirclePseudomonoid`): of the diffeomorphisms which commute with the
reflections of the surfaces for the associativity and unit isomorphisms, and of a half twist of
the two legs for the braiding.

See more: carqueville-runkel-introductory-lectures-tqft p.35
See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: carqueville-runkel-introductory-lectures-tqft p.37
See more: carqueville-runkel-introductory-lectures-tqft p.36
Convention: `Bord_{3,2,1}` is `BordismB.BordismBicat 1`. The structure on `Z(S¹)` is not built: the relation holds for every `C` braided equivalent to it. -/
def IsBraidedCircleCategory : Prop :=
  ∃ (P : BalancedPseudomonoid (BordismBicat 1)) (E : C ≌ V.imageObj Z P.carrier),
    (monoidalCells 1).IsCirclePseudomonoid P ∧ V.IsBraidedEquivalenceOfImage Z P E

end BordismB.BordismBicat
