/-
Topological quantum field theories with corners.
-/
import Canon.Bordism.Bicategory
import Canon.Bordism.CobBicat
import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Canon.Lemmas.Bordism.Oriented.TightSum
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Topological quantum field theories with corners

A topological quantum field theory with corners, or extended topological quantum field theory,
is a 2-functor from the bicategory of manifolds with corners, built from gluings
(`Oriented.CobBicat.bicategory`), to the 2-category of additive categories which restricts to a
topological quantum field theory on the closed manifolds.

The closed manifolds of dimension `m + 1` are the 1-cells from the empty manifold to itself,
and the cobordisms between them are the 2-cells between these 1-cells.  Composition of such
1-cells is disjoint union, so they form a monoidal category, the category of cobordisms of
dimension `m + 2` (Mathlib's `CategoryTheory.EndMonoidal`).  Its symmetry is the class of the
twist cobordisms, the mapping cylinders of the diffeomorphisms which exchange the two parts of a
disjoint union, and a topological quantum field theory carries a twist to the symmetry of the
tensor product of the target.

## Main definitions

* `Oriented.CobBicat.IsTwist η`: the 2-cell `η : f ≫ g ⟶ g ≫ f` between closed manifolds is
  the class of the twist of `f` and `g`.
* `Oriented.CobBicat.closedValues F`: the functor `M ↦ F M (𝟙_)`, `N ↦ (F N)_{𝟙_}` on closed
  manifolds and the cobordisms between them.
* `BordismB.TQFTWithCorners m`: the topological quantum field theories with corners.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB

universe v u

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ}

/-- The values on closed manifolds of a 2-functor `F` from a bicategory of manifolds with
corners to additive categories, when the category `F ∅` of the empty manifold has a tensor
product with unit `𝟙_`: the functor from the category of the 1-cells `∅ ⟶ ∅` and the 2-cells
between them to `F ∅` which sends a 1-cell `M` to the object `F M (𝟙_)`, and a 2-cell `N` to the
component at `𝟙_` of the natural transformation `F N`. -/
def closedValues (F : Pseudofunctor (CobBicat m) AdditiveCat.{v, u})
    [MonoidalCategory (F.obj (emptyObj m)).carrier] :
    EndMonoidal (emptyObj m) ⥤ (F.obj (emptyObj m)).carrier where
  obj M := (F.map M).hom.toFunctor.obj (𝟙_ _)
  map N := (F.map₂ N).hom.toNatTrans.app (𝟙_ _)
  map_id M := congrArg (fun θ => θ.hom.toNatTrans.app (𝟙_ _)) (F.map₂_id M)
  map_comp N N' := congrArg (fun θ => θ.hom.toNatTrans.app (𝟙_ _)) (F.map₂_comp N N')

/-- The 2-cell `η` is a *twist* of the closed manifolds `f` and `g`: it is the class of the
mapping cylinder of the diffeomorphism from the disjoint union of `f` and `g` to the disjoint
union of `g` and `f` which carries each point of `f` and each point of `g` to the same point. -/
def IsTwist {f g : emptyObj m ⟶ emptyObj m} (η : f ≫ g ⟶ g ≫ f) : Prop :=
  ∃ Θ : (glue (M := (emptyObj m).as) (N := (emptyObj m).as) (P := (emptyObj m).as) f g).carrier →
      (glue (M := (emptyObj m).as) (N := (emptyObj m).as) (P := (emptyObj m).as) g f).carrier,
    TwoBordism.Class.IsMappingCylinder (M := (emptyObj m).as) (N := (emptyObj m).as) η Θ ∧
    (∀ p, Θ (glueL f g p) = glueR g f p) ∧ ∀ q, Θ (glueR f g q) = glueL g f q

end Oriented.CobBicat

namespace BordismB

open Oriented (CobBicat)

/-- A *topological quantum field theory with corners* of dimension `m + 2`, or extended topological
quantum field theory: a 2-functor `F` from the bicategory of manifolds with corners of dimensions
`m`, `m + 1` and `m + 2`, built from gluings (`Oriented.CobBicat.bicategory`), to the 2-category
of additive categories, additive functors and natural transformations, and the structure of an
additive symmetric tensor category on the category `F ∅` of the empty manifold, such that `F`
restricts to a topological quantum field theory with values in `F ∅`. That is, the rule which
sends a closed manifold `M` of dimension `m + 1`, a 1-cell from `∅` to `∅`, to the object `F M
(𝟙_)`, and a cobordism `N` between two of them, a 2-cell, to the component at the unit object `𝟙_`
of the natural transformation `F N`, is a tensor functor from the category of cobordisms of
dimension `m + 2` to `F ∅` which carries every twist of two closed manifolds to the symmetry of `F
∅`. So `F` gives an additive category for every closed manifold of dimension `m`, an additive
functor for every cobordism of dimension `m + 1` and a natural transformation for every class of
cobordisms with corners of dimension `m + 2`.

See more: khovanov-functor-valued-tangles p.53
See more: khovanov-functor-valued-tangles p.5
Convention: a 2-functor is a pseudofunctor (the source's `n` is `m + 2`); the cobordism category is the 1-cells from the empty object to itself, composition as tensor product; a tensor category is symmetric monoidal and a theory is a monoidal functor compatible with every twist cobordism; nothing is asked of `F` on disjoint unions of objects. -/
structure TQFTWithCorners (m : ℕ) where
  /-- The 2-functor to additive categories. -/
  toPseudofunctor : Pseudofunctor (CobBicat m) AdditiveCat.{v, u}
  /-- The tensor product on the category of the empty manifold. -/
  [monoidal : MonoidalCategory (toPseudofunctor.obj (CobBicat.emptyObj m)).carrier]
  /-- The symmetry of the tensor product. -/
  [symmetric : SymmetricCategory (toPseudofunctor.obj (CobBicat.emptyObj m)).carrier]
  /-- The tensor product is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive (toPseudofunctor.obj (CobBicat.emptyObj m)).carrier]
  /-- The values on closed manifolds form a tensor functor. -/
  restriction : (CobBicat.closedValues toPseudofunctor).Monoidal
  /-- The value of a twist of two closed manifolds is the symmetry, through the isomorphisms of
  the tensor functor. -/
  map_twist : ∀ {M M' : EndMonoidal (CobBicat.emptyObj m)} (η : M ⊗ M' ⟶ M' ⊗ M),
    CobBicat.IsTwist η →
    Functor.LaxMonoidal.μ (CobBicat.closedValues toPseudofunctor) M M' ≫
        (CobBicat.closedValues toPseudofunctor).map η =
      (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (CobBicat.closedValues toPseudofunctor) M' M

namespace TQFTWithCorners

variable {m : ℕ} (Z : TQFTWithCorners.{v, u} m)

instance : MonoidalCategory (Z.toPseudofunctor.obj (CobBicat.emptyObj m)).carrier :=
  Z.monoidal

instance : SymmetricCategory (Z.toPseudofunctor.obj (CobBicat.emptyObj m)).carrier :=
  Z.symmetric

instance : MonoidalPreadditive (Z.toPseudofunctor.obj (CobBicat.emptyObj m)).carrier :=
  Z.monoidalPreadditive

instance : (CobBicat.closedValues Z.toPseudofunctor).Monoidal :=
  Z.restriction

end TQFTWithCorners

end BordismB
