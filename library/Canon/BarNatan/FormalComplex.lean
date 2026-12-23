import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Formal complexes over a preadditive category

Bar-Natan's categories of formal complexes, over an arbitrary preadditive category `C`.  A
complex is indexed by all the integers, and it has finite length when its chain objects are zero
objects of `C` outside a bounded range of degrees.  The additive closure `CategoryTheory.Mat_`
of a preadditive category has a zero object, the empty formal sum, and so has such complexes;
a category without zero object has none.

* `BarNatan.Kom C` is the category of cochain complexes over `C` of finite length, with chain
  maps as morphisms.  It is the full subcategory of Mathlib's `CochainComplex C ℤ` on the
  complexes whose chain objects are zero outside a bounded range of degrees.
* `BarNatan.KomH C` is `Kom C` modulo homotopy: the same objects, and chain maps are taken up
  to chain homotopy, in the sense of Mathlib's `Homotopy`.  Two complexes are isomorphic in
  `KomH C` exactly when they are homotopy equivalent.
* `BarNatan.KomH.quotient C : Kom C ⥤ KomH C` is the quotient functor.
* `BarNatan.Kom.complex K` is the cochain complex underlying the formal complex `K`,
  `BarNatan.Kom.HomotopyEquivalent K L` says that `K` and `L` are isomorphic in `KomH C`, and
  `BarNatan.Kom.SameClass f g` says that the chain maps `f` and `g` are equal in `KomH C`.

The differentials raise the degree by one, as in the complexes that Bar-Natan attaches to
tangle diagrams.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A cochain complex over `C`, indexed by the integers, has *finite length* when all its chain
objects outside some bounded range `a ≤ i ≤ b` of degrees are zero objects.

See more: bar-natan-tangles-cobordisms p.12 -/
def finiteLength : ObjectProperty (CochainComplex C ℤ) :=
  fun K => ∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i → Limits.IsZero (K.X i)

/-- The category `Kom(C)` of **formal complexes** over a preadditive category `C`: its objects
are the cochain complexes over `C` of finite length (differentials of degree `+1` with
`d ≫ d = 0`), and its morphisms are the chain maps, composed degree by degree.

Convention: a chain of finite length is a complex indexed by all the integers whose terms are zero objects of `C` outside a bounded range of degrees, that is, only finitely many terms are non-zero; no zero object of `C` is assumed, and over a `C` without one there is no such complex.

See more: bar-natan-tangles-cobordisms p.12
See more: bar-natan-tangles-cobordisms p.12 -/
abbrev Kom : Type (max u v) :=
  (finiteLength C).FullSubcategory

/-- Two parallel morphisms of `Kom C` are *homotopic* when there is a chain homotopy between
the underlying chain maps: maps `h : K.X i ⟶ L.X (i - 1)` with `f - g = d ≫ h + h ≫ d`.

See more: bar-natan-tangles-cobordisms p.13 -/
def Kom.homotopic : HomRel (Kom C) :=
  fun _ _ f g => Nonempty (Homotopy f.hom g.hom)

/-- The category `Kom/h(C)` of formal complexes **modulo homotopy**: it has the objects of
`Kom C`, and homotopic morphisms of `Kom C` are identified.  It is the quotient category of
`Kom C` by the relation `Kom.homotopic C`.

See more: bar-natan-tangles-cobordisms p.13 -/
abbrev KomH : Type (max u v) :=
  Quotient (Kom.homotopic C)

/-- The quotient functor `Kom C ⥤ Kom/h(C)`, the identity on objects, sending a chain map to
its homotopy class. -/
def KomH.quotient : Kom C ⥤ KomH C :=
  Quotient.functor (Kom.homotopic C)

variable {C}

/-- The cochain complex underlying a formal complex. -/
def Kom.complex (K : Kom C) : CochainComplex C ℤ :=
  K.obj

/-- Two formal complexes are *homotopy equivalent* when they are isomorphic in `Kom/h(C)`. -/
def Kom.HomotopyEquivalent (K L : Kom C) : Prop :=
  Nonempty ((KomH.quotient C).obj K ≅ (KomH.quotient C).obj L)

/-- Two parallel morphisms of `Kom C` *have the same class* in `Kom/h(C)` when the quotient
functor sends them to the same morphism. -/
def Kom.SameClass {K L : Kom C} (f g : K ⟶ L) : Prop :=
  (KomH.quotient C).map f = (KomH.quotient C).map g

end BarNatan
