/-
Horizontal composites of bounded complexes of 1-morphisms.
-/
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# Horizontal composites of bounded complexes

In a bicategory whose categories of 1-morphisms are additive and whose composition is additive,
two bounded complexes of 1-morphisms, from `a` to `b` and from `b` to `c`, have a composite from
`a` to `c`: the total complex of the composites of their terms.  A diagram cut into pieces gets
in this way the complex of the composite of the complexes of its pieces.

## Main definitions

* `FoamCat.BoundedHomComplex a b`: bounded cochain complexes of 1-morphisms from `a` to `b`.
* `FoamCat.identityComplex a`: the identity 1-morphism in degree `0`.
* `FoamCat.hcompComplex`: the horizontal composite.
* `FoamCat.shiftHomComplex`: the shift in homological degree.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace FoamCat

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The bounded cochain complexes of 1-morphisms from `a` to `b`. -/
abbrev BoundedHomComplex (a b : B) : Type (max v w) :=
  {K : CochainComplex (a ⟶ b) ℤ // K.IsBounded}

/-- A complex with its only term in one degree is bounded. -/
theorem isBounded_single {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] (X : C)
    (i : ℤ) : ((single C (ComplexShape.up ℤ) i).obj X).IsBounded :=
  (Set.finite_singleton i).subset fun j hj =>
    by_contra fun h => hj (isZero_single_obj_X (ComplexShape.up ℤ) i X j h)

/-- A bounded complex shifted in homological degree is bounded. -/
theorem isBounded_shift {C : Type*} [Category C] [Preadditive C] {K : CochainComplex C ℤ}
    (h : K.IsBounded) (k : ℤ) :
    ((shiftFunctor (CochainComplex C ℤ) k).obj K).IsBounded :=
  (h.preimage (add_left_injective k).injOn).subset fun _ hi => hi

/-- A bounded complex of 1-morphisms shifted by `[k]`: its term in degree `i` is the old term in
degree `i + k`, and the differential is multiplied by `(-1) ^ k`. -/
def shiftHomComplex {a b : B} (K : BoundedHomComplex a b) (k : ℤ) : BoundedHomComplex a b :=
  ⟨(shiftFunctor (CochainComplex (a ⟶ b) ℤ) k).obj K.1, isBounded_shift K.2 k⟩

variable [∀ a b : B, HasFiniteBiproducts (a ⟶ b)]

/-- The complex whose only term is the identity 1-morphism, in degree `0`. -/
def identityComplex (a : B) : BoundedHomComplex a a :=
  haveI : HasZeroObject (a ⟶ a) := hasZeroObject_of_hasFiniteBiproducts _
  ⟨(single (a ⟶ a) (ComplexShape.up ℤ) 0).obj (𝟙 a), isBounded_single _ _⟩

variable [LocallyPreadditive B]

/-- The horizontal composite of a bounded complex `K` of 1-morphisms from `a` to `b` and a
bounded complex `L` from `b` to `c`: the total complex of the double complex of the composites
`K^i` followed by `L^j`, whose term in degree `n` is their sum over `i + j = n` and whose
differential on that of `K^i` and `L^j` is that of `K` whiskered by `L^j` plus `(-1) ^ i` times
that of `L` whiskered by `K^i`.

See more: queffelec-rose-athfraksl-n-foam p.185
See more: standard textbooks
Convention: `K` is the factor applied first; the sign is the Koszul sign of its degree. -/
def hcompComplex {a b c : B} (K : BoundedHomComplex a b) (L : BoundedHomComplex b c) :
    BoundedHomComplex a c :=
  haveI := precomposing_additive a b c
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  haveI := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  ⟨mapBifunctor K.1 L.1 (precomposing a b c) (ComplexShape.up ℤ),
    isBounded_mapBifunctor (precomposing a b c) K.2 L.2⟩

end FoamCat

end
