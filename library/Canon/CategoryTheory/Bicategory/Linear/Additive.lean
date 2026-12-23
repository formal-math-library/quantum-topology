import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Additive structure on the 1-morphisms of a bicategory

For a bicategory this file defines fully faithful 1-morphisms and simple objects and, when the
categories of 1-morphisms are preadditive, local additivity, direct sums of objects and local
semisimplicity.

## Main definitions

* `CategoryTheory.Bicategory.IsFullyFaithful`: composition with the 1-morphism is a fully
  faithful functor.
* `CategoryTheory.Bicategory.IsSimple`: an object that is not zero and whose fully faithful
  1-morphisms from objects that are not zero are equivalences.
* `CategoryTheory.Bicategory.IsLocallyAdditive`: the categories of 1-morphisms have finite
  biproducts and composition is additive.
* `CategoryTheory.Bicategory.BinaryDirectSum`: a direct sum of two objects.
* `CategoryTheory.Bicategory.IsLocallySemisimple`,
  `CategoryTheory.Bicategory.IsLocallyFiniteSemisimple`: the categories of 1-morphisms are
  semisimple, respectively finite semisimple.
-/

universe w v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism `f : A ⟶ X` of a bicategory is *fully faithful* when, for every object `a`,
composition with `f` is a full and faithful functor from the category of 1-morphisms `a ⟶ A` to
the category of 1-morphisms `a ⟶ X`. -/
def IsFullyFaithful {A X : B} (f : A ⟶ X) : Prop :=
  ∀ a : B, (postcomp a f).Full ∧ (postcomp a f).Faithful

/-- An object `X` of a bicategory is *simple* when it is not a zero object and every fully
faithful 1-morphism `f : A ⟶ X` either has a zero object `A` as its source or is an equivalence,
that is, is isomorphic to the 1-morphism of an adjoint equivalence between `A` and `X`.  Here an
object is a zero object when its category of 1-endomorphisms is equivalent to the category with
one object and one morphism.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: stated for every bicategory: the definition uses neither the linear structure of the source's 2-category nor its zero 1-morphisms. A subobject of `X` is a class of fully faithful 1-morphisms into `X`; the condition is asked of every fully faithful 1-morphism into `X`, that is, of every representative of every subobject. -/
def IsSimple (X : B) : Prop :=
  ¬IsZeroObject X ∧ ∀ (A : B) (f : A ⟶ X), IsFullyFaithful f →
    IsZeroObject A ∨ ∃ e : Bicategory.Equivalence A X, Nonempty (e.hom ≅ f)

variable [∀ a b : B, Preadditive (a ⟶ b)]

variable (B) in
/-- A bicategory with preadditive categories of 1-morphisms is *locally additive* when these
categories have finite biproducts and composition with a 1-morphism, on either side, is additive
on 2-morphisms. -/
class IsLocallyAdditive : Prop where
  homBiproducts (a b : B) : HasFiniteBiproducts (a ⟶ b)
  whiskerLeft_add {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η + θ) = f ◁ η + f ◁ θ
  add_whiskerRight {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η + θ) ▷ h = η ▷ h + θ ▷ h

attribute [instance] IsLocallyAdditive.homBiproducts

/-- A *direct sum* of two objects `X₁` and `X₂` of a bicategory with preadditive categories of
1-morphisms: an object `pt` with inclusions `ι₁`, `ι₂` and projections `π₁`, `π₂` such that
`ι₁ ≫ π₁` and `ι₂ ≫ π₂` are isomorphic to identity 1-morphisms, `ι₁ ≫ π₂` and `ι₂ ≫ π₁` are zero
1-morphisms, and the identity 1-morphism of `pt` is isomorphic to a biproduct of `π₁ ≫ ι₁` and
`π₂ ≫ ι₂`. -/
structure BinaryDirectSum (X₁ X₂ : B) where
  pt : B
  ι₁ : X₁ ⟶ pt
  ι₂ : X₂ ⟶ pt
  π₁ : pt ⟶ X₁
  π₂ : pt ⟶ X₂
  ιπ₁ : ι₁ ≫ π₁ ≅ 𝟙 X₁
  ιπ₂ : ι₂ ≫ π₂ ≅ 𝟙 X₂
  isZero_ι₁_π₂ : IsZero (ι₁ ≫ π₂)
  isZero_ι₂_π₁ : IsZero (ι₂ ≫ π₁)
  bicone : BinaryBicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)
  isBilimit : bicone.IsBilimit
  biconeIso : bicone.pt ≅ 𝟙 pt

variable (B) in
/-- A locally additive bicategory *has finite direct sums* when it has an object whose identity
1-morphism is zero and every two of its objects have a direct sum.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.13
Convention: stated for preadditive categories of 1-morphisms, with no ground field; a zero object is recognised by its identity 1-morphism being zero, which for locally additive bicategories is the same as having a trivial category of endomorphisms. -/
class HasFiniteDirectSums : Prop extends IsLocallyAdditive B where
  exists_isZero : ∃ Z : B, IsZero (𝟙 Z)
  nonempty_binaryDirectSum (X₁ X₂ : B) : Nonempty (BinaryDirectSum X₁ X₂)

/-- An object is *decomposable* when it is equivalent to a direct sum of two objects whose
identity 1-morphisms are not zero. -/
def IsDecomposable (X : B) : Prop :=
  ∃ (X₁ X₂ : B) (S : BinaryDirectSum X₁ X₂), ¬IsZero (𝟙 X₁) ∧ ¬IsZero (𝟙 X₂) ∧
    Nonempty (Bicategory.Equivalence S.pt X)

/-- An object is *indecomposable* when its identity 1-morphism is not zero and it is not
decomposable. -/
def IsIndecomposable (X : B) : Prop :=
  ¬IsZero (𝟙 X) ∧ ¬IsDecomposable X

variable (B) in
/-- A bicategory with preadditive categories of 1-morphisms is *locally semisimple* when it is
locally additive and each of its categories of 1-morphisms is a semisimple category.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: stated for a bicategory with preadditive categories of 1-morphisms, with no ground field; the additivity of composition, which holds in a linear 2-category, is part of the condition. -/
class IsLocallySemisimple : Prop extends IsLocallyAdditive B where
  isSemisimpleCategory (a b : B) : IsSemisimpleCategory (a ⟶ b)

variable (B) in
/-- A locally semisimple bicategory is *locally finite semisimple* when in each of its
categories of 1-morphisms the simple objects fall into finitely many isomorphism classes. -/
class IsLocallyFiniteSemisimple : Prop extends IsLocallySemisimple B where
  finite_simpleClasses (a b : B) :
    Finite {f : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple f.out}

end CategoryTheory.Bicategory
