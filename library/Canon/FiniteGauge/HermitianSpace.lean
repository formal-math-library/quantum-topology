/-
Hermitian vector spaces and their unitary isomorphisms.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Hermitian vector spaces and unitary isomorphisms

A hermitian vector space is a complex inner product space.  The hermitian vector spaces form a
category, a groupoid, whose morphisms are the unitary isomorphisms; those of dimension one are
the hermitian lines, also called metrized complex lines.  A hermitian line bundle over a
groupoid is a functor to this category whose values are lines, and the space of invariant
sections of such a functor is again a hermitian vector space, of dimension zero or one over a
connected groupoid.

## Main definitions

* `FiniteGauge.HermitianSpace`: the complex inner product spaces.
* `FiniteGauge.HermitianSpace.category`: the category structure whose morphisms are the linear
  isometric bijections, with the functor `forget₂ HermitianSpace (ModuleCat ℂ)` that forgets the
  inner product.
-/

universe w

namespace FiniteGauge

open CategoryTheory

/-- A hermitian vector space: a complex vector space with a positive definite hermitian inner
product, that is, a complex inner product space, of any dimension.  The hermitian vector spaces
are the objects of a category whose morphisms are the unitary isomorphisms, the linear
bijections that preserve the norm.  The hermitian lines, or metrized complex lines, are the
hermitian vector spaces of dimension one.

See more: standard textbooks
Convention: a complex inner product space of any dimension, finite or infinite, complete or not; the inner product is conjugate linear in its first argument and linear in its second. -/
structure HermitianSpace : Type (w + 1) where
  /-- The underlying type of vectors. -/
  carrier : Type w
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]

namespace HermitianSpace

instance instCoeSort : CoeSort HermitianSpace.{w} (Type w) :=
  ⟨carrier⟩

instance instNormedAddCommGroup (V : HermitianSpace.{w}) : NormedAddCommGroup V :=
  V.normedAddCommGroup

instance instInnerProductSpace (V : HermitianSpace.{w}) : InnerProductSpace ℂ V :=
  V.innerProductSpace

/-- The category of hermitian vector spaces: its morphisms are the unitary isomorphisms, the
linear bijections that preserve the norm, and composition is composition of maps.  Its objects
of dimension one, with all the morphisms between them, form the category of metrized complex
lines of Freed and Quinn. -/
instance category : Category HermitianSpace.{w} where
  Hom V W := V ≃ₗᵢ[ℂ] W
  id V := LinearIsometryEquiv.refl ℂ V
  comp f g := f.trans g

/-- A morphism of hermitian vector spaces is a map of vectors. -/
instance concreteCategory : ConcreteCategory HermitianSpace.{w} (fun V W => V ≃ₗᵢ[ℂ] W) where
  hom f := f
  ofHom f := f

/-- The linear map of vectors underlying a morphism of hermitian vector spaces. -/
abbrev Hom.toLinearMap {V W : HermitianSpace.{w}} (f : V ⟶ W) : V →ₗ[ℂ] W :=
  (ConcreteCategory.hom f).toLinearEquiv.toLinearMap

/-- The functor from the hermitian vector spaces to the complex vector spaces that forgets the
inner product. -/
instance hasForget₂ : HasForget₂ HermitianSpace.{w} (ModuleCat.{w} ℂ) where
  forget₂ :=
    { obj := fun V => ModuleCat.of ℂ V
      map := fun f => ModuleCat.ofHom (Hom.toLinearMap f) }

end HermitianSpace

end FiniteGauge
