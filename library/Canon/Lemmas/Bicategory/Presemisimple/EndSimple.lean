/-
Endomorphisms of a simple object over an algebraically closed field.
-/
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Endomorphisms of a simple object over an algebraically closed field

Over an algebraically closed field `k`, a finite-dimensional `k`-algebra without zero divisors
consists of the scalars alone.  In a semisimple category the composite of two nonzero morphisms
between simple objects is nonzero, so the endomorphisms of a simple object form a ring without
zero divisors; when they are finite-dimensional over `k`, each of them is a scalar multiple of
the identity.  This applies to the identity 1-morphism of a simple object of a presemisimple
2-category.

## Main results

* `Algebra.bijective_algebraMap_of_noZeroDivisors`: the scalars of a finite-dimensional algebra
  without zero divisors over an algebraically closed field.
* `CategoryTheory.bijective_algebraMap_end_of_simple`: the endomorphisms of a simple object.
* `CategoryTheory.Bicategory.Presemisimple.bijective_algebraMap_end_id`: the 2-endomorphisms of
  the identity 1-morphism of a simple object of a presemisimple 2-category.
-/

universe w w' v u

/-- Over an algebraically closed field `k`, every element of a nontrivial finite-dimensional
`k`-algebra without zero divisors is a scalar: the map from `k` is bijective. -/
theorem Algebra.bijective_algebraMap_of_noZeroDivisors (k : Type w) [Field k] [IsAlgClosed k]
    (A : Type v) [Ring A] [Algebra k A] [Nontrivial A] [NoZeroDivisors A] [Module.Finite k A] :
    Function.Bijective (algebraMap k A) :=
  have : IsDomain A := NoZeroDivisors.to_isDomain A
  IsAlgClosed.algebraMap_bijective_of_isIntegral

namespace CategoryTheory

open Limits

/-- In a category whose objects are finite direct sums of simple objects and in which nonzero
morphisms between simple objects compose to nonzero morphisms, the endomorphism ring of a simple
object has no zero divisors. -/
theorem noZeroDivisors_end_of_simple {C : Type u} [Category.{v} C] [Preadditive C]
    [IsPresemisimple C] (X : C) [Simple X] : NoZeroDivisors (End X) :=
  ⟨fun {f g} h => by
    by_contra hc
    push Not at hc
    exact IsPresemisimple.comp_ne_zero (f := (g : X ⟶ X)) (g := (f : X ⟶ X)) hc.2 hc.1 h⟩

/-- The endomorphism ring of a simple object is nontrivial. -/
theorem nontrivial_end_of_simple {C : Type u} [Category.{v} C] [Preadditive C] (X : C)
    [Simple X] : Nontrivial (End X) :=
  ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩

/-- Schur's lemma over an algebraically closed field `k`: in a `k`-linear category whose objects
are finite direct sums of simple objects and in which nonzero morphisms between simple objects
compose to nonzero morphisms, every endomorphism of a simple object with a finite-dimensional
space of endomorphisms is a scalar multiple of the identity, for a unique scalar. -/
theorem bijective_algebraMap_end_of_simple (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsPresemisimple C] (X : C) [Simple X]
    [Module.Finite k (End X)] : Function.Bijective (algebraMap k (End X)) :=
  have := noZeroDivisors_end_of_simple X
  have := nontrivial_end_of_simple X
  Algebra.bijective_algebraMap_of_noZeroDivisors k (End X)

namespace Bicategory

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  [LocallyPointed B]

/-- In a presemisimple 2-category over an algebraically closed field `k`, every 2-endomorphism of
the identity 1-morphism of a simple object `I` is a scalar multiple of the identity 2-morphism,
for a unique scalar: the map `λ ↦ λ • 𝟙` from `k` is bijective. -/
theorem Presemisimple.bijective_algebraMap_end_id [IsAlgClosed k] (h : Presemisimple k B) {I : B}
    (hI : IsSimpleObject k I) : Function.Bijective (algebraMap k (End (𝟙 I))) :=
  have hE := h.2.2.2 I hI
  have := hE.1.toIsPresemisimple
  have := hE.2.2
  have : Module.Finite k (End (𝟙 I)) :=
    ((LocallyLinear.homFinite (k := k) I I).finiteDimensional_hom (𝟙 I) (𝟙 I) :)
  bijective_algebraMap_end_of_simple k (𝟙 I)

end Bicategory

end CategoryTheory
