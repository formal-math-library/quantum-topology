/-
Presemisimple 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.SimpleObject
import Canon.Lemmas.Bicategory.Presemisimple.LocallyPointed
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Presemisimple 2-categories

A linear 2-category is presemisimple when it is locally semisimple, each of its 1-morphisms has
a right adjoint and a left adjoint, each of its objects is equivalent to a direct sum of finitely
many simple objects, and the category of 1-endomorphisms of each simple object, which is monoidal
under composition, is an infusion category: a semisimple category with duals whose unit is simple.

## Main definitions

* `CategoryTheory.Bicategory.HasAdjoints`: a 1-morphism with a right adjoint and a left adjoint.
* `CategoryTheory.Bicategory.IsDirectSum`: an object that is a direct sum, in the 2-categorical
  sense, of a finite family of objects.
* `CategoryTheory.Bicategory.IsInfusionEnd`: an object whose category of 1-endomorphisms is an
  infusion category.
* `CategoryTheory.Bicategory.Presemisimple`: a presemisimple 2-category.
-/

namespace CategoryTheory.Bicategory

open Limits

universe w w' v u

section

variable {B : Type u} [Bicategory.{w', v} B]

/-- A 1-morphism `f` of a bicategory *has adjoints* when some 1-morphism is right adjoint to `f`
and some 1-morphism is left adjoint to `f`. -/
def HasAdjoints {a b : B} (f : a ⟶ b) : Prop :=
  (∃ g : b ⟶ a, Nonempty (f ⊣ g)) ∧ ∃ g : b ⟶ a, Nonempty (g ⊣ f)

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- An object `X` of a bicategory with additive categories of 1-morphisms is a *direct sum* of
the finite family of objects `Y` when there are inclusions `ι i : Y i ⟶ X` and projections
`ρ i : X ⟶ Y i` such that each composite `ρ i ∘ ι i` is isomorphic to the identity of `Y i`, the
composite `ρ j ∘ ι i` is a zero 1-morphism for `i ≠ j`, and the identity 1-morphism of `X` is a
direct sum, in the category of 1-endomorphisms of `X`, of the 1-morphisms `ι i ∘ ρ i`. -/
def IsDirectSum {n : ℕ} (Y : Fin n → B) (X : B) : Prop :=
  ∃ (ι : ∀ i, Y i ⟶ X) (ρ : ∀ i, X ⟶ Y i),
    (∀ i, Nonempty (ι i ≫ ρ i ≅ 𝟙 (Y i))) ∧
    (∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)) ∧
    ∃ c : Bicone fun i => ρ i ≫ ι i, Nonempty c.IsBilimit ∧ Nonempty (c.pt ≅ 𝟙 X)

/-- The category of 1-endomorphisms of the object `A`, which is monoidal under composition of
1-morphisms with unit the identity 1-morphism of `A`, is an *infusion category*: it is a
semisimple category, each of its objects has a right dual and a left dual, which are a right
adjoint and a left adjoint 1-morphism, and its unit is a simple object. -/
def IsInfusionEnd (A : B) : Prop :=
  IsSemisimpleCategory (A ⟶ A) ∧ (∀ f : A ⟶ A, HasAdjoints f) ∧ Simple (𝟙 A)

end

/-- A linear 2-category `B` over a field `k` is *presemisimple* when it is locally semisimple,
so that its simple objects are defined, and: every 1-morphism has a right adjoint and a left
adjoint; every object is equivalent to a direct sum of a finite family of simple objects; and for
every simple object `A` the category of 1-endomorphisms of `A` is an infusion category.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.15
See more: douglas-reutter-fusion-2-categories-4-manifolds p.14
Convention: a finite direct sum is given by inclusions and projections indexed by `Fin n`, the empty family giving the zero objects; a dual of a 1-endomorphism is an adjoint 1-morphism; any field `k` is allowed. -/
def Presemisimple (k : Type w) [Field k] (B : Type u) [Bicategory.{w', v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] : Prop :=
  ∃ h : LocallySemisimple k B,
    haveI := h.locallyPointed
    (∀ {a b : B} (f : a ⟶ b), HasAdjoints f) ∧
    (∀ X : B, ∃ (n : ℕ) (Y : Fin n → B) (S : B),
      (∀ i, IsSimpleObject k (Y i)) ∧ IsDirectSum Y S ∧ Equivalent B X S) ∧
    ∀ A : B, IsSimpleObject k A → IsInfusionEnd A

end CategoryTheory.Bicategory
