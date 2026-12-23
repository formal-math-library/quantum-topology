/-
Finite presemisimple 2-categories, components, squared norms of 1-morphisms and dimensions.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory
import Canon.CategoryTheory.Bicategory.Monad.Separable
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.CategoryTheory.Monoidal.Fusion.GlobalDimension
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Finite presemisimple 2-categories and their dimensions

Presemisimple 2-categories over a field are defined in
`Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory`.  This file defines the finite
ones, the components of the simple objects, the squared norm of a 1-morphism with a two-sided
adjoint, the dimension of a category of 1-morphisms and the dimension of the whole 2-category.

## Main definitions

* `CategoryTheory.Bicategory.IsFinitePresemisimple`: finite presemisimple 2-categories.
* `CategoryTheory.Bicategory.SameComponent`, `CategoryTheory.Bicategory.SimpleComponents`: the
  relation between simple objects joined by a non-zero 1-morphism, and the set of components.
* `CategoryTheory.Bicategory.squaredNorm`: the squared norm of a 1-morphism.
* `CategoryTheory.Bicategory.homDim`, `CategoryTheory.Bicategory.componentDim`,
  `CategoryTheory.Bicategory.dim`: the dimension of a category of 1-morphisms, of a component
  and of the 2-category.

## See more

* C. L. Douglas, D. J. Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*,
  Sections 1.1 and 1.2.
-/

universe w' w v u

namespace CategoryTheory.Bicategory

open Limits

section Finite

variable (k : Type w') [Field k] (C : Type u) [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]

/-- A linear 2-category `C` over a field `k` is *finite presemisimple* when it is presemisimple,
each of its categories of 1-morphisms is a finite semisimple linear category over `k`, and its
simple objects fall into finitely many classes under equivalence of objects.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.15
Convention: any field `k` is allowed; simple objects are taken in the sense of `IsSimple`, which agrees with `IsSimpleObject` over `k` in a linear 2-category; equivalence of objects means the existence of an adjoint equivalence. -/
class IsFinitePresemisimple : Prop where
  /-- The linear 2-category is presemisimple. -/
  presemisimple : Presemisimple k C
  /-- Each category of 1-morphisms is finite semisimple over `k`. -/
  isFiniteSemisimple (a b : C) : Linear.IsFiniteSemisimple k (a ⟶ b)
  /-- There are finitely many simple objects up to equivalence. -/
  finite_equivalenceClasses :
    Finite (Quot fun X Y : {X : C // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1))

end Finite

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

/-- Two simple objects `X` and `Y` lie in the same component when there is a non-zero 1-morphism
from `X` to `Y`, that is, when the category of 1-morphisms from `X` to `Y` is not a zero
category.  In a presemisimple 2-category this is an equivalence relation.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.18 -/
def SameComponent (X Y : {X : C // IsSimple X}) : Prop :=
  ∃ f : X.1 ⟶ Y.1, ¬IsZero f

variable (C) in
/-- The set `π₀ C` of components of a presemisimple 2-category `C`: the simple objects, two of
them being identified when they lie in the same component.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.18 -/
abbrev SimpleComponents : Type u := Quot (SameComponent (C := C))

variable (k : Type*) [Field k] [∀ a b : C, Linear k (a ⟶ b)]

open scoped Classical in
/-- The scalar `⟨φ⟩` of a 2-endomorphism `φ` of a 1-morphism `g`: the element `c` of `k` with
`φ = c • 𝟙 g`, when the identity 2-morphism of `g` is not zero and `φ` is a scalar multiple of
it; and `0` otherwise. -/
noncomputable def endScalar {a b : C} {g : a ⟶ b} (φ : g ⟶ g) : k :=
  if h : 𝟙 g ≠ 0 ∧ ∃ c : k, φ = c • 𝟙 g then h.2.choose else 0

/-- The squared norm of `f` computed from a right adjoint `g` of `f`, a right adjoint `h` of `g`
and a 2-isomorphism `a : f ≅ h`: the product of the scalars of the 2-endomorphism
`η_f ≫ a ▷ g ≫ ε_g` of the identity of the source of `f` and of the 2-endomorphism
`η_g ≫ g ◁ a⁻¹ ≫ ε_f` of the identity of the target of `f`. -/
noncomputable def squaredNormWith {A B : C} {f : A ⟶ B} {g : B ⟶ A} {h : A ⟶ B} (adj₁ : f ⊣ g)
    (adj₂ : g ⊣ h) (a : f ≅ h) : k :=
  endScalar k (adj₁.unit ≫ a.hom ▷ g ≫ adj₂.counit) *
    endScalar k (adj₂.unit ≫ g ◁ a.inv ≫ adj₁.counit)

open scoped Classical in
/-- The squared norm `‖f‖` of a 1-morphism `f : A ⟶ B` of a bicategory whose categories of
1-morphisms are linear over a field `k`.  A right adjoint `f*` of `f`, a right adjoint `f**` of
`f*` and a 2-isomorphism `a : f ≅ f**` give the product of two scalars, that of the
2-endomorphism `η_f ≫ a ▷ f* ≫ ε_{f*}` of `𝟙 A` and that of the 2-endomorphism
`η_{f*} ≫ f* ◁ a⁻¹ ≫ ε_f` of `𝟙 B`.  The squared norm is the element `d` of `k` such that `f*`,
`f**` and `a` exist and every choice of them gives the product `d`.  All choices give the same
product when composition with a 1-morphism is `k`-linear on 2-morphisms and every
2-endomorphism of `f` is a scalar multiple of the identity.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.19
See more: douglas-reutter-fusion-2-categories-4-manifolds p.20
Convention: the squared norm is `0` when no such `f*`, `f**` and `a` exist, or when two choices of them give different products; a 2-endomorphism that is not a scalar multiple of a non-zero identity 2-morphism has scalar `0`. -/
noncomputable def squaredNorm {A B : C} (f : A ⟶ B) : k :=
  if h : ∃ d : k, (∃ (g : B ⟶ A) (h : A ⟶ B) (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (a : f ≅ h),
      squaredNormWith k adj₁ adj₂ a = d) ∧
      ∀ (g : B ⟶ A) (h : A ⟶ B) (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (a : f ≅ h),
        squaredNormWith k adj₁ adj₂ a = d then
    h.choose
  else 0

/-- The dimension of the category of 1-morphisms from `A` to `B`: the sum of the squared norms
of its simple objects, one taken from each isomorphism class.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.20
Convention: the sum is `0` when infinitely many isomorphism classes of simple 1-morphisms have a non-zero squared norm. -/
noncomputable def homDim (A B : C) : k :=
  ∑ᶠ x : {x : Quotient (isIsomorphicSetoid (A ⟶ B)) // Simple x.out}, squaredNorm k x.1.out

open scoped Classical in
/-- The dimension of a component `c` of `C`: the element `d` of `k` such that the category of
endomorphisms of every simple object of `c` has dimension `d`, and `0` when the simple objects of
`c` do not all have a category of endomorphisms of the same dimension. -/
noncomputable def componentDim (c : SimpleComponents C) : k :=
  if h : ∃ d : k, ∀ X : {X : C // IsSimple X}, Quot.mk _ X = c → homDim k X.1 X.1 = d then
    h.choose
  else 0

variable (C) in
/-- The dimension of a presemisimple 2-category `C`: the sum over the components of `C` of
`1 / dim (End x)`, where `dim (End x)` is the dimension of the category of endomorphisms of the
simple objects `x` of the component.  In a finite presemisimple 2-category over an algebraically
closed field it is the same for all of them, as in Proposition 1.2.27 of the source.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.20
Convention: a component whose simple objects do not all have a category of endomorphisms of the same dimension, or have one of dimension `0`, contributes `0`; the sum is `0` when infinitely many components contribute. -/
noncomputable def dim : k :=
  ∑ᶠ c : SimpleComponents C, (componentDim k c)⁻¹

end CategoryTheory.Bicategory
