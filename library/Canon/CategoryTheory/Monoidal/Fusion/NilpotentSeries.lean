import Canon.CategoryTheory.Monoidal.Fusion.CentralSeries
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Nilpotent tensor categories and their nilpotency class

The upper central series of a tensor category `C` is the decreasing chain of tensor subcategories
`C = C⁽⁰⁾ ⊇ C⁽¹⁾ ⊇ C⁽²⁾ ⊇ ⋯` in which every term is the adjoint subcategory of the term before it,
the least tensor subcategory that contains `X ⊗ X*` for every simple object `X` of that term.  The
category is nilpotent when the chain reaches the trivial tensor subcategory `Vec`, whose objects are
the finite direct sums of copies of the unit object; the first index at which this happens is the
nilpotency class.

The unit object can have a non-split extension by itself when `C` is not semisimple, and then `Vec`
is not closed under extensions.  So the terms are not asked to be Serre subcategories, as they are in
`CategoryTheory.MonoidalCategory.adjointSeries`.  For a semisimple category the two chains agree.

## Main definitions

* `CategoryTheory.MonoidalCategory.IsUpperCentralNilpotent C`: some term of the upper central
  series of `C` is the trivial tensor subcategory.
* `CategoryTheory.MonoidalCategory.upperCentralNilpotencyClass C h`: the least index of such
  a term.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace Supplements.NilpotentSeries

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- The full subcategory of `C` on the objects with property `P` is a tensor subcategory: it
contains the unit object and is closed under subobjects, quotients, finite direct sums, tensor
products and duals.  It need not be closed under extensions. -/
def IsTensorSubcategory (P : ObjectProperty C) : Prop :=
  P.IsMonoidal ∧ P.IsClosedUnderSubobjects ∧ P.IsClosedUnderQuotients ∧
    P.IsClosedUnderFiniteProducts ∧ ∀ X : C, P X → P Xᘁ ∧ P (ᘁX)

/-- The adjoint subcategory `D_ad` of a tensor subcategory `D` of `C`: the least tensor subcategory
that contains `X ⊗ Xᘁ` for every simple object `X` of `D`.  An object lies in it when it lies in
every tensor subcategory with this property. -/
def adjointOf (D : ObjectProperty C) : ObjectProperty C :=
  fun Y => ∀ P : ObjectProperty C, IsTensorSubcategory P →
    (∀ X : C, Simple X → D X → P (X ⊗ Xᘁ)) → P Y

variable (C) in
/-- The term `C⁽ⁿ⁾` of the upper central series of `C`, as the property of lying in it: `C⁽⁰⁾` is `C`
itself, and `C⁽ⁿ⁺¹⁾` is the adjoint subcategory of `C⁽ⁿ⁾`. -/
def upperCentralTerm : ℕ → ObjectProperty C
  | 0 => ⊤
  | n + 1 => adjointOf (upperCentralTerm n)

end Supplements.NilpotentSeries

namespace CategoryTheory.MonoidalCategory

open Supplements.NilpotentSeries

attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- A tensor category `C` is nilpotent when its upper central series
`C = C⁽⁰⁾ ⊇ C⁽¹⁾ ⊇ C⁽²⁾ ⊇ ⋯`, in which every term is the adjoint subcategory of the term before
it, reaches the trivial tensor subcategory `Vec`: for some `n`, the objects of `C⁽ⁿ⁾` are
exactly the finite direct sums of copies of the unit object.

Convention: `C` is any abelian monoidal category with left and right duals, which covers the source's tensor categories. The source defines the adjoint subcategory for semisimple `C`; for other `C` the terms here need not be closed under extensions, so that Remark 4.14.15 holds.

See more: egno-tensor-categories p.102
See more: egno-tensor-categories p.102 -/
def IsUpperCentralNilpotent : Prop :=
  ∃ n : ℕ, ∀ X : C, upperCentralTerm C n X ↔ ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C)

open Classical in
/-- The nilpotency class of a nilpotent tensor category `C`: the least `n` for which the term
`C⁽ⁿ⁾` of the upper central series of `C` is the trivial tensor subcategory `Vec`, that is,
for which the objects of `C⁽ⁿ⁾` are exactly the finite direct sums of copies of the unit object.

Convention: `C` is any abelian monoidal category with left and right duals, which covers the source's tensor categories. The source defines the adjoint subcategory for semisimple `C`; for other `C` the terms here need not be closed under extensions, so that Remark 4.14.15 holds.

See more: egno-tensor-categories p.102 -/
noncomputable def upperCentralNilpotencyClass (h : IsUpperCentralNilpotent C) : ℕ :=
  Nat.find h

end CategoryTheory.MonoidalCategory
