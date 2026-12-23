/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Pivotal

/-!
# The 2-spherical traces of a pivotal 2-category

In a pivotal 2-category every object `A` has a chosen dual `A#` and a fold `e_A : A □ A# ⟶ I` onto
the unit object. A 2-endomorphism `α` of a 1-morphism `f : A ⟶ X` is closed up to a
2-endomorphism of the identity 1-morphism of `I` in two ways: the dual `X#` of the target is put
on the right of `α` and the result is closed by the fold of `X`, or it is put on the left and the
result is closed by the fold of `X#`. In both cases the closing is a right planar trace.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalPivotal.fold V A`: the fold `e_A : A □ A# ⟶ I`.
* `CategoryTheory.Bicategory.MonoidalPivotal.foldDual V A`: the fold `e_{A#} : A# □ A ⟶ I` of
  the dual object.
* `CategoryTheory.Bicategory.MonoidalPivotal.backTrace V α`: the back 2-spherical trace
  `tr_R[e_X ∘ (α □ X#)]`.
* `CategoryTheory.Bicategory.MonoidalPivotal.frontTrace V α`: the front 2-spherical trace
  `tr_R[e_{X#} ∘ (X# □ α)]`.
* `CategoryTheory.Bicategory.MonoidalPivotal.IsSpherical V`: the two traces agree on the
  2-endomorphisms of identity 1-morphisms.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalPivotal

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : MonoidalBicategory B}
  {hG : IsGrayMonoid M.toTensorAssociator M.pentagonator M.twoUnitors}
  (V : MonoidalPivotal B M hG)

/-- The fold `e_A : A □ A# ⟶ I` of an object `A` of a pivotal 2-category: the evaluation of the
chosen dual pair of `A`, whose left object is `A` and whose right object is the dual `A#`. -/
def fold (A : B) : M.tensorObj A (V.pair A).right ⟶ M.tensorUnit.unit :=
  eqToHom (congrArg (M.tensorObj · (V.pair A).right) (V.pair_left A).symm) ≫ (V.pair A).ev

/-- The fold `e_{A#} : A# □ A ⟶ I` of the dual of an object `A` of a pivotal 2-category: the
evaluation of the chosen dual pair of `A#`, whose left object is `A#` and whose right object
`A##` is `A`. -/
def foldDual (A : B) : M.tensorObj (V.pair A).right A ⟶ M.tensorUnit.unit :=
  eqToHom (congrArg₂ M.tensorObj (V.pair_left (V.pair A).right).symm
    (V.pair_right_right A).symm) ≫ (V.pair (V.pair A).right).ev

variable {A X : B} {f : A ⟶ X}

/-- The *back 2-spherical trace* `Tr_B(α)` of a 2-endomorphism `α` of a 1-morphism `f : A ⟶ X` of
a pivotal 2-category, a 2-endomorphism of the identity 1-morphism of the unit object `I`. Tensoring
`α` on the right with the dual `X#` of the target and composing with the fold `e_X : X □ X# ⟶ I`
gives a 2-endomorphism `e_X ∘ (α □ X#)` of the 1-morphism `e_X ∘ (f □ X#) : A □ X# ⟶ I`, and
`Tr_B(α)` is its right planar trace `tr_R[e_X ∘ (α □ X#)]`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.54
Convention: defined by the right planar trace; agreement with the left one is not assumed. -/
def backTrace (α : f ⟶ f) : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit :=
  V.rightTrace (M.tensor.map₂ (f := f ×ₘ 𝟙 (V.pair X).right) (g := f ×ₘ 𝟙 (V.pair X).right)
    (α ×ₘ 𝟙 (𝟙 (V.pair X).right)) ▷ V.fold X)

/-- The *front 2-spherical trace* `Tr_F(α)` of a 2-endomorphism `α` of a 1-morphism `f : A ⟶ X`
of a pivotal 2-category, a 2-endomorphism of the identity 1-morphism of the unit object `I`.
Tensoring `α` on the left with the dual `X#` of the target and composing with the fold
`e_{X#} : X# □ X ⟶ I` of that dual gives a 2-endomorphism `e_{X#} ∘ (X# □ α)` of the 1-morphism
`e_{X#} ∘ (X# □ f) : X# □ A ⟶ I`, and `Tr_F(α)` is its right planar trace
`tr_R[e_{X#} ∘ (X# □ α)]`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.55
Convention: defined by the right planar trace; agreement with the left one is not assumed. -/
def frontTrace (α : f ⟶ f) : 𝟙 M.tensorUnit.unit ⟶ 𝟙 M.tensorUnit.unit :=
  V.rightTrace (M.tensor.map₂ (f := 𝟙 (V.pair X).right ×ₘ f) (g := 𝟙 (V.pair X).right ×ₘ f)
    (𝟙 (𝟙 (V.pair X).right) ×ₘ α) ▷ V.foldDual X)

/-- A pivotal 2-category is *spherical* if the front and the back 2-spherical trace agree on
every 2-endomorphism of the identity 1-morphism of every object: `Tr_F(α) = Tr_B(α)` for all
`α : 𝟙 A ⟹ 𝟙 A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.55
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7 -/
def IsSpherical : Prop :=
  ∀ (A : B) (α : 𝟙 A ⟶ 𝟙 A), V.frontTrace α = V.backTrace α

end CategoryTheory.Bicategory.MonoidalPivotal
