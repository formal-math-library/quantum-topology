import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.Lemmas.Monoidal.TypesMonObj

/-!
# Monoid actions as module objects of the category of types

A type `X` with a left action of a monoid `A` is a left `A`-object of the cartesian monoidal
category of types, for the monoid object `typeMonObj A`: the action map is `(a, x) ↦ a • x`. A
type `Y` with a right action of `A`, given as an action of the opposite monoid `Aᵐᵒᵖ`, is a
right `A`-object: the action map is `(y, a) ↦ op a • y`. This file names the two structures and
evaluates their action maps, for use in examples.
-/

namespace CategoryTheory

universe u

open MonoidalCategory MonObj TypeCat

attribute [local instance] typeMonObj

/-- The left `A`-object structure, in the cartesian monoidal category of types, of a type with
a left action of the monoid `A`: the action map is `(a, x) ↦ a • x`. -/
@[instance_reducible]
noncomputable def typeModObj (A X : Type u) [Monoid A] [MulAction A X] : ModObj A X where
  smul := ↾fun p => p.1 • p.2
  one_smul := by ext ⟨_, x⟩; exact one_smul A x
  mul_smul := by ext ⟨⟨a, b⟩, x⟩; exact mul_smul a b x

/-- The right `A`-object structure, in the cartesian monoidal category of types, of a type with
a right action of the monoid `A`, that is, an action of `Aᵐᵒᵖ`: the action map is
`(y, a) ↦ op a • y`. -/
@[instance_reducible]
noncomputable def typeRightModObj (A Y : Type u) [Monoid A] [MulAction Aᵐᵒᵖ Y] :
    RightModObj A Y where
  smul := ↾fun p => MulOpposite.op p.2 • p.1
  smul_one := by ext ⟨y, _⟩; exact one_smul Aᵐᵒᵖ y
  smul_mul := by ext ⟨y, a, b⟩; exact mul_smul (MulOpposite.op b) (MulOpposite.op a) y

/-- The action map of the left `A`-object of a left action is `(a, x) ↦ a • x`. -/
theorem typeModObj_smul_apply (A X : Type u) [Monoid A] [MulAction A X] (a : A) (x : X) :
    (typeModObj A X).smul (a, x) = a • x :=
  rfl

/-- The action map of the right `A`-object of a right action is `(y, a) ↦ op a • y`. -/
theorem typeRightModObj_smul_apply (A Y : Type u) [Monoid A] [MulAction Aᵐᵒᵖ Y] (y : Y) (a : A) :
    (typeRightModObj A Y).smul (y, a) = MulOpposite.op a • y :=
  rfl

end CategoryTheory
