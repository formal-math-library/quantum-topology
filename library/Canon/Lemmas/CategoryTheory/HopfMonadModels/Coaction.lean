/-
The monad of `- × S` on the opposite of types.
-/
import Mathlib.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# The monad of `- × S` on the opposite of types

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

universe v u

open MonoidalCategory

section Coaction

open Opposite

/-- Maps in the opposite of types are equal when they agree on elements. -/
theorem op_ext {X Y : (Type)ᵒᵖ} {f g : X ⟶ Y} (h : ∀ p : Y.unop, f.unop p = g.unop p) : f = g :=
  Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ h)

variable (S : Type) [Monoid S]

/-- The monad on the opposite of types that is the comonad `- × S` on types. -/
def coactionMonad : Monad (Type)ᵒᵖ where
  obj X := op (X.unop × S)
  map f := (↾fun p : _ × S => (f.unop p.1, p.2)).op
  η := { app := fun X => (↾fun p : X.unop × S => p.1).op }
  μ := { app := fun X => (↾fun p : X.unop × S => (p, p.2)).op }
  assoc X := rfl
  left_unit X := rfl
  right_unit X := rfl

/-- The comultiplication of `- × S` by the product of `S`, and the counit by its unit. -/
instance coactionOplax : (coactionMonad S).toFunctor.OplaxMonoidal where
  η := (↾fun x : PUnit => (x, (1 : S))).op
  δ X Y := (↾fun p : (X.unop × S) × (Y.unop × S) => ((p.1.1, p.2.1), p.1.2 * p.2.2)).op
  δ_natural_left f X' := rfl
  δ_natural_right X' f := rfl
  oplax_associativity X Y Z := op_ext (fun p =>
    Prod.ext rfl (mul_assoc _ _ _))
  oplax_left_unitality X := op_ext (fun p =>
    Prod.ext rfl (one_mul _).symm)
  oplax_right_unitality X := op_ext (fun p =>
    Prod.ext rfl (mul_one _).symm)

/-- The endomorphism of the monad of `- × S` given by a map `φ : S → S`. -/
def coactionHom (φ : S → S) : coactionMonad S ⟶ coactionMonad S where
  app X := (↾fun p : X.unop × S => (p.1, φ p.2)).op

/-- The module of `- × S` given by a grading `f` of a set by `S`. -/
def gradedModule {X : Type} (f : X → S) : (coactionMonad S).Algebra where
  A := op X
  a := (↾fun x : X => (x, f x)).op
  unit := rfl
  assoc := rfl

/-- The family forgetting the group elements. -/
def coactionR (G : Type) [Group G] (X Y : (Type)ᵒᵖ) :
    X ⊗ Y ⟶ (coactionMonad G).obj Y ⊗ (coactionMonad G).obj X :=
  (↾fun p : (Y.unop × G) × (X.unop × G) => (p.2.1, p.1.1)).op

end Coaction

end CategoryTheory.Monad.HopfMonadSanity
