/-
Tests for the bifunctor of which the coends of a centralizer are taken.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.ConjBifunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for the bifunctor `(X, Y) ↦ ∨X ⊗ V ⊗ Y`

* Its values, and the evaluations are a cowedge of it at the unit object.
* It is not constant in the first argument: in a category with one object a morphism acts
  through its transpose, which is the morphism itself.
* In a discrete group it is conjugation.
-/

noncomputable section

namespace CategoryTheory.ConjBifunctorSanity

open MonoidalCategory Opposite

universe v u

section Bifunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The value of the bifunctor at `(X, Y)` is `(∨X ⊗ V) ⊗ Y`, with the dual on the first
argument. -/
theorem conjBifunctor_value (V X Y : C) :
    ((conjBifunctor V).obj (op X)).obj Y = ((Xᘁ : C) ⊗ V) ⊗ Y :=
  rfl

/-- The evaluations are dinatural: they form a cowedge of the bifunctor at the unit object. -/
theorem evaluation_dinatural {X Y : C} (f : X ⟶ Y) :
    ((conjBifunctor (𝟙_ C)).map f.op).app X ≫ (ρ_ (Xᘁ : C)).hom ▷ X ≫ ε_ X (Xᘁ : C) =
      ((conjBifunctor (𝟙_ C)).obj (op Y)).map f ≫ (ρ_ (Yᘁ : C)).hom ▷ Y ≫ ε_ Y (Yᘁ : C) := by
  dsimp
  rw [← comp_whiskerRight_assoc, rightUnitor_naturality, comp_whiskerRight, Category.assoc,
    whisker_exchange_assoc, rightAdjointMate_comp_evaluation]

/-- A morphism in the first argument acts through its transpose. -/
theorem conjBifunctor_map_app (V Y : C) {X X' : C} (f : X ⟶ X') :
    ((conjBifunctor V).map f.op).app Y = (fᘁ ▷ V) ▷ Y :=
  rfl

end Bifunctor

section OneObject

/-- A category with one object `pt`. -/
structure Pt : Type where

/-- The object. -/
abbrev Pt.pt : Pt := ⟨⟩

/-- The endomorphisms of `pt` are the integers modulo two under addition. -/
instance ptCategory : Category Pt where
  Hom _ _ := ZMod 2
  id _ := (0 : ZMod 2)
  comp {_ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  id_comp f := zero_add (M := ZMod 2) f
  comp_id f := add_zero (M := ZMod 2) f
  assoc f g h := add_assoc (G := ZMod 2) f g h

/-- Morphisms can be compared. -/
instance (X Y : Pt) : DecidableEq (X ⟶ Y) := inferInstanceAs (DecidableEq (ZMod 2))

/-- There are two morphisms. -/
instance (X Y : Pt) : Fintype (X ⟶ Y) := inferInstanceAs (Fintype (ZMod 2))

/-- The tensor product of morphisms is the sum. -/
instance ptMonoidal : MonoidalCategory Pt where
  tensorObj _ _ := Pt.pt
  whiskerLeft _ _ _ (f : ZMod 2) := f
  whiskerRight {_ _} (f : ZMod 2) _ := f
  tensorHom {_ _ _ _} (f : ZMod 2) (g : ZMod 2) := (f + g : ZMod 2)
  tensorUnit := Pt.pt
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def f g := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := add_add_add_comm (G := ZMod 2) f₁ f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    revert f₁ f₂ f₃
    cases X₁; cases X₂; cases X₃; cases Y₁; cases Y₂; cases Y₃
    decide
  leftUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  rightUnitor_naturality {X Y} f := by revert f; cases X; cases Y; decide
  pentagon W X Y Z := by cases W; cases X; cases Y; cases Z; decide
  triangle X Y := by cases X; cases Y; decide

/-- The only object is its own dual, with zero evaluation and coevaluation. -/
instance ptRigid : RightRigidCategory Pt where
  rightDual X :=
    { rightDual := Pt.pt
      exact :=
        { coevaluation' := (0 : ZMod 2)
          evaluation' := (0 : ZMod 2)
          coevaluation_evaluation' := by cases X; decide
          evaluation_coevaluation' := by cases X; decide } }

/-- The transpose of the non-identity morphism acts as that morphism: the bifunctor is not
constant in the first argument. -/
theorem pt_conjBifunctor_map :
    ((conjBifunctor Pt.pt).map (Quiver.Hom.op (X := Pt.pt) (Y := Pt.pt) (1 : ZMod 2))).app Pt.pt =
      (1 : ZMod 2) := by
  decide

end OneObject

section DiscreteGroup

/-- The permutations of three letters, as a discrete monoidal category. -/
abbrev S3 : Type := Discrete (Equiv.Perm (Fin 3))

/-- The dual is the inverse. -/
@[instance_reducible]
def permRigid : RightRigidCategory S3 where
  rightDual a :=
    { rightDual := Discrete.mk a.as⁻¹
      exact :=
        { coevaluation' := Discrete.eqToHom (mul_inv_cancel a.as).symm
          evaluation' := Discrete.eqToHom (inv_mul_cancel a.as) } }

attribute [local instance] permRigid

/-- The bifunctor at `(a, a)` is conjugation by the inverse of `a`. -/
theorem conjBifunctor_perm (v a : Equiv.Perm (Fin 3)) :
    (((conjBifunctor (Discrete.mk v : S3)).obj (op (Discrete.mk a))).obj (Discrete.mk a)).as =
      a⁻¹ * v * a :=
  rfl

end DiscreteGroup

end CategoryTheory.ConjBifunctorSanity

end
