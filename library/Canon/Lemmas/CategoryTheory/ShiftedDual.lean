/-
A monoidal category with duals in which no object is equal to its double dual.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# A rigid monoidal category without strict double duals

The objects are the integers, there is exactly one morphism between any two objects, and the
tensor product is addition. Every object is then a left dual of every other one. The left dual
of `n` is chosen to be `n + 1`, so the double dual of `n` is `n + 2` and never `n` itself,
although the two are isomorphic.
-/

namespace ShiftedDual

open CategoryTheory MonoidalCategory

/-- An object of the category: an integer. -/
@[ext]
structure Obj where
  /-- The integer of the object. -/
  val : ℤ

/-- Between any two objects there is exactly one morphism. -/
instance : Category Obj where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

/-- Two morphisms with the same ends are equal. -/
instance (X Y : Obj) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton Unit)

/-- The morphism between two objects. -/
def hom (X Y : Obj) : X ⟶ Y := ()

/-- The isomorphism between two objects. -/
def iso (X Y : Obj) : X ≅ Y where
  hom := hom X Y
  inv := hom Y X
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The tensor product is the addition of integers and the unit object is `0`. -/
instance : MonoidalCategory Obj where
  tensorObj X Y := ⟨X.val + Y.val⟩
  whiskerLeft _ _ _ _ := hom _ _
  whiskerRight _ _ := hom _ _
  tensorUnit := ⟨0⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The tensor product adds the integers. -/
@[simp]
theorem val_tensorObj (X Y : Obj) : (X ⊗ Y).val = X.val + Y.val := rfl

/-- The unit object is `0`. -/
@[simp]
theorem val_tensorUnit : (𝟙_ Obj).val = 0 := rfl

/-- The object `n + 1` is a left dual of `n`. -/
instance hasLeftDual (X : Obj) : HasLeftDual X where
  leftDual := ⟨X.val + 1⟩
  exact :=
    { coevaluation' := hom _ _
      evaluation' := hom _ _
      coevaluation_evaluation' := Subsingleton.elim _ _
      evaluation_coevaluation' := Subsingleton.elim _ _ }

instance : LeftRigidCategory Obj where

/-- The left dual of `n` is `n + 1`. -/
@[simp]
theorem val_leftDual (X : Obj) : (ᘁX : Obj).val = X.val + 1 := rfl

/-- No object is equal to its double dual, which is `n + 2`. -/
theorem leftDual_leftDual_ne (X : Obj) : (ᘁ(ᘁX : Obj) : Obj) ≠ X := by
  intro h
  have h' := congrArg Obj.val h
  simp only [val_leftDual] at h'
  omega

/-- Every object is isomorphic to its double dual. -/
theorem nonempty_iso_leftDual_leftDual (X : Obj) : Nonempty (X ≅ (ᘁ(ᘁX : Obj) : Obj)) :=
  ⟨iso _ _⟩

end ShiftedDual
