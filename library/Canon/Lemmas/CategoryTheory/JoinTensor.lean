/-
The two-element ordered set with join as a symmetric monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-!
# A thin symmetric monoidal category in which lax is weaker than strong

The category has the objects `false` and `true`, one morphism from the first to the second, the
join as tensor product and `false` as unit. The object `true` is a monoid which is not isomorphic
to the unit.

## Main definitions

* `JoinTensor`: the objects.
-/

open CategoryTheory

/-- An object of the two-element category with join as tensor product. -/
@[ext]
structure JoinTensor where
  /-- The truth value. -/
  val : Bool

namespace JoinTensor

/-- The order of the truth values. -/
instance : Preorder JoinTensor := Preorder.lift JoinTensor.val

/-- Between two objects there is at most one morphism. -/
theorem hom_ext {X Y : JoinTensor} (f g : X ⟶ Y) : f = g := Subsingleton.elim f g

/-- Join as tensor product. -/
instance tensorStruct : MonoidalCategoryStruct JoinTensor where
  tensorObj X Y := ⟨X.val || Y.val⟩
  whiskerLeft X Y₁ Y₂ f := homOfLE (by
    have h := leOfHom f
    rcases X with ⟨_ | _⟩ <;> rcases Y₁ with ⟨_ | _⟩ <;> rcases Y₂ with ⟨_ | _⟩ <;>
      revert h <;> decide)
  whiskerRight {X₁ X₂} f Y := homOfLE (by
    have h := leOfHom f
    rcases X₁ with ⟨_ | _⟩ <;> rcases X₂ with ⟨_ | _⟩ <;> rcases Y with ⟨_ | _⟩ <;>
      revert h <;> decide)
  tensorUnit := ⟨false⟩
  associator X Y Z := eqToIso (JoinTensor.ext (Bool.or_assoc X.val Y.val Z.val))
  leftUnitor X := eqToIso (JoinTensor.ext (Bool.false_or X.val))
  rightUnitor X := eqToIso (JoinTensor.ext (Bool.or_false X.val))

/-- The monoidal category. -/
instance monoidalCategory : MonoidalCategory JoinTensor := MonoidalCategory.ofTensorHom
  (id_tensorHom_id := fun _ _ => hom_ext _ _)
  (id_tensorHom := fun _ _ _ _ => hom_ext _ _)
  (tensorHom_id := fun _ _ => hom_ext _ _)
  (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext _ _)
  (associator_naturality := fun _ _ _ => hom_ext _ _)
  (leftUnitor_naturality := fun _ => hom_ext _ _)
  (rightUnitor_naturality := fun _ => hom_ext _ _)
  (pentagon := fun _ _ _ _ => hom_ext _ _)
  (triangle := fun _ _ => hom_ext _ _)

/-- The symmetry. -/
instance symmetricCategory : SymmetricCategory JoinTensor where
  braiding X Y := eqToIso (JoinTensor.ext (Bool.or_comm X.val Y.val))
  braiding_naturality_right _ _ _ _ := hom_ext _ _
  braiding_naturality_left _ _ := hom_ext _ _
  hexagon_forward _ _ _ := hom_ext _ _
  hexagon_reverse _ _ _ := hom_ext _ _
  symmetry _ _ := hom_ext _ _

end JoinTensor
