import Mathlib.Algebra.Group.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The discrete monoidal category of a group

The elements of a group `G` are the objects of a category in which there is a morphism `g ⟶ h`
exactly when `g = h`, and then only one. Multiplication makes it a strict monoidal category, with
right duals: the dual of `g` is `g⁻¹`. For a group that is not commutative the products `g ⊗ h`
and `h ⊗ g` differ, and there is no morphism between them: this makes the category a test object
for the order of the factors of a tensor product.

## Main definitions

* `DiscreteGroupCat`: the elements of a group as objects.
* Instances: the category, its monoidal structure and its right duals.
-/

universe u

open CategoryTheory MonoidalCategory

/-- The elements of a group `G`, as the objects of the category in which there is one morphism
`g ⟶ h` when `g = h` and none otherwise. -/
structure DiscreteGroupCat (G : Type u) where
  /-- The element. -/
  val : G

namespace DiscreteGroupCat

section Category

variable {G : Type u}

/-- The category on the elements of `G` with one morphism `g ⟶ h` when `g = h` and none otherwise.
-/
instance : Category.{0} (DiscreteGroupCat G) where
  Hom a b := PLift (a.val = b.val)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- Between two objects of the discrete category of a group there is at most one morphism. -/
instance (a b : DiscreteGroupCat G) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a.val = b.val)))

/-- A morphism of the discrete category of a group from an equality. -/
def homOfEq {a b : DiscreteGroupCat G} (h : a.val = b.val) : a ⟶ b :=
  ⟨h⟩

/-- There is a morphism `a ⟶ b` only when `a = b`. -/
theorem eq_of_hom {a b : DiscreteGroupCat G} (f : a ⟶ b) : a.val = b.val :=
  f.down

/-- There is a morphism `a ⟶ b` exactly when `a = b`. -/
theorem nonempty_hom_iff (a b : DiscreteGroupCat G) : Nonempty (a ⟶ b) ↔ a.val = b.val :=
  ⟨fun ⟨f⟩ => eq_of_hom f, fun h => ⟨homOfEq h⟩⟩

end Category

variable {G : Type u} [Group G]

/-- The discrete category of a group is monoidal: the tensor product of two objects is their product
in the group, and the unit object is the unit. -/
instance : MonoidalCategory (DiscreteGroupCat G) where
  tensorObj a b := ⟨a.val * b.val⟩
  tensorUnit := ⟨1⟩
  whiskerLeft a _ _ f := homOfEq (congrArg (a.val * ·) (eq_of_hom f))
  whiskerRight f c := homOfEq (congrArg (· * c.val) (eq_of_hom f))
  tensorHom f g := homOfEq (congrArg₂ (· * ·) (eq_of_hom f) (eq_of_hom g))
  associator a b c :=
    { hom := homOfEq (mul_assoc a.val b.val c.val)
      inv := homOfEq (mul_assoc a.val b.val c.val).symm
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  leftUnitor a :=
    { hom := homOfEq (one_mul a.val)
      inv := homOfEq (one_mul a.val).symm
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  rightUnitor a :=
    { hom := homOfEq (mul_one a.val)
      inv := homOfEq (mul_one a.val).symm
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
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

/-- The tensor product of the discrete category of a group is the product. -/
theorem tensorObj_val (a b : DiscreteGroupCat G) : (a ⊗ b).val = a.val * b.val :=
  rfl

/-- The unit object of the discrete category of a group is the unit. -/
theorem tensorUnit_val : (𝟙_ (DiscreteGroupCat G)).val = 1 :=
  rfl

/-- The discrete category of a group is right rigid: the right dual of an element is its inverse. -/
instance : RightRigidCategory (DiscreteGroupCat G) where
  rightDual a :=
    { rightDual := ⟨a.val⁻¹⟩
      exact :=
        { coevaluation' := homOfEq (mul_inv_cancel a.val).symm
          evaluation' := homOfEq (inv_mul_cancel a.val)
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The right dual of `a` in the discrete category of a group is `a⁻¹`. -/
theorem rightDual_val (a : DiscreteGroupCat G) : (aᘁ).val = a.val⁻¹ :=
  rfl

end DiscreteGroupCat
