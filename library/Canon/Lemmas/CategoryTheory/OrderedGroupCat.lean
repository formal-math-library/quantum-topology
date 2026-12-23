import Mathlib.Algebra.Order.Group.Defs
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The monoidal category of an ordered abelian group

The elements of an ordered abelian group `G` are the objects of a category in which there is a
morphism `a ⟶ b` exactly when `a ≤ b`, and then only one. Addition makes it a strict monoidal
category, with right duals: the dual of `a` is `-a`. There is a morphism in one direction and
none back between distinct comparable elements, which makes it a convenient test object.

## Main definitions

* `OrderedGroupCat`: the elements of an ordered abelian group as objects.
* Instances: the category, its monoidal structure and its right duals.
-/

universe u

open CategoryTheory MonoidalCategory

/-- The elements of an ordered abelian group `G`, as the objects of the category in which there
is one morphism `a ⟶ b` when `a ≤ b` and none otherwise. -/
structure OrderedGroupCat (G : Type u) where
  /-- The element. -/
  val : G

namespace OrderedGroupCat

section Category

variable {G : Type u} [PartialOrder G]

instance : Category.{0} (OrderedGroupCat G) where
  Hom a b := PLift (a.val ≤ b.val)
  id a := ⟨le_refl a.val⟩
  comp f g := ⟨le_trans f.down g.down⟩

instance (a b : OrderedGroupCat G) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton (PLift (a.val ≤ b.val)))

/-- A morphism of the category of an ordered abelian group from an inequality. -/
def homOfLE {a b : OrderedGroupCat G} (h : a.val ≤ b.val) : a ⟶ b :=
  ⟨h⟩

/-- There is a morphism `a ⟶ b` only when `a ≤ b`. -/
theorem le_of_hom {a b : OrderedGroupCat G} (f : a ⟶ b) : a.val ≤ b.val :=
  f.down

end Category

variable {G : Type u} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

instance : MonoidalCategory (OrderedGroupCat G) where
  tensorObj a b := ⟨a.val + b.val⟩
  tensorUnit := ⟨0⟩
  whiskerLeft a _ _ f := homOfLE (add_le_add_right (le_of_hom f) a.val)
  whiskerRight f c := homOfLE (add_le_add_left (le_of_hom f) c.val)
  tensorHom f g := homOfLE (add_le_add (le_of_hom f) (le_of_hom g))
  associator a b c :=
    { hom := homOfLE (le_of_eq (add_assoc a.val b.val c.val))
      inv := homOfLE (le_of_eq (add_assoc a.val b.val c.val).symm)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  leftUnitor a :=
    { hom := homOfLE (le_of_eq (zero_add a.val))
      inv := homOfLE (le_of_eq (zero_add a.val).symm)
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }
  rightUnitor a :=
    { hom := homOfLE (le_of_eq (add_zero a.val))
      inv := homOfLE (le_of_eq (add_zero a.val).symm)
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

/-- The tensor product of the category of an ordered abelian group is the sum. -/
theorem tensorObj_val (a b : OrderedGroupCat G) : (a ⊗ b).val = a.val + b.val :=
  rfl

/-- The unit object of the category of an ordered abelian group is zero. -/
theorem tensorUnit_val : (𝟙_ (OrderedGroupCat G)).val = 0 :=
  rfl

instance : RightRigidCategory (OrderedGroupCat G) where
  rightDual a :=
    { rightDual := ⟨-a.val⟩
      exact :=
        { coevaluation' := homOfLE (le_of_eq (add_neg_cancel a.val).symm)
          evaluation' := homOfLE (le_of_eq (neg_add_cancel a.val))
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ } }

/-- The right dual of `a` in the category of an ordered abelian group is `-a`. -/
theorem rightDual_val (a : OrderedGroupCat G) : (aᘁ).val = -a.val :=
  rfl

end OrderedGroupCat
