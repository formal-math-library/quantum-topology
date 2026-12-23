import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Order.Category.Preord

/-!
# The bicategory of natural numbers

A bicategory with one object whose 1-morphisms are the natural numbers, composed by addition,
and whose 2-morphisms are the inequalities between them, with the pseudofunctors that multiply
every 1-morphism by a fixed number. It is small enough for the transformations between these
pseudofunctors to be listed by hand.
-/

namespace CategoryTheory

open Bicategory

/-- The bicategory with one object whose 1-morphisms are the natural numbers, composed by
addition with identity `0`, and in which there is a 2-morphism `m ⟶ n` exactly when `m ≤ n`. -/
def NatBicat : Type := Unit

/-- The bicategory structure on `NatBicat`: the 1-morphisms are the natural numbers, composed by
addition, and the 2-morphisms are the inequalities `m ≤ n`. -/
instance : Bicategory NatBicat where
  Hom _ _ := ℕ
  id _ := (0 : ℕ)
  comp m n := (m + n : ℕ)
  homCategory _ _ := Preorder.smallCategory ℕ
  whiskerLeft m _ _ η := @homOfLE ℕ _ _ _ (Nat.add_le_add_left (@leOfHom ℕ _ _ _ η) m)
  whiskerRight η m := @homOfLE ℕ _ _ _ (Nat.add_le_add_right (@leOfHom ℕ _ _ _ η) m)
  associator m n k := eqToIso (Nat.add_assoc m n k)
  leftUnitor m := eqToIso (Nat.zero_add m)
  rightUnitor m := eqToIso (Nat.add_zero m)
  whiskerLeft_id := by intros; exact Subsingleton.elim _ _
  whiskerLeft_comp := by intros; exact Subsingleton.elim _ _
  id_whiskerLeft := by intros; exact Subsingleton.elim _ _
  comp_whiskerLeft := by intros; exact Subsingleton.elim _ _
  id_whiskerRight := by intros; exact Subsingleton.elim _ _
  comp_whiskerRight := by intros; exact Subsingleton.elim _ _
  whiskerRight_id := by intros; exact Subsingleton.elim _ _
  whiskerRight_comp := by intros; exact Subsingleton.elim _ _
  whisker_assoc := by intros; exact Subsingleton.elim _ _
  whisker_exchange := by intros; exact Subsingleton.elim _ _
  pentagon := by intros; exact Subsingleton.elim _ _
  triangle := by intros; exact Subsingleton.elim _ _

/-- The pseudofunctor of `NatBicat` that multiplies every 1-morphism by `k`. -/
def NatBicat.mulLeft (k : ℕ) : Pseudofunctor NatBicat NatBicat where
  obj a := a
  map m := (k * (m : ℕ) : ℕ)
  map₂ η := @homOfLE ℕ _ _ _ (Nat.mul_le_mul_left k (@leOfHom ℕ _ _ _ η))
  mapId _ := eqToIso (Nat.mul_zero k)
  mapComp m n := eqToIso (Nat.mul_add k m n)
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

end CategoryTheory
