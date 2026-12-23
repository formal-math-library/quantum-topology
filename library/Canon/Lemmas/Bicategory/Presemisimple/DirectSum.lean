/-
Direct sums of 1-morphisms of a linear 2-category are preserved by composition.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic

/-!
# Direct sums of 1-morphisms and composition

The direct sum of a finite family of objects of a preadditive category is given by a bicone with
`CategoryTheory.Limits.Bicone.IsBilimit`.  This file records the direct sums of the empty family
and of a family of one object, the transfer of a direct sum to an isomorphic family, and the fact
that in a linear 2-category composition with 1-morphisms on both sides carries a direct sum of
1-morphisms to a direct sum.

## Main results

* `CategoryTheory.isZero_pt_of_isBilimit_of_isEmpty`: the empty direct sum is a zero object.
* `CategoryTheory.nonempty_iso_pt_of_isBilimit_of_unique`: a direct sum of one object is
  isomorphic to it.
* `CategoryTheory.exists_bicone_of_iso`: a direct sum of a family is a direct sum of any
  isomorphic family.
* `CategoryTheory.Bicategory.exists_bicone_comp_comp`: if `t` is a direct sum of the
  1-morphisms `F j`, then `e ≫ t ≫ g` is a direct sum of the 1-morphisms `e ≫ F j ≫ g`.
-/

namespace CategoryTheory

open Limits

universe w w' v u

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The direct sum of the empty family of objects of a preadditive category is a zero object. -/
theorem isZero_pt_of_isBilimit_of_isEmpty {J : Type*} [Fintype J] [IsEmpty J] {f : J → C}
    {c : Bicone f} (hc : c.IsBilimit) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hc, Finset.univ_eq_empty, Finset.sum_empty]

/-- The direct sum of a family of one object of a preadditive category is isomorphic to that
object. -/
theorem nonempty_iso_pt_of_isBilimit_of_unique {J : Type*} [Fintype J] [Unique J] {f : J → C}
    {c : Bicone f} (hc : c.IsBilimit) : Nonempty (c.pt ≅ f default) :=
  ⟨{  hom := c.π default
      inv := c.ι default
      hom_inv_id := by rw [← IsBilimit.total hc, Fintype.sum_unique]
      inv_hom_id := by rw [c.ι_π, dif_pos rfl, eqToHom_refl] }⟩

/-- A direct sum of a finite family of objects of a preadditive category is also a direct sum of
any family isomorphic to it object by object. -/
theorem exists_bicone_of_iso {J : Type*} [Fintype J] {F G : J → C} (φ : ∀ j, F j ≅ G j)
    {c : Bicone F} (hc : c.IsBilimit) : ∃ c' : Bicone G, Nonempty c'.IsBilimit ∧ c'.pt = c.pt := by
  classical
  let c' : Bicone G :=
    { pt := c.pt
      π := fun j => c.π j ≫ (φ j).hom
      ι := fun j => (φ j).inv ≫ c.ι j
      ι_π := fun j j' => by
        by_cases h : j = j'
        · subst h
          simp
        · simp [bicone_ι_π_ne_assoc c h, h] }
  refine ⟨c', ⟨isBilimitOfTotal c' ?_⟩, rfl⟩
  simp only [c', Category.assoc, Iso.hom_inv_id_assoc]
  exact IsBilimit.total hc

end Preadditive

namespace Bicategory

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

include k

/-- In a linear 2-category, whiskering a zero 2-morphism on the left gives zero. -/
theorem LocallyLinear.whiskerLeft_zero {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)
  rwa [zero_smul, zero_smul] at this

/-- In a linear 2-category, whiskering a zero 2-morphism on the right gives zero. -/
theorem LocallyLinear.zero_whiskerRight {a b c : B} (f g : a ⟶ b) (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  have := LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ g) h
  rwa [zero_smul, zero_smul] at this

/-- In a linear 2-category, whiskering on the left commutes with finite sums of 2-morphisms. -/
theorem LocallyLinear.whiskerLeft_sum {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {J : Type*}
    (s : Finset J) (η : J → (g ⟶ h)) : f ◁ (∑ j ∈ s, η j) = ∑ j ∈ s, f ◁ η j :=
  map_sum (AddMonoidHom.mk' (fun θ : g ⟶ h => f ◁ θ)
    (LocallyLinear.whiskerLeft_add (k := k) f)) η s

/-- In a linear 2-category, whiskering on the right commutes with finite sums of 2-morphisms. -/
theorem LocallyLinear.sum_whiskerRight {a b c : B} {f g : a ⟶ b} {J : Type*} (s : Finset J)
    (η : J → (f ⟶ g)) (h : b ⟶ c) : (∑ j ∈ s, η j) ▷ h = ∑ j ∈ s, η j ▷ h :=
  map_sum (AddMonoidHom.mk' (fun θ : f ⟶ g => θ ▷ h)
    (fun θ θ' => LocallyLinear.add_whiskerRight (k := k) θ θ' h)) η s

/-- In a linear 2-category, composition with a 1-morphism `e` before and a 1-morphism `g` after
carries a direct sum of a finite family of 1-morphisms `F j` to a direct sum of the 1-morphisms
`e ≫ F j ≫ g`. -/
theorem exists_bicone_comp_comp {J : Type*} [Fintype J] {a b c d : B} (e : a ⟶ b) (g : c ⟶ d)
    {F : J → (b ⟶ c)} {t : Bicone F} (ht : t.IsBilimit) :
    ∃ t' : Bicone fun j => e ≫ F j ≫ g, Nonempty t'.IsBilimit ∧ t'.pt = e ≫ t.pt ≫ g := by
  classical
  let t' : Bicone fun j => e ≫ F j ≫ g :=
    { pt := e ≫ t.pt ≫ g
      π := fun j => e ◁ t.π j ▷ g
      ι := fun j => e ◁ t.ι j ▷ g
      ι_π := fun j j' => by
        rw [← whiskerLeft_comp, ← comp_whiskerRight]
        by_cases h : j = j'
        · subst h
          simp
        · rw [bicone_ι_π_ne t h, LocallyLinear.zero_whiskerRight k,
            LocallyLinear.whiskerLeft_zero k, dif_neg h] }
  refine ⟨t', ⟨isBilimitOfTotal t' ?_⟩, rfl⟩
  simp only [t', ← whiskerLeft_comp, ← comp_whiskerRight]
  have h : ∑ j, e ◁ (t.π j ≫ t.ι j) ▷ g = e ◁ (∑ j, t.π j ≫ t.ι j) ▷ g := by
    rw [LocallyLinear.sum_whiskerRight k, LocallyLinear.whiskerLeft_sum k]
  rw [h, IsBilimit.total ht, id_whiskerRight, whiskerLeft_id]

end Bicategory

end CategoryTheory
