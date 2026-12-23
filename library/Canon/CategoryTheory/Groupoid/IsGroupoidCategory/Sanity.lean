import Canon.CategoryTheory.Groupoid.IsGroupoidCategory
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.EpiMono
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Order.Category.Preord

namespace IsGroupoidCategorySanity

universe v u

open CategoryTheory

/-! ### Agreement with Mathlib -/

/-- The property is Mathlib's class `IsGroupoid`: every morphism is an isomorphism. -/
theorem isGroupoidCategory_iff_isGroupoid (C : Type u) [Category.{v} C] :
    IsGroupoidCategory C ↔ IsGroupoid C := by
  constructor
  · intro h
    exact ⟨fun f => ⟨h f⟩⟩
  · intro h A B f
    exact ⟨inv f, IsIso.hom_inv_id f, IsIso.inv_hom_id f⟩

/-- A category with a groupoid structure in Mathlib's sense is a groupoid. -/
theorem isGroupoidCategory_of_groupoid (G : Type u) [Groupoid.{v} G] : IsGroupoidCategory G :=
  fun _ _ f => ⟨Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩

/-! ### Examples -/

/-- A group, seen as a category with one object, is a groupoid. -/
theorem isGroupoidCategory_singleObj (G : Type u) [Group G] : IsGroupoidCategory (SingleObj G) :=
  isGroupoidCategory_of_groupoid _

/-- The inverse of a morphism of the one-object groupoid of a group is the group inverse. -/
theorem singleObj_inverse (G : Type u) [Group G] (f : SingleObj.star G ⟶ SingleObj.star G) :
    f ≫ (f⁻¹ : G) = 𝟙 _ ∧ (f⁻¹ : G) ≫ f = 𝟙 _ :=
  ⟨inv_mul_cancel (f : G), mul_inv_cancel (f : G)⟩

/-- A set, seen as a category with identity morphisms only, is a groupoid. -/
theorem isGroupoidCategory_discrete (α : Type u) : IsGroupoidCategory (Discrete α) := by
  rintro ⟨a⟩ ⟨b⟩ f
  obtain rfl : a = b := Discrete.eq_of_hom f
  exact ⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The action groupoid of a group acting on a set is a groupoid. -/
theorem isGroupoidCategory_actionCategory (G : Type u) [Group G] (X : Type u) [MulAction G X] :
    IsGroupoidCategory (ActionCategory G X) :=
  isGroupoidCategory_of_groupoid _

/-- The core of any category, its objects with its isomorphisms, is a groupoid. -/
theorem isGroupoidCategory_core (C : Type u) [Category.{v} C] : IsGroupoidCategory (Core C) :=
  isGroupoidCategory_of_groupoid _

/-! ### Non-examples -/

/-- The ordered set `ℕ`, as a category, is not a groupoid: the morphism `0 ⟶ 1` has no inverse. -/
theorem not_isGroupoidCategory_nat : ¬ IsGroupoidCategory ℕ := by
  intro h
  obtain ⟨g, -, -⟩ := h (homOfLE (Nat.zero_le 1))
  exact absurd (leOfHom g) (by decide)

/-- The multiplicative monoid `ℕ`, as a category with one object, is not a groupoid: the morphism
`0` has no inverse. -/
theorem not_isGroupoidCategory_singleObj_nat : ¬ IsGroupoidCategory (SingleObj ℕ) := by
  intro h
  obtain ⟨g, hg, -⟩ := h (A := SingleObj.star ℕ) (B := SingleObj.star ℕ) (0 : ℕ)
  have h0 : ∀ m : ℕ, m * 0 = 1 → False := fun m hm => by simp at hm
  exact h0 g hg

/-- The category of types is not a groupoid: the map from the empty type to the one-point type has
no inverse. -/
theorem not_isGroupoidCategory_type : ¬ IsGroupoidCategory (Type u) := by
  intro h
  obtain ⟨g, -, -⟩ := h (A := PEmpty.{u + 1}) (B := PUnit.{u + 1}) (↾fun x => x.elim)
  exact (g PUnit.unit).elim

/-! ### Properties -/

section Properties

variable {C : Type u} [Category.{v} C]

/-- In a groupoid every morphism is a monomorphism and an epimorphism. -/
theorem mono_and_epi_of_isGroupoidCategory (h : IsGroupoidCategory C) {A B : C} (f : A ⟶ B) :
    Mono f ∧ Epi f := by
  obtain ⟨g, hfg, hgf⟩ := h f
  refine ⟨⟨fun u v huv => ?_⟩, ⟨fun u v huv => ?_⟩⟩
  · calc u = u ≫ (f ≫ g) := by rw [hfg, Category.comp_id]
      _ = v ≫ (f ≫ g) := by rw [← Category.assoc, huv, Category.assoc]
      _ = v := by rw [hfg, Category.comp_id]
  · calc u = (g ≫ f) ≫ u := by rw [hgf, Category.id_comp]
      _ = (g ≫ f) ≫ v := by rw [Category.assoc, huv, ← Category.assoc]
      _ = v := by rw [hgf, Category.id_comp]

/-- The inverse of a morphism is unique. -/
theorem inverse_unique {A B : C} (f : A ⟶ B) (g g' : B ⟶ A) (hg : f ≫ g = 𝟙 A)
    (hg' : g' ≫ f = 𝟙 B) : g = g' := by
  calc g = (g' ≫ f) ≫ g := by rw [hg', Category.id_comp]
    _ = g' := by rw [Category.assoc, hg, Category.comp_id]

/-- In a groupoid the endomorphisms of each object form a group: each one is a unit of the
endomorphism monoid. -/
theorem isUnit_end_of_isGroupoidCategory (h : IsGroupoidCategory C) (A : C) (f : End A) :
    IsUnit f := by
  obtain ⟨g, hfg, hgf⟩ := h (f : A ⟶ A)
  exact ⟨⟨f, g, hgf, hfg⟩, rfl⟩

/-- A category in which every morphism has a right inverse is already a groupoid. -/
theorem isGroupoidCategory_of_forall_exists_comp_eq_id
    (h : ∀ ⦃A B : C⦄ (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g = 𝟙 A) : IsGroupoidCategory C := by
  intro A B f
  obtain ⟨g, hg⟩ := h f
  obtain ⟨k, hk⟩ := h g
  have hfk : f = k := by
    calc f = f ≫ (g ≫ k) := by rw [hk, Category.comp_id]
      _ = k := by rw [← Category.assoc, hg, Category.id_comp]
  exact ⟨g, hg, by rw [hfk]; exact hk⟩

/-- The opposite of a groupoid is a groupoid. -/
theorem isGroupoidCategory_op (h : IsGroupoidCategory C) : IsGroupoidCategory Cᵒᵖ := by
  intro A B f
  obtain ⟨g, hfg, hgf⟩ := h f.unop
  exact ⟨g.op, Quiver.Hom.unop_inj (by simpa using hgf), Quiver.Hom.unop_inj (by simpa using hfg)⟩

end Properties

end IsGroupoidCategorySanity
