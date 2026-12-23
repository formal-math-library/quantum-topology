import Canon.CategoryTheory.WalkingArrow
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the walking arrow

The objects and morphisms of `walkingArrow` are counted and listed, the direction of its arrow
is fixed, its morphisms are compared with those of the linear order `0 ≤ 1` on `Fin 2`, and it is
shown to be the free category on one arrow: a functor out of it is the same thing as a morphism
of the target category.
-/

namespace CategoryTheory.walkingArrow

open CategoryTheory

/-- The object `0`. -/
def zero : walkingArrow := (0 : Fin 2)

/-- The object `1`. -/
def one : walkingArrow := (1 : Fin 2)

/-- There are exactly two objects. -/
theorem card_obj : Nat.card walkingArrow = 2 := by
  show Nat.card (Fin 2) = 2
  simp

/-- Every object is `0` or `1`. -/
theorem obj_eq (X : walkingArrow) : X = zero ∨ X = one := by
  have : ∀ X : Fin 2, X = 0 ∨ X = 1 := by decide
  exact this X

/-- The two objects are different. -/
theorem zero_ne_one : zero ≠ one :=
  show (0 : Fin 2) ≠ 1 by decide

/-- There is a morphism from `0` to `1`. -/
theorem nonempty_hom_zero_one : Nonempty (zero ⟶ one) :=
  ⟨⟨Or.inr ⟨rfl, rfl⟩⟩⟩

/-- There is no morphism from `1` to `0`. -/
theorem isEmpty_hom_one_zero : IsEmpty (one ⟶ zero) :=
  ⟨fun f => absurd f.down (show ¬ Rel 1 0 by unfold Rel; decide)⟩

/-- Two parallel morphisms are equal. -/
theorem subsingleton_hom (X Y : walkingArrow) : Subsingleton (X ⟶ Y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- The morphisms are those of the linear order on `{0, 1}`: there is one from `i` to `j`
exactly when `i ≤ j`. With `subsingleton_hom`, this identifies the walking arrow with the
category that Mathlib attaches to the ordered set `Fin 2`. -/
theorem nonempty_hom_iff_le (i j : Fin 2) :
    Nonempty (@Quiver.Hom walkingArrow _ i j) ↔ i ≤ j := by
  have key : ∀ i j : Fin 2, Rel i j ↔ i ≤ j := by
    unfold Rel
    decide
  exact ⟨fun ⟨f⟩ => (key i j).1 f.down, fun h => ⟨⟨(key i j).2 h⟩⟩⟩

/-- The only endomorphism of `0` is its identity. -/
theorem hom_zero_zero (f : zero ⟶ zero) : f = 𝟙 zero :=
  rfl

/-- The only endomorphism of `1` is its identity. -/
theorem hom_one_one (f : one ⟶ one) : f = 𝟙 one :=
  rfl

/-- The category is not discrete: some morphism joins two different objects. -/
theorem exists_ne_nonempty_hom : ∃ X Y : walkingArrow, X ≠ Y ∧ Nonempty (X ⟶ Y) :=
  ⟨zero, one, zero_ne_one, nonempty_hom_zero_one⟩

/-- There are exactly three morphisms in all: two identities and the arrow. -/
theorem card_hom : Nat.card (Σ X Y : walkingArrow, (X ⟶ Y)) = 3 := by
  let e : (Σ X Y : walkingArrow, (X ⟶ Y)) ≃
      {p : Fin 2 × Fin 2 // p.1 = p.2 ∨ (p.1 = 0 ∧ p.2 = 1)} :=
    { toFun := fun s => ⟨(s.1, s.2.1), s.2.2.down⟩
      invFun := fun p => ⟨p.1.1, p.1.2, ⟨p.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- Every morphism `f : X ⟶ Y` of a category is the image of the arrow under a functor that
sends `0` to `X` and `1` to `Y`. -/
theorem exists_functor_map_arrow {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) :
    ∃ (F : walkingArrow ⥤ C) (hX : F.obj zero = X) (hY : F.obj one = Y) (a : zero ⟶ one),
      F.map a = eqToHom hX ≫ f ≫ eqToHom hY.symm := by
  have hle : ∀ {i j : Fin 2}, Rel i j → i ≤ j := by
    unfold Rel
    decide
  let G : walkingArrow ⥤ Fin 2 :=
    { obj := fun i => i
      map := fun h => homOfLE (hle h.down) }
  refine ⟨G ⋙ ComposableArrows.mk₁ f, rfl, rfl, ⟨Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id f)).symm

/-- A functor out of the walking arrow is determined by its value on the arrow. -/
theorem functor_ext {C : Type*} [Category C] (F G : walkingArrow ⥤ C)
    (h₀ : F.obj zero = G.obj zero) (h₁ : F.obj one = G.obj one)
    (h : ∀ a : zero ⟶ one, F.map a = eqToHom h₀ ≫ G.map a ≫ eqToHom h₁.symm) : F = G := by
  have hobj : ∀ X, F.obj X = G.obj X := fun X => by
    rcases obj_eq X with rfl | rfl
    exacts [h₀, h₁]
  refine Functor.ext hobj ?_
  intro X Y f
  rcases obj_eq X with rfl | rfl <;> rcases obj_eq Y with rfl | rfl
  · obtain rfl : f = 𝟙 zero := rfl
    simp
  · exact h f
  · exact (isEmpty_hom_one_zero.false f).elim
  · obtain rfl : f = 𝟙 one := rfl
    simp

end CategoryTheory.walkingArrow
