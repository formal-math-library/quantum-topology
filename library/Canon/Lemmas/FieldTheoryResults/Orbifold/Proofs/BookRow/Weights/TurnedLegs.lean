/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Operators
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Endomorphisms of lines at turned coupons

An endomorphism of a line read against its direction is transposed.  It passes cups and caps from
one arm to the other, so endomorphisms behind a turned coupon are endomorphisms at the legs of the
coupon that turn into those lines.

## Main definitions

* `FieldTheoryResults.Orbifold.signedEnd`: an endomorphism on a line of either direction.

## Main results

* `FieldTheoryResults.Orbifold.cupPair_signedEnd`, `FieldTheoryResults.Orbifold.capPair_signedEnd`: cups and caps.
* `FieldTheoryResults.Orbifold.rightTurn_legs` and the other six: the turned coupons.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.SurgeryHQFT Autonomous
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### The patterns -/

section Patterns

variable {a a' b b' c c' d d' : C}

/-- An endomorphism behind the first output of a turn to the right is at the leg that stays. -/
theorem turnRight_comp_whiskerRight (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b')
    (ev : c' ⊗ c ⟶ 𝟙_ C) (g : d ⟶ d) :
    BookPicture.turnRight (t ≫ c ◁ g) cv ev = BookPicture.turnRight t cv ev ≫ g ▷ b' := by
  simp only [BookPicture.turnRight]
  calc _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫
        (((c' ⊗ c) ◁ (g ▷ b')) ≫ ev ▷ (d ⊗ b')) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫
        (ev ▷ (d ⊗ b') ≫ 𝟙_ C ◁ (g ▷ b')) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism behind the second output of a turn to the right is at the leg turned up. -/
theorem turnRight_comp_whiskerLeft (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b')
    (ev : c' ⊗ c ⟶ 𝟙_ C) {g : b ⟶ b} {g' : b' ⟶ b'} (h : cv ≫ g ▷ b' = cv ≫ b ◁ g') :
    BookPicture.turnRight (a ◁ g ≫ t) cv ev = BookPicture.turnRight t cv ev ≫ d ◁ g' := by
  simp only [BookPicture.turnRight]
  calc _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ (cv ≫ g ▷ b') ⊗≫ c' ◁ t ▷ b' ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ (cv ≫ b ◁ g') ⊗≫ c' ◁ t ▷ b' ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ ((a ⊗ b) ◁ g' ≫ t ▷ b') ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ (t ▷ b' ≫ (c ⊗ d) ◁ g') ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫
        ((c' ⊗ c) ◁ (d ◁ g') ≫ ev ▷ (d ⊗ b')) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c' ⊗ a) ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫
        (ev ▷ (d ⊗ b') ≫ 𝟙_ C ◁ (d ◁ g')) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism at the straight lower leg of a turn to the right is before it. -/
theorem turnRight_precomp (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b') (ev : c' ⊗ c ⟶ 𝟙_ C)
    (g : a ⟶ a) :
    BookPicture.turnRight (g ▷ b ≫ t) cv ev = c' ◁ g ≫ BookPicture.turnRight t cv ev := by
  simp only [BookPicture.turnRight]
  calc _ = 𝟙 _ ⊗≫ ((c' ⊗ a) ◁ cv ≫ (c' ◁ g) ▷ (b ⊗ b')) ⊗≫ c' ◁ t ▷ b' ⊗≫
        ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((c' ◁ g) ▷ 𝟙_ C ≫ (c' ⊗ a) ◁ cv) ⊗≫ c' ◁ t ▷ b' ⊗≫
        ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism behind the second output of a turn to the left is at the leg that stays. -/
theorem turnLeft_comp_whiskerLeft (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ a' ⊗ a)
    (ev : d ⊗ d' ⟶ 𝟙_ C) (g : c ⟶ c) :
    BookPicture.turnLeft (t ≫ g ▷ d) cv ev = BookPicture.turnLeft t cv ev ≫ a' ◁ g := by
  simp only [BookPicture.turnLeft]
  calc _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        ((a' ◁ g) ▷ (d ⊗ d') ≫ (a' ⊗ c) ◁ ev) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        ((a' ⊗ c) ◁ ev ≫ (a' ◁ g) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism behind the first output of a turn to the left is at the leg turned up. -/
theorem turnLeft_comp_whiskerRight (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ a' ⊗ a)
    (ev : d ⊗ d' ⟶ 𝟙_ C) {g : a ⟶ a} {g' : a' ⟶ a'} (h : cv ≫ a' ◁ g = cv ≫ g' ▷ a) :
    BookPicture.turnLeft (g ▷ b ≫ t) cv ev = BookPicture.turnLeft t cv ev ≫ g' ▷ c := by
  simp only [BookPicture.turnLeft]
  calc _ = 𝟙 _ ⊗≫ (cv ≫ a' ◁ g) ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (cv ≫ g' ▷ a) ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ (g' ▷ (a ⊗ b) ≫ a' ◁ t) ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ (a' ◁ t ≫ g' ▷ (c ⊗ d)) ▷ d' ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        ((g' ▷ c) ▷ (d ⊗ d') ≫ (a' ⊗ c) ◁ ev) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        ((a' ⊗ c) ◁ ev ≫ (g' ▷ c) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism at the leg turned down of a turn to the left is before it. -/
theorem turnLeft_precomp (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ a' ⊗ a) (ev : d ⊗ d' ⟶ 𝟙_ C)
    {g : d ⟶ d} {g' : d' ⟶ d'} (h : g ▷ d' ≫ ev = d ◁ g' ≫ ev) :
    BookPicture.turnLeft (t ≫ c ◁ g) cv ev = b ◁ g' ≫ BookPicture.turnLeft t cv ev := by
  simp only [BookPicture.turnLeft]
  calc _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫
        (a' ⊗ c) ◁ (g ▷ d' ≫ ev) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ t ▷ d' ⊗≫ (a' ⊗ c) ◁ (d ◁ g' ≫ ev) ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ (t ▷ d' ≫ (c ⊗ d) ◁ g') ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ d') ⊗≫ a' ◁ ((a ⊗ b) ◁ g' ≫ t ▷ d') ⊗≫ (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (cv ▷ (b ⊗ d') ≫ (a' ⊗ a) ◁ (b ◁ g')) ⊗≫ a' ◁ t ▷ d' ⊗≫
        (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (b ◁ g') ≫ cv ▷ (b ⊗ d')) ⊗≫ a' ◁ t ▷ d' ⊗≫
        (a' ⊗ c) ◁ ev ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism behind the first output of a saddle is at its upper left leg. -/
theorem saddle_comp_whiskerRight (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d')
    (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) (g : c ⟶ c) :
    BookPicture.saddle (t ≫ g ▷ d) σ cv ev = BookPicture.saddle t σ cv ev ≫ g ▷ b' := by
  simp only [BookPicture.saddle]
  calc _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        (g ▷ (d ⊗ d') ≫ c ◁ ev) ▷ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        (c ◁ ev ≫ g ▷ 𝟙_ C) ▷ b' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by monoidal

/-- An endomorphism behind the second output of a saddle is at its lower right leg. -/
theorem saddle_comp_whiskerLeft (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d')
    (cv : 𝟙_ C ⟶ b ⊗ b') (ev : d ⊗ d' ⟶ 𝟙_ C) {g : b ⟶ b} {g' : b' ⟶ b'}
    (hσ : σ ≫ g ▷ d' = d' ◁ g ≫ σ) (h : cv ≫ g ▷ b' = cv ≫ b ◁ g') :
    BookPicture.saddle (a ◁ g ≫ t) σ cv ev = BookPicture.saddle t σ cv ev ≫ c ◁ g' := by
  simp only [BookPicture.saddle]
  calc _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ (σ ≫ g ▷ d') ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ (d' ◁ g ≫ σ) ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by rw [hσ]
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ (cv ≫ g ▷ b') ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ (cv ≫ b ◁ g') ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ ((d' ⊗ b) ◁ g' ≫ σ ▷ b') ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ (σ ▷ b' ≫ (b ⊗ d') ◁ g') ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫
        ((a ⊗ b) ◁ (d' ◁ g') ≫ t ▷ (d' ⊗ b')) ⊗≫ c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫
        (t ▷ (d' ⊗ b') ≫ (c ⊗ d) ◁ (d' ◁ g')) ⊗≫ c ◁ ev ▷ b' ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ ((d ⊗ d') ◁ g' ≫ ev ▷ b') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d') ◁ cv ⊗≫ a ◁ σ ▷ b' ⊗≫ t ▷ (d' ⊗ b') ⊗≫
        c ◁ (ev ▷ b' ≫ 𝟙_ C ◁ g') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Endomorphisms behind both outputs of a turn to the right. -/
theorem turnRight_legs (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b') (ev : c' ⊗ c ⟶ 𝟙_ C)
    (g : d ⟶ d) {h : b ⟶ b} {h' : b' ⟶ b'} (hcv : cv ≫ h ▷ b' = cv ≫ b ◁ h') :
    BookPicture.turnRight t cv ev ≫ (g ⊗ₘ h') =
      BookPicture.turnRight (a ◁ h ≫ t ≫ c ◁ g) cv ev := by
  rw [turnRight_comp_whiskerLeft _ _ _ hcv, turnRight_comp_whiskerRight, Category.assoc,
    MonoidalCategory.tensorHom_def]

/-- Endomorphisms behind both outputs of a turn to the left. -/
theorem turnLeft_legs (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ a' ⊗ a) (ev : d ⊗ d' ⟶ 𝟙_ C)
    (h : c ⟶ c) {g : a ⟶ a} {g' : a' ⟶ a'} (hcv : cv ≫ a' ◁ g = cv ≫ g' ▷ a) :
    BookPicture.turnLeft t cv ev ≫ (g' ⊗ₘ h) =
      BookPicture.turnLeft (g ▷ b ≫ t ≫ h ▷ d) cv ev := by
  rw [turnLeft_comp_whiskerRight _ _ _ hcv, turnLeft_comp_whiskerLeft, Category.assoc,
    MonoidalCategory.tensorHom_def']

/-- Endomorphisms behind both outputs of a saddle. -/
theorem saddle_legs (t : a ⊗ b ⟶ c ⊗ d) (σ : d' ⊗ b ⟶ b ⊗ d') (cv : 𝟙_ C ⟶ b ⊗ b')
    (ev : d ⊗ d' ⟶ 𝟙_ C) (g : c ⟶ c) {h : b ⟶ b} {h' : b' ⟶ b'}
    (hσ : σ ≫ h ▷ d' = d' ◁ h ≫ σ) (hcv : cv ≫ h ▷ b' = cv ≫ b ◁ h') :
    BookPicture.saddle t σ cv ev ≫ (g ⊗ₘ h') =
      BookPicture.saddle (a ◁ h ≫ t ≫ g ▷ d) σ cv ev := by
  rw [saddle_comp_whiskerLeft _ _ _ _ hσ hcv, saddle_comp_whiskerRight, Category.assoc,
    MonoidalCategory.tensorHom_def]

end Patterns

/-! ### Lines of either direction -/

variable [RightRigidCategory C] {X : C}

/-- **An endomorphism on a line**: transposed when the line runs down. -/
def signedEnd (g : X ⟶ X) : ∀ b : Bool, signedObj (X, b) ⟶ signedObj (X, b)
  | true => g
  | false => gᘁ

/-- The identity on a line of either direction. -/
@[simp]
theorem signedEnd_id (b : Bool) : signedEnd (𝟙 X) b = 𝟙 _ := by
  cases b
  · exact rightAdjointMate_id
  · rfl

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **An endomorphism passes a cup.** -/
theorem cupPair_signedEnd (g : X ⟶ X) (d : Bool) :
    cupPair θ X d ≫ signedEnd g d ▷ signedObj (X, !d) =
      cupPair θ X d ≫ signedObj (X, d) ◁ signedEnd g (!d) := by
  cases d
  · show ((η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ θ.inv.app X) ≫
        (rightAdjointMate g) ▷ X =
      ((η_ X (Xᘁ : C) ≫ (β_ (Xᘁ : C) X).inv) ≫ (Xᘁ : C) ◁ θ.inv.app X) ≫ (Xᘁ : C) ◁ g
    have hn : θ.inv.app X ≫ g = g ≫ θ.inv.app X := (θ.inv.naturality g).symm
    simp only [Category.assoc, Functor.id_obj]
    rw [whisker_exchange, ← BraidedCategory.braiding_inv_naturality_right_assoc,
      reassoc_of% coevaluation_comp_rightAdjointMate g,
      ← MonoidalCategory.whiskerLeft_comp, hn, MonoidalCategory.whiskerLeft_comp,
      ← BraidedCategory.braiding_inv_naturality_left_assoc]
  · exact (coevaluation_comp_rightAdjointMate g).symm

/-- **An endomorphism passes a cap.** -/
theorem capPair_signedEnd (g : X ⟶ X) (d : Bool) :
    signedEnd g (!d) ▷ signedObj (X, d) ≫ capPair θ X d =
      signedObj (X, !d) ◁ signedEnd g d ≫ capPair θ X d := by
  cases d
  · show g ▷ (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) =
      X ◁ rightAdjointMate g ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)
    have hn : g ≫ θ.hom.app X = θ.hom.app X ≫ g := θ.hom.naturality g
    rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, whisker_exchange_assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [Functor.id_obj]
    rw [BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right_assoc, rightAdjointMate_comp_evaluation]
  · exact rightAdjointMate_comp_evaluation g

/-- Endomorphisms behind a turn to the right. -/
theorem rightTurn_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    rightTurn θ X t ≫ (signedEnd g true ⊗ₘ signedEnd h false) =
      rightTurn θ X (X ◁ h ≫ t ≫ X ◁ g) := by
  exact turnRight_legs (a := X) (b := X) (c := X) (d := X) t _ _ g (cupPair_signedEnd θ h true)

/-- Endomorphisms behind a turn to the left. -/
theorem leftTurn_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    leftTurn θ X t ≫ (signedEnd g false ⊗ₘ signedEnd h true) =
      leftTurn θ X (g ▷ X ≫ t ≫ h ▷ X) := by
  exact turnLeft_legs (a := X) (b := X) (c := X) (d := X) t _ _ h
    (cupPair_signedEnd θ g false).symm

/-- Endomorphisms behind half a turn. -/
theorem halfTurn_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    halfTurn θ X t ≫ (signedEnd g false ⊗ₘ signedEnd h false) =
      halfTurn θ X (X ◁ g ≫ h ▷ X ≫ t) := by
  refine (turnRight_legs (rightTurn θ X t) _ _ (gᘁ) (cupPair_signedEnd θ h true)).trans ?_
  refine congrArg (fun s => BookPicture.turnRight s (cupPair θ X true) (capPair θ X true)) ?_
  exact (congrArg (_ ≫ ·) ((turnRight_comp_whiskerLeft (a := X) (b := X) (c := X) (d := X) t _ _
    (cupPair_signedEnd θ g true)).symm)).trans ((turnRight_precomp _ _ _ h).symm.trans
      (congrArg (fun s => rightTurn θ X s) (whisker_exchange_assoc h g t).symm))

/-- Endomorphisms behind the saddle. -/
theorem saddleTurn_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    saddleTurn θ X t ≫ (signedEnd g true ⊗ₘ signedEnd h false) =
      saddleTurn θ X (X ◁ h ≫ t ≫ g ▷ X) := by
  exact saddle_legs (a := X) (b := X) (c := X) (d := X) t _ _ _ g
    ((BraidedCategory.braiding_naturality_right _ h).symm) (cupPair_signedEnd θ h true)

/-- Endomorphisms behind the other saddle. -/
theorem saddleTurnBack_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    saddleTurnBack θ X t ≫ (signedEnd g true ⊗ₘ signedEnd h false) =
      saddleTurnBack θ X (X ◁ h ≫ t ≫ g ▷ X) := by
  exact saddle_legs (a := X) (b := X) (c := X) (d := X) t _ _ _ g
    ((BraidedCategory.braiding_inv_naturality_right _ h).symm) (cupPair_signedEnd θ h true)

/-- Endomorphisms behind two turns to the left about a crossing. -/
theorem crossTurn_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    crossTurn θ X t ≫ (signedEnd g true ⊗ₘ signedEnd h false) =
      crossTurn θ X (h ▷ X ≫ t ≫ X ◁ g) := by
  refine (turnLeft_legs (a' := signedObj (X, true)) (d := signedObj (X, true))
    (crossMap true (signedObj (X, false)) (signedObj (X, true)) ≫ leftTurn θ X t) _ _
    (hᘁ) (cupPair_signedEnd θ g true).symm).trans ?_
  refine congrArg (fun s => BookPicture.turnLeft s (cupPair θ X true) (capPair θ X false)) ?_
  have e : leftTurn θ X (h ▷ X ≫ t ≫ X ◁ g) =
      X ◁ rightAdjointMate g ≫ leftTurn θ X t ≫ rightAdjointMate h ▷ X := by
    refine (turnLeft_comp_whiskerRight (a := X) (b := X) (c := X) (d := X) (t ≫ X ◁ g) _ _
      (cupPair_signedEnd θ h false).symm).trans ?_
    exact (congrArg (· ≫ _) (turnLeft_precomp (a := X) (b := X) (c := X) (d := X) t _ _
      (capPair_signedEnd θ g false))).trans (Category.assoc _ _ _)
  rw [e]
  simp only [Category.assoc]
  exact (reassoc_of% (BraidedCategory.braiding_naturality_left (rightAdjointMate g) X)) _

/-- Endomorphisms behind two turns to the right about a crossing. -/
theorem crossTurnBack_legs (t : X ⊗ X ⟶ X ⊗ X) (g h : X ⟶ X) :
    crossTurnBack θ X t ≫ (signedEnd g true ⊗ₘ signedEnd h false) =
      crossTurnBack θ X (h ▷ X ≫ t ≫ X ◁ g) := by
  refine (turnRight_legs (rightTurn θ X t ≫
    crossMap false (signedObj (X, true)) (signedObj (X, false))) _ _ g
    (cupPair_signedEnd θ h true)).trans ?_
  refine congrArg (fun s => BookPicture.turnRight s (cupPair θ X true) (capPair θ X false)) ?_
  have e : rightTurn θ X (h ▷ X ≫ t ≫ X ◁ g) =
      (Xᘁ : C) ◁ h ≫ rightTurn θ X t ≫ g ▷ (Xᘁ : C) := by
    refine (turnRight_precomp (a := X) (b := X) (c := X) (d := X) (t ≫ X ◁ g) _ _ h).trans ?_
    exact congrArg (_ ≫ ·) (turnRight_comp_whiskerRight (a := X) (b := X) (c := X) (d := X) t _ _ g)
  rw [e]
  refine (congrArg (fun s => (Xᘁ : C) ◁ h ≫ s) ?_).trans (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans
    ((congrArg (fun s => rightTurn θ X t ≫ s) ?_).trans (Category.assoc _ _ _).symm)
  exact (BraidedCategory.braiding_inv_naturality_left g (Xᘁ : C)).symm

end FieldTheoryResults.Orbifold

end
