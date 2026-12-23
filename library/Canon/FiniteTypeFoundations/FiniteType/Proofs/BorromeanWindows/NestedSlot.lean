/-
A window in the gap of the last hook.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.BorromeanWindows.NaturalHooks

/-!
# A window in the gap of the last hook

A clasp of the last hooked band with the band which follows it is moved from above the hooks to
below them at the cost of a window on the hooking leg, the hooked band and the following band.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.outerBelow`, `outerAbove`: around the window.

## Main results

* `FiniteTypeFoundations.LinkedRings.outer_comp`, `outer_window_comp`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The window undone. -/
abbrev borromeanInv (a b c : C) : a ⊗ (b ⊗ c) ⟶ a ⊗ (b ⊗ c) :=
  a ◁ clasp true b c ≫ ((α_ a b c).inv ≫ clasp true a b ▷ c ≫ (α_ a b c).hom) ≫
    a ◁ clasp false b c ≫ ((α_ a b c).inv ≫ clasp false a b ▷ c ≫ (α_ a b c).hom)

theorem clasp_false_true (X Y : C) : clasp false X Y ≫ clasp true X Y = 𝟙 _ :=
  clasp_comp_not false X Y

theorem clasp_true_false (X Y : C) : clasp true X Y ≫ clasp false X Y = 𝟙 _ :=
  clasp_comp_not true X Y

/-- A window and the window undone. -/
theorem borromean_comp_borromeanInv (a b c : C) :
    borromean true true a b c ≫ borromeanInv a b c = 𝟙 _ := by
  have h₁ : clasp false a b ▷ c ≫ clasp true a b ▷ c = 𝟙 _ := by
    rw [← comp_whiskerRight, clasp_false_true, id_whiskerRight]
  have h₁' : clasp true a b ▷ c ≫ clasp false a b ▷ c = 𝟙 _ := by
    rw [← comp_whiskerRight, clasp_true_false, id_whiskerRight]
  have h₂ : a ◁ clasp false b c ≫ a ◁ clasp true b c = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, clasp_false_true,
      MonoidalCategory.whiskerLeft_id]
  have h₂' : a ◁ clasp true b c ≫ a ◁ clasp false b c = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, clasp_true_false,
      MonoidalCategory.whiskerLeft_id]
  simp only [borromean, borromeanInv, Bool.not_true, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, reassoc_of% h₂, reassoc_of% h₁, reassoc_of% h₂', reassoc_of% h₁',
    Iso.inv_hom_id]

variable {s s' : C} (ev : s ⊗ s' ⟶ 𝟙_ C) {a b c x R W : C}

variable (s s') in
/-- Below the window: the word up to the gap and the two clasps undone. -/
def outerBelow (f : 𝟙_ C ⟶ ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R) :
    ((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s') ⟶ (gapLeft s s' a b ⊗ (s' ⊗ (c ⊗ x))) ⊗ R :=
  (ρ_ _).inv ≫ (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ f ≫
    (α_ _ _ _).inv ≫ gapBelow s s' a b c x ▷ R ≫
      (gapLeft s s' a b ◁ ((α_ s' c x).inv ≫ clasp false s' c ▷ x ≫ (α_ s' c x).hom ≫
        s' ◁ clasp false c x)) ▷ R

/-- Above the window. -/
def outerAbove (g : ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R ⟶ W) :
    (gapLeft s s' a b ⊗ (s' ⊗ (c ⊗ x))) ⊗ R ⟶ W :=
  (gapLeft s s' a b ◁ borromeanInv s' c x) ▷ R ≫ gapAbove ev a b c x ▷ R ≫ g

/-- Without the window the clasp is below the hooks. -/
theorem outer_comp (f : 𝟙_ C ⟶ ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R)
    (g : ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R ⟶ W) :
    outerBelow s s' f ≫ outerAbove ev g =
      (ρ_ _).inv ≫ hookedSlot (hookSlot ev a b c)
        (f ≫ (𝟙 ((a ⊗ (b ⊗ c)) ⊗ x) ⊗≫ (a ⊗ b) ◁ clasp false c x ⊗≫ 𝟙 ((a ⊗ (b ⊗ c)) ⊗ x)) ▷ R ⊗≫
          𝟙 ((𝟙_ C ⊗ (a ⊗ (b ⊗ c))) ⊗ (x ⊗ R)))
        (𝟙 ((𝟙_ C ⊗ (a ⊗ (b ⊗ c))) ⊗ (x ⊗ R)) ⊗≫ g) := by
  have hu : ((α_ s' c x).inv ≫ clasp false s' c ▷ x ≫ (α_ s' c x).hom ≫ s' ◁ clasp false c x) ≫
      borromeanInv s' c x =
      s' ◁ clasp false c x ⊗≫ clasp false s' c ▷ x ⊗≫ 𝟙 (s' ⊗ (c ⊗ x)) := by
    have h₁ : clasp false s' c ▷ x ≫ clasp true s' c ▷ x = 𝟙 _ := by
      rw [← comp_whiskerRight, clasp_false_true, id_whiskerRight]
    have h₂ : s' ◁ clasp false c x ≫ s' ◁ clasp true c x = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, clasp_false_true,
        MonoidalCategory.whiskerLeft_id]
    simp only [borromeanInv, Category.assoc, reassoc_of% h₂, Iso.hom_inv_id_assoc,
      reassoc_of% h₁, Iso.inv_hom_id_assoc]
    monoidal
  calc _ = (ρ_ _).inv ≫ (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ f ≫ (α_ _ _ _).inv ≫
        (gapBelow s s' a b c x ≫ gapLeft s s' a b ◁
          (((α_ s' c x).inv ≫ clasp false s' c ▷ x ≫ (α_ s' c x).hom ≫ s' ◁ clasp false c x) ≫
            borromeanInv s' c x) ≫ gapAbove ev a b c x) ▷ R ≫ g := by
        simp only [outerBelow, outerAbove, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = _ := by
        rw [hu, ← below_hookSlot_eq_gap]
        simp only [hookedSlot, braiding_tensorUnit_right]
        monoidal

/-- With the window the clasp is above the hooks. -/
theorem outer_window_comp (f : 𝟙_ C ⟶ ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R)
    (g : ((a ⊗ (b ⊗ c)) ⊗ x) ⊗ R ⟶ W) :
    outerBelow s s' f ≫ (gapLeft s s' a b ◁ borromean true true s' c x) ▷ R ≫ outerAbove ev g =
      (ρ_ _).inv ≫ hookedSlot (hookSlot ev a b c)
        (f ⊗≫ 𝟙 ((𝟙_ C ⊗ (a ⊗ (b ⊗ c))) ⊗ (x ⊗ R)))
        (𝟙 ((𝟙_ C ⊗ (a ⊗ (b ⊗ c))) ⊗ (x ⊗ R)) ⊗≫
          (𝟙 ((a ⊗ (b ⊗ c)) ⊗ x) ⊗≫ (a ⊗ b) ◁ clasp false c x ⊗≫ 𝟙 ((a ⊗ (b ⊗ c)) ⊗ x)) ▷
            R ≫ g) := by
  calc _ = (ρ_ _).inv ≫ (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ f ≫ (α_ _ _ _).inv ≫
        (gapBelow s s' a b c x ≫ gapLeft s s' a b ◁
          (((α_ s' c x).inv ≫ clasp false s' c ▷ x ≫ (α_ s' c x).hom ≫ s' ◁ clasp false c x) ≫
            borromean true true s' c x ≫ borromeanInv s' c x) ≫
          gapAbove ev a b c x) ▷ R ≫ g := by
        simp only [outerBelow, outerAbove, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = (ρ_ _).inv ≫ (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ f ≫ (α_ _ _ _).inv ≫
        (gapBelow s s' a b c x ≫ gapLeft s s' a b ◁
          (𝟙 (s' ⊗ (c ⊗ x)) ⊗≫ clasp false s' c ▷ x ⊗≫ s' ◁ clasp false c x) ≫
          gapAbove ev a b c x) ▷ R ≫ g := by
        rw [borromean_comp_borromeanInv]; monoidal
    _ = _ := by
        rw [← above_hookSlot_eq_gap]
        simp only [hookedSlot, braiding_tensorUnit_right]
        monoidal

end FiniteTypeFoundations.LinkedRings

end
