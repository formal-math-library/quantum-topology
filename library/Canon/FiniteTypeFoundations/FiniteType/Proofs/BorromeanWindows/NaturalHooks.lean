/-
Three hooks drawn on bands in their natural order.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Insertion

/-!
# Hooks in the natural order

Three hooks on bands in their natural order are three hooks side by side, the arcs of the later
bands first passed under the earlier bands.  So a morphism of the last band and of what follows
it passes the first two hooks.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.hookPasses`: below the hooks.
* `FiniteTypeFoundations.LinkedRings.gapBelow`, `gapAbove`: around a gap in the last hook.

## Main results

* `FiniteTypeFoundations.LinkedRings.hookSlot_eq`.
* `FiniteTypeFoundations.LinkedRings.below_hookSlot_eq_gap`, `above_hookSlot_eq_gap`: morphisms
  of the last band and of what follows it go to a gap in the last hook.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- What is hooked leaves a crossing with a band beside it on the hooking object only. -/
theorem braiding_hook_comp {A X Y a : C} (H : A ⊗ X ⟶ Y) :
    A ◁ (β_ a X).hom ≫ (α_ A X a).inv ≫ H ▷ a ≫ (β_ a Y).inv =
      (α_ A a X).inv ≫ (β_ a A).inv ▷ X ≫ (α_ a A X).hom ≫ a ◁ H := by
  rw [BraidedCategory.braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((β_ a X).hom ≫ (β_ a X).inv) ⊗≫ (β_ a A).inv ▷ X ⊗≫
        a ◁ H := by monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A hook which has passed bands is slid back. -/
theorem passed_hook_comp {A X a : C} (h : A ⊗ a ⟶ a) :
    (β_ A X).hom ▷ a ≫ (α_ X A a).hom ≫ X ◁ h ≫ (β_ a X).inv =
      (α_ A X a).hom ≫ A ◁ (β_ a X).inv ≫ (α_ A a X).inv ≫ h ▷ X := by
  rw [BraidedCategory.braiding_inv_naturality_right, BraidedCategory.braiding_tensor_left_inv]
  calc _ = 𝟙 _ ⊗≫ ((β_ A X).hom ≫ (β_ A X).inv) ▷ a ⊗≫ A ◁ (β_ a X).inv ⊗≫ h ▷ X := by
        monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- Three morphisms which hook bands, in the reversed and in the natural order. -/
theorem reversed_hooks_eq {A a b c : C} (ha : A ⊗ a ⟶ a) (hb : A ⊗ b ⟶ b) (hc : A ⊗ c ⟶ c) :
    ((A ⊗ A) ⊗ A) ◁ (a ◁ (β_ b c).hom ≫ (β_ a (c ⊗ b)).hom) ≫
        (𝟙 (((A ⊗ A) ⊗ A) ⊗ ((c ⊗ b) ⊗ a)) ⊗≫ (A ⊗ A) ◁ hc ▷ (b ⊗ a) ⊗≫
          A ◁ (β_ A c).hom ▷ (b ⊗ a) ⊗≫ (A ⊗ c) ◁ hb ▷ a ⊗≫
            (β_ A (c ⊗ b)).hom ▷ a ⊗≫ (c ⊗ b) ◁ ha) ≫
          (β_ a (c ⊗ b)).inv ≫ a ◁ (β_ b c).inv =
      𝟙 (((A ⊗ A) ⊗ A) ⊗ (a ⊗ (b ⊗ c))) ⊗≫
        (𝟙 (((A ⊗ A) ⊗ A) ⊗ (a ⊗ b)) ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ b ⊗≫
          (A ⊗ a) ◁ A ◁ (β_ b A).inv ⊗≫ 𝟙 (((A ⊗ a) ⊗ (A ⊗ b)) ⊗ A)) ▷ c ⊗≫
        ((A ⊗ a) ⊗ (A ⊗ b)) ◁ hc ⊗≫ (ha ⊗ₘ hb) ▷ c ⊗≫ 𝟙 (a ⊗ (b ⊗ c)) := by
  have h₁ := passed_hook_comp (X := c ⊗ b) ha
  have h₃ := braiding_hook_comp (a := b) hc
  have h₄ := passed_hook_comp (X := c) hb
  obtain ⟨H, hH⟩ : ∃ H : (A ⊗ A) ⊗ (c ⊗ b) ⟶ c ⊗ b, H = 𝟙 _ ⊗≫
      A ◁ hc ▷ b ⊗≫ (β_ A c).hom ▷ b ⊗≫ c ◁ hb := ⟨_, rfl⟩
  have h₂ := braiding_hook_comp (a := a) H
  calc _ = 𝟙 _ ⊗≫ ((A ⊗ A) ⊗ A) ◁ a ◁ (β_ b c).hom ⊗≫
        A ◁ ((A ⊗ A) ◁ (β_ a (c ⊗ b)).hom ≫ (α_ (A ⊗ A) (c ⊗ b) a).inv ≫ H ▷ a) ⊗≫
        ((β_ A (c ⊗ b)).hom ▷ a ≫ (α_ (c ⊗ b) A a).hom ≫ (c ⊗ b) ◁ ha ≫
          (β_ a (c ⊗ b)).inv) ⊗≫ a ◁ (β_ b c).inv := by
        rw [hH]; monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ A) ⊗ A) ◁ a ◁ (β_ b c).hom ⊗≫
        A ◁ ((A ⊗ A) ◁ (β_ a (c ⊗ b)).hom ≫ (α_ (A ⊗ A) (c ⊗ b) a).inv ≫ H ▷ a ≫
          (β_ a (c ⊗ b)).inv) ⊗≫ ha ▷ (c ⊗ b) ⊗≫ a ◁ (β_ b c).inv := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (((A ⊗ A) ⊗ a) ◁ (β_ b c).hom ≫ (β_ a (A ⊗ A)).inv ▷ (c ⊗ b)) ⊗≫
        ((A ⊗ a) ◁ H ≫ ha ▷ (c ⊗ b)) ⊗≫ a ◁ (β_ b c).inv := by
        rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ≫ (a ⊗ (A ⊗ A)) ◁ (β_ b c).hom) ⊗≫
        ha ▷ ((A ⊗ A) ⊗ (c ⊗ b)) ⊗≫ a ◁ (H ≫ (β_ b c).inv) := by
        rw [whisker_exchange, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ⊗≫
        ((A ⊗ a) ◁ (A ⊗ A) ◁ (β_ b c).hom ≫ ha ▷ ((A ⊗ A) ⊗ (c ⊗ b))) ⊗≫
        a ◁ (H ≫ (β_ b c).inv) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ⊗≫ ha ▷ ((A ⊗ A) ⊗ (b ⊗ c)) ⊗≫
        a ◁ (A ◁ (A ◁ (β_ b c).hom ≫ (α_ A c b).inv ≫ hc ▷ b) ⊗≫
          ((β_ A c).hom ▷ b ≫ (α_ c A b).hom ≫ c ◁ hb ≫ (β_ b c).inv)) := by
        rw [whisker_exchange, hH]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ⊗≫ ha ▷ ((A ⊗ A) ⊗ (b ⊗ c)) ⊗≫
        a ◁ (A ◁ (A ◁ (β_ b c).hom ≫ (α_ A c b).inv ≫ hc ▷ b ≫ (β_ b c).inv) ⊗≫
          hb ▷ c) := by rw [h₄]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ⊗≫
        (ha ▷ (A ⊗ ((A ⊗ b) ⊗ c)) ≫
          a ◁ A ◁ ((β_ b A).inv ▷ c ≫ (α_ b A c).hom ≫ b ◁ hc)) ⊗≫ a ◁ hb ▷ c := by
        rw [h₃]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [tensorHom_def]
        calc _ = 𝟙 _ ⊗≫ A ◁ (β_ a (A ⊗ A)).inv ▷ (b ⊗ c) ⊗≫
              (A ⊗ a) ◁ A ◁ (β_ b A).inv ▷ c ⊗≫
              ((((A ⊗ a) ⊗ (A ⊗ b)) ◁ hc) ≫ ha ▷ (A ⊗ b) ▷ c) ⊗≫ a ◁ hb ▷ c := by monoidal
          _ = _ := by monoidal

variable {s s' : C} (ev : s ⊗ s' ⟶ 𝟙_ C)

variable (s s') in
/-- The arcs of the later bands passed under the earlier bands. -/
def hookPasses (a b : C) :
    (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (a ⊗ b) ⟶
      (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ⊗ (s ⊗ s') :=
  𝟙 _ ⊗≫ (s ⊗ s') ◁ (β_ a ((s ⊗ s') ⊗ (s ⊗ s'))).inv ▷ b ⊗≫
    ((s ⊗ s') ⊗ a) ◁ (s ⊗ s') ◁ (β_ b (s ⊗ s')).inv ⊗≫ 𝟙 _

/-- The three hooks in their natural order. -/
theorem hookSlot_eq (a b c : C) : hookSlot ev a b c =
    𝟙 _ ⊗≫ hookPasses s s' a b ▷ c ⊗≫
      (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ hookBand ev c ⊗≫
        (hookBand ev a ⊗ₘ hookBand ev b) ▷ c ⊗≫ 𝟙 _ := by
  unfold hookSlot hookBands reverseBands reverseBandsInv hookPasses
  refine Eq.trans ?_ ((reversed_hooks_eq (hookBand ev a) (hookBand ev b) (hookBand ev c)).trans ?_)
    <;> monoidal

/-- A morphism of the last band and of what follows it, below the hooks. -/
theorem whiskerLeft_comp_hookSlot (a b c x : C) (φ : c ⊗ x ⟶ c ⊗ x) :
    ((((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (a ⊗ b)) ◁ φ ⊗≫ hookSlot ev a b c ▷ x =
      𝟙 _ ⊗≫ hookPasses s s' a b ▷ (c ⊗ x) ⊗≫
        (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ ((s ⊗ s') ◁ φ ⊗≫ hookBand ev c ▷ x) ⊗≫
        (hookBand ev a ⊗ₘ hookBand ev b) ▷ (c ⊗ x) ⊗≫ 𝟙 _ := by
  rw [hookSlot_eq]
  generalize hookPasses s s' a b = p
  calc _ = 𝟙 _ ⊗≫ (((((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (a ⊗ b)) ◁ φ ≫ p ▷ (c ⊗ x)) ⊗≫
        (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ hookBand ev c ▷ x ⊗≫
        (hookBand ev a ⊗ₘ hookBand ev b) ▷ (c ⊗ x) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A morphism of the last band and of what follows it, above the hooks. -/
theorem hookSlot_comp_whiskerLeft (a b c x : C) (φ : c ⊗ x ⟶ c ⊗ x) :
    hookSlot ev a b c ▷ x ⊗≫ (a ⊗ b) ◁ φ =
      𝟙 _ ⊗≫ hookPasses s s' a b ▷ (c ⊗ x) ⊗≫
        (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ (𝟙 ((s ⊗ s') ⊗ (c ⊗ x)) ⊗≫ hookBand ev c ▷ x ≫ φ) ⊗≫
        (hookBand ev a ⊗ₘ hookBand ev b) ▷ (c ⊗ x) ⊗≫ 𝟙 ((a ⊗ b) ⊗ (c ⊗ x)) := by
  rw [hookSlot_eq]
  generalize hookPasses s s' a b = p
  generalize hookBand ev a ⊗ₘ hookBand ev b = q
  calc _ = 𝟙 _ ⊗≫ p ▷ (c ⊗ x) ⊗≫
        (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ (𝟙 ((s ⊗ s') ⊗ (c ⊗ x)) ⊗≫ hookBand ev c ▷ x) ⊗≫
        (q ▷ (c ⊗ x) ≫ (a ⊗ b) ◁ φ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable (s s') in
/-- The object left of the gap in the last hook. -/
abbrev gapLeft (a b : C) : C :=
  (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ⊗ s

variable (s s') in
/-- Below the gap in the last hook. -/
def gapBelow (a b c x : C) :
    (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ ((a ⊗ (b ⊗ c)) ⊗ x) ⟶
      gapLeft s s' a b ⊗ (s' ⊗ (c ⊗ x)) :=
  𝟙 _ ⊗≫ hookPasses s s' a b ▷ (c ⊗ x) ⊗≫ 𝟙 _

/-- Above the gap in the last hook. -/
def gapAbove (a b c x : C) : gapLeft s s' a b ⊗ (s' ⊗ (c ⊗ x)) ⟶ (a ⊗ (b ⊗ c)) ⊗ x :=
  𝟙 _ ⊗≫ (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ (ev ▷ (c ⊗ x)) ⊗≫
    (hookBand ev a ⊗ₘ hookBand ev b) ▷ (c ⊗ x) ⊗≫ 𝟙 _

/-- A morphism below the hooks is a morphism in the gap. -/
theorem below_hookSlot_eq_gap (a b c x : C) (φ : c ⊗ x ⟶ c ⊗ x) :
    (((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ◁ (𝟙 ((a ⊗ (b ⊗ c)) ⊗ x) ⊗≫ (a ⊗ b) ◁ φ ⊗≫
        𝟙 ((a ⊗ (b ⊗ c)) ⊗ x)) ⊗≫ hookSlot ev a b c ▷ x =
      gapBelow s s' a b c x ≫
        gapLeft s s' a b ◁ (s' ◁ φ ⊗≫ clasp false s' c ▷ x ⊗≫ 𝟙 (s' ⊗ (c ⊗ x))) ≫
        gapAbove ev a b c x := by
  calc _ = 𝟙 _ ⊗≫ ((((s ⊗ s') ⊗ (s ⊗ s')) ⊗ (s ⊗ s')) ⊗ (a ⊗ b)) ◁ φ ⊗≫
        hookSlot ev a b c ▷ x := by monoidal
    _ = _ := by
        rw [whiskerLeft_comp_hookSlot]
        simp only [gapBelow, gapAbove]
        generalize (hookBand ev a ⊗ₘ hookBand ev b) = q
        simp only [hookBand]
        monoidal

/-- A morphism above the hooks is a morphism in the gap. -/
theorem above_hookSlot_eq_gap (a b c x : C) (φ : c ⊗ x ⟶ c ⊗ x) :
    (α_ _ _ _).inv ≫ hookSlot ev a b c ▷ x ≫
        (𝟙 ((a ⊗ (b ⊗ c)) ⊗ x) ⊗≫ (a ⊗ b) ◁ φ ⊗≫ 𝟙 ((a ⊗ (b ⊗ c)) ⊗ x)) =
      gapBelow s s' a b c x ≫
        gapLeft s s' a b ◁
          (𝟙 (s' ⊗ (c ⊗ x)) ⊗≫ clasp false s' c ▷ x ⊗≫ s' ◁ φ) ≫
        gapAbove ev a b c x := by
  calc _ = 𝟙 _ ⊗≫ (hookSlot ev a b c ▷ x ⊗≫ (a ⊗ b) ◁ φ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [hookSlot_comp_whiskerLeft]
        simp only [gapBelow, gapAbove]
        generalize hookPasses s s' a b = p
        generalize (hookBand ev a ⊗ₘ hookBand ev b) = q
        simp only [hookBand]
        calc _ = 𝟙 _ ⊗≫ p ▷ (c ⊗ x) ⊗≫ gapLeft s s' a b ◁ (𝟙 (s' ⊗ (c ⊗ x)) ⊗≫
              clasp false s' c ▷ x) ⊗≫
              (((s ⊗ s') ⊗ a) ⊗ ((s ⊗ s') ⊗ b)) ◁ (ev ▷ (c ⊗ x) ≫ 𝟙_ C ◁ φ) ⊗≫
              q ▷ (c ⊗ x) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal

end FiniteTypeFoundations.LinkedRings

end
