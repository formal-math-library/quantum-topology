/-
Strands that come to a place of a row and return.
-/
import Canon.Anyon.MeasurementOnly.Points

/-!
# Strands that visit a row

A strand comes from the left behind a row of objects to one of them, meets it and goes back.  If two
neighbours of the row are exchanged, it visits the same object as before.  When this object has
moved to the right in front of its neighbour, the strand has to go around the neighbour.

## Main definitions

* `DefectTQFT.RTDefect.visit f l p`: a strand that meets the object at the place `p` by `f`.

## Main results

* `DefectTQFT.RTDefect.visit_crossAt`, `DefectTQFT.RTDefect.visit_crossAt_self`: two neighbours are
  exchanged.
-/

open CategoryTheory MonoidalCategory Anyon

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' A'' : C}

/-- A strand from the left meets the first object of a row. -/
def meetFirst (R : C) {X X' : C} (f : A ⊗ X ⟶ A' ⊗ X') : A ⊗ X ⊗ R ⟶ A' ⊗ X' ⊗ R :=
  (α_ A X R).inv ≫ f ▷ R ≫ (α_ A' X' R).hom

theorem meetFirst_id (R X : C) : meetFirst R (𝟙 (A ⊗ X)) = 𝟙 _ := by
  simp [meetFirst]

theorem meetFirst_comp (R : C) {X X' X'' : C} (f : A ⊗ X ⟶ A' ⊗ X') (g : A' ⊗ X' ⟶ A'' ⊗ X'') :
    meetFirst R (f ≫ g) = meetFirst R f ≫ meetFirst R g := by
  simp [meetFirst]

theorem meetFirst_whiskerLeft {R R' X X' : C} (f : A ⊗ X ⟶ A' ⊗ X') (k : R ⟶ R') :
    meetFirst R f ≫ A' ◁ X' ◁ k = A ◁ X ◁ k ≫ meetFirst R' f := by
  calc _ = 𝟙 _ ⊗≫ (f ▷ R ≫ (A' ⊗ X') ◁ k) ⊗≫ 𝟙 _ := by rw [meetFirst]; monoidal
    _ = _ := by rw [← whisker_exchange, meetFirst]; monoidal

variable [BraidedCategory C]

/-- A strand from the left passes `X` behind, before `g` and after it. -/
def passBehind (X : C) {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') : A ⊗ X ⊗ R ⟶ A' ⊗ X ⊗ R' :=
  (α_ A X R).inv ≫ (β_ X A).inv ▷ R ≫ (α_ X A R).hom ≫ X ◁ g ≫ (α_ X A' R').inv ≫
    (β_ X A').hom ▷ R' ≫ (α_ A' X R').hom

theorem passBehind_id (X R : C) : passBehind X (𝟙 (A ⊗ R)) = 𝟙 _ := by
  simp [passBehind, ← comp_whiskerRight_assoc]

theorem passBehind_comp (X : C) {R R' R'' : C} (g : A ⊗ R ⟶ A' ⊗ R') (h : A' ⊗ R' ⟶ A'' ⊗ R'') :
    passBehind X (g ≫ h) = passBehind X g ≫ passBehind X h := by
  simp [passBehind, ← comp_whiskerRight_assoc]

theorem passBehind_whiskerLeft (X : C) {R R' : C} (k : R ⟶ R') :
    passBehind X (A ◁ k) = A ◁ X ◁ k := by
  have h : (β_ X A).inv ▷ R ≫ (X ⊗ A) ◁ k = (A ⊗ X) ◁ k ≫ (β_ X A).inv ▷ R' :=
    (whisker_exchange _ _).symm
  calc _ = 𝟙 _ ⊗≫ ((β_ X A).inv ▷ R ≫ (X ⊗ A) ◁ k) ⊗≫ (β_ X A).hom ▷ R' ⊗≫ 𝟙 _ := by
        rw [passBehind]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ X) ◁ k ⊗≫ ((β_ X A).inv ≫ (β_ X A).hom) ▷ R' ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- The object that is passed may be changed before or after. -/
theorem whiskerRight_passBehind {X X' : C} (h : X ⟶ X') {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') :
    A ◁ h ▷ R ≫ passBehind X' g = passBehind X g ≫ A' ◁ h ▷ R' := by
  have h₁ : A ◁ h ≫ (β_ X' A).inv = (β_ X A).inv ≫ h ▷ A :=
    BraidedCategory.braiding_inv_naturality_right A h
  have h₂ : h ▷ A' ≫ (β_ X' A').hom = (β_ X A').hom ≫ A' ◁ h :=
    BraidedCategory.braiding_naturality_left h A'
  calc _ = 𝟙 _ ⊗≫ (A ◁ h ≫ (β_ X' A).inv) ▷ R ⊗≫ X' ◁ g ⊗≫ (β_ X' A').hom ▷ R' ⊗≫ 𝟙 _ := by
        rw [passBehind]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X A).inv ▷ R ⊗≫ (h ▷ (A ⊗ R) ≫ X' ◁ g) ⊗≫ (β_ X' A').hom ▷ R' ⊗≫ 𝟙 _ := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X A).inv ▷ R ⊗≫ X ◁ g ⊗≫ (h ▷ A' ≫ (β_ X' A').hom) ▷ R' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h₂, passBehind]; monoidal

/-- Two objects are passed one after the other. -/
theorem passBehind_tensor (X Y : C) {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') :
    passBehind X (passBehind Y g) =
      A ◁ (α_ X Y R).inv ≫ passBehind (X ⊗ Y) g ≫ A' ◁ (α_ X Y R').hom := by
  simp only [passBehind, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_left_inv]
  monoidal

/-- A strand `A` comes from the left behind a row to the place `p`, meets the object there by `f`
and returns to the left as `A'`. -/
def visit (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) :
    ∀ (l : List C) (_ : ℕ), A ⊗ chargeTensor l ⟶ A' ⊗ chargeTensor l
  | [], _ => f (𝟙_ C)
  | X :: l, 0 => meetFirst (chargeTensor l) (f X)
  | X :: l, p + 1 => passBehind X (visit f l p)

theorem visit_id : ∀ (l : List C) (p : ℕ), visit (fun X => 𝟙 (A ⊗ X)) l p = 𝟙 _
  | [], _ => rfl
  | X :: _, 0 => meetFirst_id _ X
  | X :: l, p + 1 => (congrArg (passBehind X) (visit_id l p)).trans (passBehind_id _ _)

theorem visit_comp (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) (g : ∀ X : C, A' ⊗ X ⟶ A'' ⊗ X) :
    ∀ (l : List C) (p : ℕ), visit (fun X => f X ≫ g X) l p = visit f l p ≫ visit g l p
  | [], _ => rfl
  | _ :: _, 0 => meetFirst_comp _ _ _
  | X :: l, p + 1 => (congrArg (passBehind X) (visit_comp f g l p)).trans (passBehind_comp _ _ _)

/-! ### Exchanges -/

/-- A strand goes once around an object. -/
def roundOne (A X : C) : A ⊗ X ≅ A ⊗ X :=
  β_ A X ≪≫ β_ X A

/-- The exchange of two neighbours in front of an object. -/
private abbrev crossFirst (X Y R : C) : X ⊗ Y ⊗ R ⟶ Y ⊗ X ⊗ R :=
  (α_ X Y R).inv ≫ (β_ X Y).hom ▷ R ≫ (α_ Y X R).hom

private theorem passBehind_crossFirst (X Y : C) {R R' : C} (g : A ⊗ R ⟶ A' ⊗ R') :
    passBehind X (passBehind Y g) ≫ A' ◁ crossFirst X Y R' =
      A ◁ crossFirst X Y R ≫ passBehind Y (passBehind X g) := by
  have h := whiskerRight_passBehind (β_ X Y).hom g
  simp only [crossFirst, passBehind_tensor, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whiskerLeft_comp_assoc A' (α_ X Y R').hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    ← reassoc_of% h, ← whiskerLeft_comp_assoc A (α_ Y X R).hom, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

/-- The second object moves to the front, behind the first one. -/
private theorem passBehind_meetFirst_crossFirst (X Y R : C) (f : A ⊗ Y ⟶ A' ⊗ Y) :
    passBehind X (meetFirst R f) ≫ A' ◁ crossFirst X Y R =
      A ◁ crossFirst X Y R ≫ meetFirst (X ⊗ R) f := by
  have h := BraidedCategory.braiding_naturality_right X f
  rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom] at h
  calc _ = 𝟙 _ ⊗≫ (β_ X A).inv ▷ (Y ⊗ R) ⊗≫ (X ◁ f ≫ (α_ X A' Y).inv ≫ (β_ X A').hom ▷ Y ≫
          (α_ A' X Y).hom ≫ A' ◁ (β_ X Y).hom ≫ (α_ A' Y X).inv) ▷ R ⊗≫ 𝟙 _ := by
        simp only [passBehind, meetFirst, crossFirst]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X A).inv ≫ (β_ X A).hom) ▷ (Y ⊗ R) ⊗≫ A ◁ (β_ X Y).hom ▷ R ⊗≫
          f ▷ X ▷ R ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = _ := by rw [Iso.inv_hom_id, meetFirst, crossFirst]; monoidal

/-- The first object moves to the second place, in front of the other one. -/
private theorem meetFirst_crossFirst (X Y R : C) (f : A ⊗ X ⟶ A' ⊗ X) :
    meetFirst (Y ⊗ R) f ≫ A' ◁ crossFirst X Y R =
      A ◁ crossFirst X Y R ≫ meetFirst (X ⊗ R) (roundOne A Y).hom ≫ passBehind Y (meetFirst R f) ≫
        meetFirst (X ⊗ R) (roundOne A' Y).inv := by
  have h := BraidedCategory.braiding_naturality_left f Y
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom] at h
  symm
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ X Y).hom ▷ R ⊗≫ ((β_ A Y).hom ≫ (β_ Y A).hom ≫ (β_ Y A).inv) ▷ (X ⊗ R) ⊗≫
          Y ◁ f ▷ R ⊗≫ ((β_ Y A').hom ≫ (β_ Y A').inv ≫ (β_ A' Y).inv) ▷ (X ⊗ R) ⊗≫ 𝟙 _ := by
        simp only [passBehind, meetFirst, crossFirst, roundOne, Iso.trans_hom, Iso.trans_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((α_ A X Y).hom ≫ A ◁ (β_ X Y).hom ≫ (α_ A Y X).inv ≫ (β_ A Y).hom ▷ X ≫
          (α_ Y A X).hom ≫ Y ◁ f) ▷ R ⊗≫ (β_ A' Y).inv ▷ (X ⊗ R) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id, Iso.hom_inv_id_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ f ▷ (Y ⊗ R) ⊗≫ A' ◁ (β_ X Y).hom ▷ R ⊗≫
          ((β_ A' Y).hom ≫ (β_ A' Y).inv) ▷ (X ⊗ R) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc] at h ⊢
        rw [← h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id, meetFirst, crossFirst]; monoidal

/-- Two neighbours in a row are exchanged, and the first one is visited. -/
theorem visit_crossAt_self (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) : ∀ (i : ℕ) (l : List C)
    (_ : i + 1 < l.length), visit f l i ≫ A' ◁ (crossAt i l).hom =
      A ◁ (crossAt i l).hom ≫ visit (fun X => (roundOne A X).hom) (swapAt i l) i ≫
        visit f (swapAt i l) (i + 1) ≫ visit (fun X => (roundOne A' X).inv) (swapAt i l) i
  | 0, X :: Y :: l, _ => meetFirst_crossFirst X Y (chargeTensor l) (f X)
  | i + 1, X :: l, h => by
    have ih := congrArg (passBehind X) (visit_crossAt_self f i l (by simpa using h))
    simp only [passBehind_comp, passBehind_whiskerLeft] at ih
    exact ih
  | 0, [], h => absurd h (by simp)
  | 0, [_], h => absurd h (by simp)
  | i + 1, [], h => absurd h (by simp)

/-- Two neighbours in a row are exchanged, and another object than the first one is visited. -/
theorem visit_crossAt (f : ∀ X : C, A ⊗ X ⟶ A' ⊗ X) : ∀ (i : ℕ) (l : List C)
    (_ : i + 1 < l.length) (p : ℕ) (_ : p ≠ i), visit f l p ≫ A' ◁ (crossAt i l).hom =
      A ◁ (crossAt i l).hom ≫ visit f (swapAt i l) (Equiv.swap i (i + 1) p)
  | 0, X :: Y :: l, _, 0, h => absurd rfl h
  | 0, X :: Y :: l, _, 1, _ => passBehind_meetFirst_crossFirst X Y (chargeTensor l) (f Y)
  | 0, X :: Y :: l, _, p + 2, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact passBehind_crossFirst X Y (visit f l p)
  | i + 1, X :: l, _, 0, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    exact meetFirst_whiskerLeft (f X) (crossAt i l).hom
  | i + 1, X :: l, h, p + 1, hp => by
    have ih := congrArg (passBehind X) (visit_crossAt f i l (by simpa using h) p (by omega))
    simp only [passBehind_comp, passBehind_whiskerLeft] at ih
    have hs : Equiv.swap (i + 1) (i + 1 + 1) (p + 1) = Equiv.swap i (i + 1) p + 1 := by
      simp only [Equiv.swap_apply_def, Nat.add_right_cancel_iff]
      split_ifs <;> rfl
    rw [hs]
    exact ih
  | 0, [], h, _, _ => absurd h (by simp)
  | 0, [_], h, _, _ => absurd h (by simp)
  | i + 1, [], h, _, _ => absurd h (by simp)

end DefectTQFT.RTDefect
