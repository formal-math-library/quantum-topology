import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Maps of a strand and an object, carried past a further object

In a braided category a map `h : V ⊗ Q ⟶ V' ⊗ Q'` gives a map
`V ⊗ (P ⊗ Q) ⟶ V' ⊗ (P ⊗ Q')` in which the strand `V` passes over `P`, meets `Q` by `h` and
returns the same way.  This operation is functorial and compatible with tensor products in each
of its arguments.

## Main results

* `CategoryTheory.BraidedCategory.conjLeft`: the operation.
* `conjLeft_tensor`: carrying past `P ⊗ P'` is carrying past `P'` and then past `P`.
* `conjLeft_conjLeft`: two such operations for two strands commute past the same object.
* `monodromy_tensor_right`: the double braiding of a strand with `P ⊗ Q` is the double braiding
  with `Q` carried past `P`, followed by the double braiding with `P`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The map `h` carried past `P`: the strand `V` crosses `P` by the braiding, meets `Q`
by `h`, and `V'` crosses back by the inverse braiding. -/
def conjLeft (P : C) {V V' Q Q' : C} (h : V ⊗ Q ⟶ V' ⊗ Q') : V ⊗ (P ⊗ Q) ⟶ V' ⊗ (P ⊗ Q') :=
  (α_ V P Q).inv ≫ (β_ V P).hom ▷ Q ≫ (α_ P V Q).hom ≫ P ◁ h ≫ (α_ P V' Q').inv ≫
    (β_ V' P).inv ▷ Q' ≫ (α_ V' P Q').hom

variable (P : C) {V V' V'' Q Q' Q'' : C}

/-- Carrying the identity past an object gives the identity. -/
@[simp]
theorem conjLeft_id : conjLeft P (𝟙 (V ⊗ Q)) = 𝟙 _ := by
  simp [conjLeft]

/-- Carrying past an object respects composition. -/
@[reassoc]
theorem conjLeft_comp (h : V ⊗ Q ⟶ V' ⊗ Q') (h' : V' ⊗ Q' ⟶ V'' ⊗ Q'') :
    conjLeft P (h ≫ h') = conjLeft P h ≫ conjLeft P h' := by
  simp [conjLeft]

/-- A map of the strand alone commutes with the braiding past an object. -/
theorem conjLeft_whiskerRight (f : V ⟶ V') : conjLeft P (f ▷ Q) = f ▷ (P ⊗ Q) := by
  have h : P ◁ f ≫ (β_ V' P).inv = (β_ V P).inv ≫ f ▷ P :=
    braiding_inv_naturality_right _ _
  calc conjLeft P (f ▷ Q)
      = 𝟙 _ ⊗≫ (β_ V P).hom ▷ Q ⊗≫ (P ◁ f ≫ (β_ V' P).inv) ▷ Q ⊗≫ 𝟙 _ := by
        simp only [conjLeft]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ V P).hom ≫ (β_ V P).inv) ▷ Q ⊗≫ f ▷ P ▷ Q ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- A map that does not touch the strand is carried to itself. -/
theorem conjLeft_whiskerLeft (g : Q ⟶ Q') : conjLeft P (V ◁ g) = V ◁ P ◁ g := by
  calc conjLeft P (V ◁ g)
      = 𝟙 _ ⊗≫ ((β_ V P).hom ▷ Q ≫ (P ⊗ V) ◁ g) ⊗≫ (β_ V P).inv ▷ Q' ⊗≫ 𝟙 _ := by
        simp only [conjLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ P) ◁ g ⊗≫ ((β_ V P).hom ≫ (β_ V P).inv) ▷ Q' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- Carrying past an object is natural in that object. -/
@[reassoc]
theorem conjLeft_naturality {P' : C} (g : P ⟶ P') (h : V ⊗ Q ⟶ V' ⊗ Q') :
    V ◁ g ▷ Q ≫ conjLeft P' h = conjLeft P h ≫ V' ◁ g ▷ Q' := by
  have e : g ▷ V' ≫ (β_ V' P').inv = (β_ V' P).inv ≫ V' ◁ g :=
    braiding_inv_naturality_left _ _
  calc V ◁ g ▷ Q ≫ conjLeft P' h
      = 𝟙 _ ⊗≫ (V ◁ g ≫ (β_ V P').hom) ▷ Q ⊗≫ P' ◁ h ⊗≫ (β_ V' P').inv ▷ Q' ⊗≫ 𝟙 _ := by
        simp only [conjLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V P).hom ▷ Q ⊗≫ (g ▷ (V ⊗ Q) ≫ P' ◁ h) ⊗≫ (β_ V' P').inv ▷ Q' ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_right]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V P).hom ▷ Q ⊗≫ P ◁ h ⊗≫ (g ▷ V' ≫ (β_ V' P').inv) ▷ Q' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [e]; simp only [conjLeft]; monoidal

/-- Carrying past the unit object changes nothing. -/
theorem conjLeft_unit (h : V ⊗ Q ⟶ V' ⊗ Q') :
    conjLeft (𝟙_ C) h = V ◁ (λ_ Q).hom ≫ h ≫ V' ◁ (λ_ Q').inv := by
  simp only [conjLeft, braiding_tensorUnit_right, braiding_inv_tensorUnit_right]
  monoidal

/-- Carrying past `P ⊗ P'` is carrying past `P'` and then past `P`. -/
theorem conjLeft_tensor (P' : C) (h : V ⊗ Q ⟶ V' ⊗ Q') :
    conjLeft (P ⊗ P') h = V ◁ (α_ P P' Q).hom ≫ conjLeft P (conjLeft P' h) ≫
      V' ◁ (α_ P P' Q').inv := by
  simp only [conjLeft, braiding_tensor_right_hom, braiding_tensor_right_inv, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

/-- A map of two strands and an object, carried past `P`. -/
def conjLeft₂ {U U' : C} (k : U ⊗ (V ⊗ Q) ⟶ U' ⊗ (V' ⊗ Q')) :
    U ⊗ (V ⊗ (P ⊗ Q)) ⟶ U' ⊗ (V' ⊗ (P ⊗ Q')) :=
  (α_ U V (P ⊗ Q)).inv ≫ conjLeft P ((α_ U V Q).hom ≫ k ≫ (α_ U' V' Q').inv) ≫
    (α_ U' V' (P ⊗ Q')).hom

variable {U U' U'' : C}

/-- Carrying two strands past an object respects composition. -/
@[reassoc]
theorem conjLeft₂_comp (k : U ⊗ (V ⊗ Q) ⟶ U' ⊗ (V' ⊗ Q'))
    (k' : U' ⊗ (V' ⊗ Q') ⟶ U'' ⊗ (V'' ⊗ Q'')) :
    conjLeft₂ P (k ≫ k') = conjLeft₂ P k ≫ conjLeft₂ P k' := by
  simp only [conjLeft₂, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← conjLeft_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- A map of the two strands alone commutes with the braiding past an object. -/
theorem conjLeft₂_whiskerRight (f : U ⊗ V ⟶ U' ⊗ V') :
    conjLeft₂ P ((α_ U V Q).inv ≫ f ▷ Q ≫ (α_ U' V' Q).hom) =
      (α_ U V (P ⊗ Q)).inv ≫ f ▷ (P ⊗ Q) ≫ (α_ U' V' (P ⊗ Q)).hom := by
  simp only [conjLeft₂, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
    conjLeft_whiskerRight]

/-- If only the inner strand meets `Q`, carrying both strands past `P` carries the inner one. -/
theorem whiskerLeft_conjLeft (h : V ⊗ Q ⟶ V' ⊗ Q') :
    U ◁ conjLeft P h = conjLeft₂ P (U ◁ h) := by
  symm
  simp only [conjLeft₂, conjLeft, braiding_tensor_left_hom, braiding_tensor_left_inv,
    comp_whiskerRight, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ U ◁ (β_ V P).hom ▷ Q ⊗≫ ((β_ U P).hom ▷ (V ⊗ Q) ≫ (P ⊗ U) ◁ h) ⊗≫
        (β_ U P).inv ▷ V' ▷ Q' ⊗≫ U ◁ (β_ V' P).inv ▷ Q' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (β_ V P).hom ▷ Q ⊗≫ U ◁ P ◁ h ⊗≫
          ((β_ U P).hom ≫ (β_ U P).inv) ▷ V' ▷ Q' ⊗≫ U ◁ (β_ V' P).inv ▷ Q' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- Carrying a map of the outer strand past `V` after carrying it past `P` is carrying both
strands past `P`. -/
theorem conjLeft_conjLeft (h : U ⊗ Q ⟶ U' ⊗ Q') :
    conjLeft V (conjLeft P h) = conjLeft₂ P (conjLeft V h) := by
  have e : conjLeft V h = ((α_ U V Q).inv ≫ (β_ U V).hom ▷ Q ≫ (α_ V U Q).hom) ≫ V ◁ h ≫
      ((α_ V U' Q').inv ≫ (β_ U' V).inv ▷ Q' ≫ (α_ U' V Q').hom) := by
    simp [conjLeft]
  rw [e, conjLeft₂_comp, conjLeft₂_comp, ← whiskerLeft_conjLeft, conjLeft₂_whiskerRight,
    conjLeft₂_whiskerRight, conjLeft]
  simp only [Category.assoc]

/-- The double braiding of a strand with `P ⊗ Q` is the double braiding with `Q` carried past
`P`, followed by the double braiding with `P`. -/
theorem monodromy_tensor_right :
    (β_ V (P ⊗ Q)).hom ≫ (β_ (P ⊗ Q) V).hom = conjLeft P ((β_ V Q).hom ≫ (β_ Q V).hom) ≫
      (α_ V P Q).inv ≫ ((β_ V P).hom ≫ (β_ P V).hom) ▷ Q ≫ (α_ V P Q).hom := by
  simp only [conjLeft, braiding_tensor_right_hom, braiding_tensor_left_hom, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]

/-- The double braiding of `U ⊗ V` with `Q`: first that of `V`, then that of `U` carried past
`V`. -/
theorem monodromy_tensor_left :
    (α_ U V Q).inv ≫ ((β_ (U ⊗ V) Q).hom ≫ (β_ Q (U ⊗ V)).hom) ≫ (α_ U V Q).hom =
      U ◁ ((β_ V Q).hom ≫ (β_ Q V).hom) ≫ conjLeft V ((β_ U Q).hom ≫ (β_ Q U).hom) := by
  have e : (α_ U Q V).inv ≫ (β_ (U ⊗ Q) V).hom = U ◁ (β_ Q V).hom ≫ (α_ U V Q).inv ≫
      (β_ U V).hom ▷ Q ≫ (α_ V U Q).hom := by
    simp only [braiding_tensor_left_hom, Iso.inv_hom_id_assoc]
  have n : ((β_ U Q).hom ≫ (β_ Q U).hom) ▷ V ≫ (β_ (U ⊗ Q) V).hom =
      (β_ (U ⊗ Q) V).hom ≫ V ◁ ((β_ U Q).hom ≫ (β_ Q U).hom) := braiding_naturality_left _ _
  calc (α_ U V Q).inv ≫ ((β_ (U ⊗ V) Q).hom ≫ (β_ Q (U ⊗ V)).hom) ≫ (α_ U V Q).hom
      = U ◁ (β_ V Q).hom ≫ (α_ U Q V).inv ≫ (((β_ U Q).hom ≫ (β_ Q U).hom) ▷ V) ≫
          (α_ U Q V).hom ≫ U ◁ (β_ Q V).hom := by
        simp only [braiding_tensor_left_hom, braiding_tensor_right_hom, comp_whiskerRight,
          Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
          Category.comp_id]
    _ = U ◁ (β_ V Q).hom ≫ (α_ U Q V).inv ≫ (β_ (U ⊗ Q) V).hom ≫
          V ◁ ((β_ U Q).hom ≫ (β_ Q U).hom) ≫ (β_ (U ⊗ Q) V).inv ≫ (α_ U Q V).hom ≫
          U ◁ (β_ Q V).hom := by rw [← reassoc_of% n, Iso.hom_inv_id_assoc]
    _ = _ := by
        rw [reassoc_of% e]
        simp only [conjLeft, braiding_tensor_left_inv, MonoidalCategory.whiskerLeft_comp,
          Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom, Category.comp_id]

end CategoryTheory.BraidedCategory
