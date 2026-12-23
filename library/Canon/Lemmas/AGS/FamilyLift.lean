import Canon.Lemmas.AGS.MatrixAction

/-!
# Families of operators on a product of two objects

A family on `W` gives one on `W ⊗ Y`, and a family on `Y` gives one on `W ⊗ Y` with the strand
carried past `W`.  Both constructions keep the exchange relations, and a family of the first
kind commutes with one of the second.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory

namespace AGS

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The exchange relation of two families of operators with the correction `q`. -/
def OperatorExchange {W : C} (q : ∀ U V : C, U ⊗ V ⟶ U ⊗ V)
    (φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) : Prop :=
  ∀ U V : C, U ◁ φ V ≫ conjLeft V (ψ U) =
    conjLeft V (ψ U) ≫ (α_ U V W).inv ≫ q U V ▷ W ≫ (α_ U V W).hom ≫ U ◁ φ V

variable {W Y : C}

/-- A map on `V ⊗ W` extended by a factor on the right. -/
abbrev extendRight (Y : C) {V : C} (h : V ⊗ W ⟶ V ⊗ W) : V ⊗ (W ⊗ Y) ⟶ V ⊗ (W ⊗ Y) :=
  (α_ V W Y).inv ≫ h ▷ Y ≫ (α_ V W Y).hom

/-- Carrying past an object commutes with extending on the right. -/
theorem conjLeft_extendRight (U V : C) (h : U ⊗ W ⟶ U ⊗ W) :
    conjLeft V (extendRight Y h) = U ◁ (α_ V W Y).inv ≫ (α_ U (V ⊗ W) Y).inv ≫
      conjLeft V h ▷ Y ≫ (α_ U (V ⊗ W) Y).hom ≫ U ◁ (α_ V W Y).hom := by
  simp only [conjLeft, comp_whiskerRight]
  monoidal

/-- A family extended on the right is multiplicative. -/
theorem IsActionFamily.extendRight {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) :
    IsActionFamily fun V => AGS.extendRight Y (φ V) where
  natural f := by
    simp only [AGS.extendRight]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hφ.natural,
      comp_whiskerRight_assoc, associator_naturality_left]
    simp
  tensor U V := by
    rw [conjLeft_extendRight]
    simp only [AGS.extendRight, hφ.tensor, comp_whiskerRight]
    monoidal
  unit := by simp [AGS.extendRight, hφ.unit]

/-- A family carried past an object is multiplicative. -/
theorem IsActionFamily.conjLeft {φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W} (hφ : IsActionFamily φ) (Y : C) :
    IsActionFamily fun V => BraidedCategory.conjLeft Y (φ V) where
  natural f := by
    rw [← conjLeft_whiskerRight Y f, ← conjLeft_comp,
      hφ.natural, conjLeft_comp]
  tensor U V := by
    rw [hφ.tensor, conjLeft_conjLeft, whiskerLeft_conjLeft, ← conjLeft₂_comp, conjLeft₂]
    simp
  unit := by rw [hφ.unit, conjLeft_id]

variable {q : ∀ U V : C, U ⊗ V ⟶ U ⊗ V} {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- Extending on the right keeps an exchange relation. -/
theorem OperatorExchange.extendRight (h : OperatorExchange q φ ψ) (Y : C) :
    OperatorExchange q (fun V => AGS.extendRight Y (φ V)) fun V => AGS.extendRight Y (ψ V) :=
  fun U V => by
  rw [conjLeft_extendRight]
  simp only [AGS.extendRight]
  calc _ = 𝟙 _ ⊗≫ (U ◁ φ V ≫ BraidedCategory.conjLeft V (ψ U)) ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h U V]; monoidal

/-- Carrying past an object keeps an exchange relation. -/
theorem OperatorExchange.conjLeft (h : OperatorExchange q φ ψ) (Y : C) :
    OperatorExchange q (fun V => BraidedCategory.conjLeft Y (φ V))
      fun V => BraidedCategory.conjLeft Y (ψ V) := fun U V => by
  rw [conjLeft_conjLeft, whiskerLeft_conjLeft, ← conjLeft₂_comp, h U V,
    ← reassoc_of% (conjLeft₂_whiskerRight Y (q U V) (Q := W)),
    ← conjLeft₂_comp, ← conjLeft₂_comp]
  simp

/-- A family of the left factor and a family of the right factor commute. -/
theorem operatorExchange_extendRight_conjLeft (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W)
    (ψ : ∀ V : C, V ⊗ Y ⟶ V ⊗ Y) :
    OperatorExchange (fun U V => 𝟙 (U ⊗ V)) (fun V => extendRight Y (φ V))
      fun V => conjLeft W (ψ V) := fun U V => by
  have ht : conjLeft V (conjLeft W (ψ U)) = U ◁ (α_ V W Y).inv ≫ conjLeft (V ⊗ W) (ψ U) ≫
      U ◁ (α_ V W Y).hom := by
    rw [conjLeft_tensor]
    simp
  rw [ht]
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, extendRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
  rw [conjLeft_naturality_assoc]

end AGS
