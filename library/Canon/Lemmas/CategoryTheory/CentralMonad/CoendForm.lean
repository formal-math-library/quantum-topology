/-
The defining equations of the central monad in terms of dinatural families.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.CoendBridge
import Canon.Lemmas.CategoryTheory.CentralMonad.Fusion

/-!
# The central monad in terms of dinatural families

For a universal dinatural family `i Y : Yᘁ ⊗ V ⊗ Y ⟶ T` the conjugation coend has the family
`bend i`. Here the defining equations of the unit, of the multiplication and of the comonoidal
maps of the central monad are translated from the families `i` to the families `bend i`.

* `CentralMonad.comp_eq_iff_bend`: an equation `i Y ≫ g = h Y` in bent form.
* `CentralMonad.comulFamily_eq_bend`, `CentralMonad.counitFamily_eq_bend`: `Z₂` and `Z₀`.
* `CentralMonad.eq_iff_doubleBend`: the equation of the multiplication in bent form.
* `CentralMonad.inclusion_bend`: the unit.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coevaluation of a tensor product is the nested one, up to `rightDualTensorIso`. -/
theorem coevaluation_tensor (X Y : C) [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)] :
    η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      (η_ X (Xᘁ : C) ⊗≫ X ◁ η_ Y (Yᘁ : C) ▷ (Xᘁ : C) ⊗≫ 𝟙 _) ≫
        (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv := by
  have h : η_ (X ⊗ Y) ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv =
      η_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) ≫ 𝟙 (X ⊗ Y) ▷ ((X ⊗ Y)ᘁ : C) :=
    @coevaluation_comp_rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y) inferInstance
      { rightDual := (Yᘁ : C) ⊗ (Xᘁ : C) } (𝟙 (X ⊗ Y))
  rw [id_whiskerRight, Category.comp_id, ExactPairing.tensor_coevaluation] at h
  rw [← h]
  monoidal

variable [RightRigidCategory C] {V W T T' : C}

/-- An equation between a composite with a family and another family, in bent form. -/
theorem comp_eq_iff_bend (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)
    (h : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) (g : T ⟶ W) (Y : C) :
    i Y ≫ g = h Y ↔ bend i Y ≫ Y ◁ g = bend h Y := by
  dsimp only [bend]
  rw [← tensorLeftHomEquiv_naturality, Equiv.apply_eq_iff_eq]

/-- The family of `Z₂` written with two universal dinatural families, in bent form. -/
theorem comulFamily_eq_bend (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)
    (i' : ∀ Y : C, (Yᘁ : C) ⊗ W ⊗ Y ⟶ T') (Y : C) :
    bend (V := V ⊗ W)
        (fun Y => 𝟙 _ ⊗≫ (Yᘁ : C) ◁ V ◁ η_ Y (Yᘁ : C) ▷ (W ⊗ Y) ⊗≫ (i Y ⊗ₘ i' Y)) Y =
      (α_ V W Y).hom ≫ V ◁ bend i' Y ≫ (α_ V Y T').inv ≫ bend i Y ▷ T' ≫
        (α_ Y T T').hom := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [MonoidalCategory.tensorHom_def']
  symm
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ Y (Yᘁ : C) ▷ (W ⊗ Y) ⊗≫
          (𝟙_ C ◁ ((V ⊗ Y) ◁ i' Y) ≫ η_ Y (Yᘁ : C) ▷ ((V ⊗ Y) ⊗ T')) ⊗≫ Y ◁ i Y ▷ T' := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (V ◁ η_ Y (Yᘁ : C) ▷ (W ⊗ Y)) ≫
          η_ Y (Yᘁ : C) ▷ (V ⊗ (Y ⊗ (Yᘁ : C)) ⊗ W ⊗ Y)) ⊗≫
            (Y ⊗ (Yᘁ : C)) ◁ ((V ⊗ Y) ◁ i' Y) ⊗≫ Y ◁ i Y ▷ T' := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The family of `Z₀`, the evaluations, in bent form. -/
theorem counitFamily_eq_bend (Y : C) :
    bend (V := 𝟙_ C) (fun Y => (Yᘁ : C) ◁ (λ_ Y).hom ≫ ε_ Y (Yᘁ : C)) Y =
      (λ_ Y).hom ≫ (ρ_ Y).inv := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y (Yᘁ : C) ▷ Y ⊗≫ Y ◁ ε_ Y (Yᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Transposition commutes with precomposition. -/
theorem tensorLeftHomEquiv_whiskerLeft_comp {A B X W : C} (f : A ⟶ X)
    (k : (Bᘁ : C) ⊗ X ⟶ W) :
    tensorLeftHomEquiv A B (Bᘁ : C) W ((Bᘁ : C) ◁ f ≫ k) =
      f ≫ tensorLeftHomEquiv X B (Bᘁ : C) W k := by
  rw [← Equiv.eq_symm_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- The family of the multiplication in bent form: bending twice the composite of two families is
the composite of the two bent families. -/
theorem doubleBend_eq (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)
    (j : ∀ Y : C, (Yᘁ : C) ⊗ T ⊗ Y ⟶ T') (g : T' ⟶ W) (Z U : C) :
    tensorLeftHomEquiv ((V ⊗ Z) ⊗ U) Z (Zᘁ : C) (U ⊗ W)
        (tensorLeftHomEquiv ((Zᘁ : C) ⊗ (V ⊗ Z) ⊗ U) U (Uᘁ : C) W
          ((Uᘁ : C) ◁ ((α_ (Zᘁ : C) (V ⊗ Z) U).inv ≫ i Z ▷ U) ≫ j U ≫ g)) =
      bend i Z ▷ U ≫ (α_ Z T U).hom ≫ Z ◁ (bend j U ≫ U ◁ g) := by
  rw [bend_whiskerRight_comp]
  congr 1
  rw [← Category.assoc (α_ (Zᘁ : C) (V ⊗ Z) U).inv, tensorLeftHomEquiv_whiskerLeft_comp,
    tensorLeftHomEquiv_naturality]
  rfl

/-- The family at a tensor product, composed with the isomorphism `Uᘁ ⊗ Zᘁ ≅ (Z ⊗ U)ᘁ` and bent
twice, is the bent family at the tensor product. -/
theorem doubleBend_tensor (h : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) (Z U : C) :
    tensorLeftHomEquiv ((V ⊗ Z) ⊗ U) Z (Zᘁ : C) (U ⊗ W)
        (tensorLeftHomEquiv ((Zᘁ : C) ⊗ (V ⊗ Z) ⊗ U) U (Uᘁ : C) W
          (𝟙 _ ⊗≫ (rightDualTensorIso Z U).inv ▷ (V ⊗ Z ⊗ U) ≫ h (Z ⊗ U))) =
      (α_ V Z U).hom ≫ bend h (Z ⊗ U) ≫ (α_ Z U W).hom := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [coevaluation_tensor Z U]
  monoidal

/-- The equation `i^{T}_U ∘ i^V_Z` followed by `g` equals the family at `Z ⊗ U`, in bent form. -/
theorem eq_iff_doubleBend (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T)
    (j : ∀ Y : C, (Yᘁ : C) ⊗ T ⊗ Y ⟶ T') (h : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ W) (g : T' ⟶ W)
    (Z U : C) :
    (Uᘁ : C) ◁ ((α_ (Zᘁ : C) (V ⊗ Z) U).inv ≫ i Z ▷ U) ≫ j U ≫ g =
        𝟙 _ ⊗≫ (rightDualTensorIso Z U).inv ▷ (V ⊗ Z ⊗ U) ≫ h (Z ⊗ U) ↔
      bend i Z ▷ U ≫ (α_ Z T U).hom ≫ Z ◁ (bend j U ≫ U ◁ g) =
        (α_ V Z U).hom ≫ bend h (Z ⊗ U) ≫ (α_ Z U W).hom := by
  rw [← doubleBend_eq, ← doubleBend_tensor, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]

/-- The inclusion in terms of the dinatural family: its component at the unit object. -/
theorem inclusion_bend (i : ∀ Y : C, (Yᘁ : C) ⊗ V ⊗ Y ⟶ T) :
    (ρ_ V).inv ≫ bend i (𝟙_ C) ≫ (λ_ T).hom =
      𝟙 _ ⊗≫ (η_ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≫ (λ_ _).hom) ▷
        (V ⊗ 𝟙_ C) ≫ i (𝟙_ C) := by
  dsimp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  monoidal

end CategoryTheory.CentralMonad
