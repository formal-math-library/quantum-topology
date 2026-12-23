/-
The nested pairing of powers of the coend of a modular category.
-/
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.Shimizu.Consequences
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Modular

/-!
# The nested pairing of powers of the coend

A pairing `w` of an object `F` with itself pairs the power `F ^ n` with the power in the opposite
order, the innermost factors first. If `w` is non-degenerate every form on `Z ⊗ F ^ n` is this
pairing after a morphism on `Z`. In a modular category the linking pairing of the coend is
non-degenerate.

## Main definitions

* `DefectTQFT.HandlebodyModel.nestedPower`: the power in the opposite order.
* `DefectTQFT.HandlebodyModel.nestedPairing`: the pairing.

## Main results

* `DefectTQFT.HandlebodyModel.exists_nestedPairing_eq`: every form is a pairing with a morphism.
* `DefectTQFT.HandlebodyModel.exists_coendPairing`: the non-degenerate pairing of the coend.
-/

open CategoryTheory MonoidalCategory
open TensorCat

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The power of `F` in the opposite order. -/
def nestedPower (F : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => F ⊗ nestedPower F n

/-- The pairing of the opposite power with the power, the innermost factors first. -/
def nestedPairing {F : C} (w : F ⊗ F ⟶ 𝟙_ C) :
    (n : ℕ) → nestedPower F n ⊗ GluingPattern.tensorPow F n ⟶ 𝟙_ C
  | 0 => (λ_ (𝟙_ C)).hom
  | n + 1 => (α_ F (nestedPower F n) (GluingPattern.tensorPow F n ⊗ F)).hom ≫
      F ◁ ((α_ (nestedPower F n) (GluingPattern.tensorPow F n) F).inv ≫
        nestedPairing w n ▷ F ≫ (λ_ F).hom) ≫ w

variable [RightRigidCategory C]

/-- A form with `F` on its right is a non-degenerate pairing after a morphism. -/
theorem exists_comp_pairing {F : C} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsNondegeneratePairing w) {V : C}
    (Ω : V ⊗ F ⟶ 𝟙_ C) : ∃ a : V ⟶ F, a ▷ F ≫ w = Ω := by
  have : IsIso (pairingTranspose w) := hw
  refine ⟨(tensorRightHomEquiv V F (Fᘁ : C) (𝟙_ C) Ω ≫ (λ_ _).hom) ≫
    inv (pairingTranspose w), ?_⟩
  refine (congrArg (_ ≫ ·) (pairingTranspose_whiskerRight_comp_evaluation w).symm).trans ?_
  rw [← comp_whiskerRight_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  conv_rhs => rw [← (tensorRightHomEquiv V F (Fᘁ : C) (𝟙_ C)).symm_apply_apply Ω]
  generalize tensorRightHomEquiv V F (Fᘁ : C) (𝟙_ C) Ω = b
  simp [tensorRightHomEquiv]
  monoidal

/-- **Every form is the nested pairing after a morphism.** -/
theorem exists_nestedPairing_eq {F : C} {w : F ⊗ F ⟶ 𝟙_ C} (hw : IsNondegeneratePairing w) :
    ∀ (n : ℕ) (Z : C) (ψ : Z ⊗ GluingPattern.tensorPow F n ⟶ 𝟙_ C),
      ∃ x : Z ⟶ nestedPower F n, x ▷ GluingPattern.tensorPow F n ≫ nestedPairing w n = ψ
  | 0, Z, ψ => ⟨(ρ_ Z).inv ≫ ψ, by
      have key : ∀ f : Z ⊗ 𝟙_ C ⟶ 𝟙_ C, ((ρ_ Z).inv ≫ f) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = f :=
        fun f => by
        simp [unitors_equal]
      exact key ψ⟩
  | n + 1, Z, ψ => by
    obtain ⟨ψ, rfl⟩ : ∃ φ : Z ⊗ (GluingPattern.tensorPow F n ⊗ F) ⟶ 𝟙_ C, φ = ψ := ⟨ψ, rfl⟩
    obtain ⟨a, ha⟩ := exists_comp_pairing hw ((α_ Z (GluingPattern.tensorPow F n) F).hom ≫ ψ)
    obtain ⟨x, hx⟩ := exists_nestedPairing_eq hw n ((Fᘁ : C) ⊗ Z)
      ((α_ (Fᘁ : C) Z (GluingPattern.tensorPow F n)).hom ≫ (Fᘁ : C) ◁ a ≫ ε_ F (Fᘁ : C))
    refine ⟨(λ_ Z).inv ≫ η_ F (Fᘁ : C) ▷ Z ≫ (α_ F (Fᘁ : C) Z).hom ≫ F ◁ x, ?_⟩
    change _ ≫ (α_ F (nestedPower F n) (GluingPattern.tensorPow F n ⊗ F)).hom ≫ _ ≫ w = ψ
    calc _ = (α_ Z (GluingPattern.tensorPow F n) F).inv ≫
          ((λ_ (Z ⊗ GluingPattern.tensorPow F n)).inv ≫
            η_ F (Fᘁ : C) ▷ (Z ⊗ GluingPattern.tensorPow F n) ⊗≫
            F ◁ (x ▷ GluingPattern.tensorPow F n ≫ nestedPairing w n) ⊗≫ 𝟙 F) ▷ F ≫ w := by
          simp only [monoidalComp]
          monoidal
      _ = (α_ Z (GluingPattern.tensorPow F n) F).inv ≫
          ((λ_ (Z ⊗ GluingPattern.tensorPow F n)).inv ≫
            η_ F (Fᘁ : C) ▷ (Z ⊗ GluingPattern.tensorPow F n) ⊗≫
            (F ◁ (Fᘁ : C) ◁ a ⊗≫ F ◁ ε_ F (Fᘁ : C)) ⊗≫ 𝟙 F) ▷ F ≫ w := by
          rw [hx]
          simp only [monoidalComp]
          monoidal
      _ = (α_ Z (GluingPattern.tensorPow F n) F).inv ≫
          ((λ_ (Z ⊗ GluingPattern.tensorPow F n)).inv ≫
            (η_ F (Fᘁ : C) ▷ (Z ⊗ GluingPattern.tensorPow F n) ≫ (F ⊗ (Fᘁ : C)) ◁ a) ⊗≫
            F ◁ ε_ F (Fᘁ : C) ⊗≫ 𝟙 F) ▷ F ≫ w := by
          simp only [monoidalComp]
          monoidal
      _ = (α_ Z (GluingPattern.tensorPow F n) F).inv ≫
          (a ⊗≫ (η_ F (Fᘁ : C) ▷ F ⊗≫ F ◁ ε_ F (Fᘁ : C)) ⊗≫ 𝟙 F) ▷ F ≫ w := by
          rw [← whisker_exchange]
          simp only [monoidalComp]
          monoidal
      _ = (α_ Z (GluingPattern.tensorPow F n) F).inv ≫ a ▷ F ≫ w := by
          rw [ExactPairing.evaluation_coevaluation'']
          simp only [monoidalComp]
          monoidal
      _ = ψ := by rw [ha, Iso.inv_hom_id_assoc]

variable [BraidedCategory C]

/-- The chosen duals make a coend algebra the coend of `Xᘁ ⊗ X`. -/
theorem isRightDualCoend_coendAlgebra (F : BraidedCategory.CoendAlgebra C) :
    IsRightDualCoend F.X fun X => F.ι X := by
  refine ⟨fun X Y f => F.dinatural X Y f, fun Z g hg => ?_⟩
  obtain ⟨h, hh⟩ := F.exists_desc
    (fun V iV => @rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) iV (𝟙 V) ▷ V ≫ g V)
    fun V W iV iW f => by
      rw [whisker_exchange_assoc, ← hg f, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        ← @comp_rightAdjointMate C _ _ V V W (RightRigidCategory.rightDual V) iV iW (𝟙 V) f,
        ← @comp_rightAdjointMate C _ _ V W W (RightRigidCategory.rightDual V)
          (RightRigidCategory.rightDual W) iW f (𝟙 W), Category.id_comp, Category.comp_id]
  have hh' : ∀ X : C, F.ι X ≫ h = g X := fun X => by simpa [rightAdjointMate_id] using hh X
  refine ⟨h, hh', fun h' h'' => F.hom_ext fun V iV => ?_⟩
  have key : ∀ f : F.X ⟶ Z,
      @rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) iV (𝟙 V) ▷ V ≫
      @BraidedCategory.CoendAlgebra.ι C _ _ _ F V (RightRigidCategory.rightDual V) ≫ f =
      F.ι V ≫ f := fun f => by
    rw [← Category.assoc, @BraidedCategory.CoendAlgebra.dinatural C _ _ _ F V V
      (RightRigidCategory.rightDual V) iV (𝟙 V), MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [← key h', ← key h, h'' V, hh' V]

end DefectTQFT.HandlebodyModel

namespace DefectTQFT.HandlebodyModel

open CategoryTheory.Limits

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The linking pairing of the coend of a modular category is non-degenerate.** -/
theorem exists_coendPairing (hθ : IsModular k θ) (F : BraidedCategory.CoendAlgebra C) :
    ∃ w : F.X ⊗ F.X ⟶ 𝟙_ C,
      IsRightCoendPairing F.X (fun X => F.ι X) w ∧ IsNondegeneratePairing w := by
  have := hθ.1.1
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) :=
    fun X _ => IsLocallyFinite.bijective_algebraMap_end k X
  obtain ⟨-, hmug⟩ :=
    (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hθ.1 hsplit).1 hθ
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have : IsFiniteAbelian k C := inferInstance
  obtain ⟨w, hw, -⟩ := existsUnique_isRightCoendPairing (isRightDualCoend_coendAlgebra F)
  exact ⟨w, hw, (isNondegeneratePairing_iff_hasTrivialMugerCenter (k := k) hw).2 hmug⟩

end DefectTQFT.HandlebodyModel

end
