/-
Bulk fields as central morphisms.
-/
import Canon.DefectTQFT.FRS.BoundaryFields
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.AverageAdjoint
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork
import Canon.Lemmas.DefectTQFT.FRS.NetworkRotation

/-!
# Bulk fields as central morphisms

A bulk field `(U ⊗ A) ⊗ V ⟶ A` is a morphism `U ⊗ V ⟶ A` that is central for the crossing of `A`
under `U` and over `V`. These are the ranges of averagings, adjoint to each other for the pairings
through copairings of `U` with `U'` and of `V` with `V'`, the first above the second.

## Main definitions

* `DefectTQFT.fieldCrossing`: the crossing under `U` and over `V`.
* `DefectTQFT.bulkFieldsEquivCentral`: bulk fields as central morphisms.
* `DefectTQFT.fieldCopairing`: the two copairings, the first above the second.

## Main results

* `DefectTQFT.isProj_averageMap_fieldCrossing`: the averaging projects onto the central
  morphisms.
* `DefectTQFT.average_fieldCrossing_adjoint`: the averagings are adjoint.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

noncomputable section

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The crossing of `A` to the right under `U` and over `V`. -/
def fieldCrossing (A U V : C) : A ⊗ (U ⊗ V) ≅ (U ⊗ V) ⊗ A :=
  (α_ A U V).symm ≪≫ whiskerRightIso (crossRightwards false A U) V ≪≫ α_ U A V ≪≫
    whiskerLeftIso U (crossRightwards true A V) ≪≫ (α_ U V A).symm

/-- The crossing is natural in the strand. -/
theorem fieldCrossing_naturality {A A' : C} (f : A ⟶ A') (U V : C) :
    f ▷ (U ⊗ V) ≫ (fieldCrossing A' U V).hom = (fieldCrossing A U V).hom ≫ (U ⊗ V) ◁ f := by
  simp only [fieldCrossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc]
  calc _ = (α_ A U V).inv ≫ (f ▷ U ≫ (crossRightwards false A' U).hom) ▷ V ≫ (α_ U A' V).hom ≫
        U ◁ (crossRightwards true A' V).hom ≫ (α_ U V A').inv := by simp
    _ = (α_ A U V).inv ≫ (crossRightwards false A U).hom ▷ V ≫ (α_ U A V).hom ≫
        U ◁ (f ▷ V ≫ (crossRightwards true A' V).hom) ≫ (α_ U V A').inv := by
      rw [crossRightwards_naturality]
      simp
    _ = _ := by
      rw [crossRightwards_naturality]
      simp

/-- The crossing of the unit is trivial. -/
theorem fieldCrossing_unit (U V : C) :
    (fieldCrossing (𝟙_ C) U V).hom = (λ_ (U ⊗ V)).hom ≫ (ρ_ (U ⊗ V)).inv := by
  simp only [fieldCrossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    crossRightwards_unit]
  monoidal

/-- Two strands cross one after the other. -/
theorem fieldCrossing_tensor (A A' U V : C) :
    (fieldCrossing (A ⊗ A') U V).hom = (α_ A A' (U ⊗ V)).hom ≫ A ◁ (fieldCrossing A' U V).hom ≫
      (α_ A (U ⊗ V) A').inv ≫ (fieldCrossing A U V).hom ▷ A' ≫ (α_ (U ⊗ V) A A').hom := by
  simp only [fieldCrossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    crossRightwards_tensor]
  calc _ = 𝟙 _ ⊗≫ A ◁ (crossRightwards false A' U).hom ▷ V ⊗≫
        ((crossRightwards false A U).hom ▷ (A' ⊗ V) ≫
          (U ⊗ A) ◁ (crossRightwards true A' V).hom) ⊗≫
        U ◁ (crossRightwards true A V).hom ▷ A' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- The crossing is compatible with the multiplication. -/
theorem fieldCrossing_mul (A : C) [MonObj A] (U V : C) :
    μ[A] ▷ (U ⊗ V) ≫ (fieldCrossing A U V).hom = (α_ A A (U ⊗ V)).hom ≫
      A ◁ (fieldCrossing A U V).hom ≫ (α_ A (U ⊗ V) A).inv ≫ (fieldCrossing A U V).hom ▷ A ≫
        (α_ (U ⊗ V) A A).hom ≫ (U ⊗ V) ◁ μ[A] := by
  rw [fieldCrossing_naturality, fieldCrossing_tensor]
  simp

/-- A pair of strands from the unit slides past. -/
theorem fieldCrossing_slide {A A' : C} (b : 𝟙_ C ⟶ A ⊗ A') (U V : C) :
    (λ_ (U ⊗ V)).inv ≫ b ▷ (U ⊗ V) ≫ (α_ A A' (U ⊗ V)).hom ≫
      A ◁ (fieldCrossing A' U V).hom ≫ (α_ A (U ⊗ V) A').inv ≫ (fieldCrossing A U V).hom ▷ A' ≫
        (α_ (U ⊗ V) A A').hom = (ρ_ (U ⊗ V)).inv ≫ (U ⊗ V) ◁ b := by
  rw [← fieldCrossing_tensor, fieldCrossing_naturality, fieldCrossing_unit]
  simp

/-- Copairings of `U` with `U'` and of `V` with `V'`, the first above the second. -/
def fieldCopairing {U U' V V' : C} (a : 𝟙_ C ⟶ U ⊗ U') (c : 𝟙_ C ⟶ V ⊗ V') :
    𝟙_ C ⟶ (U ⊗ V) ⊗ (U' ⊗ V') :=
  (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ c) ≫ tensorμ U U' V V'

/-- The strand is not linked with the two copairings. -/
theorem whiskerLeft_fieldCopairing (A : C) {U U' V V' : C} (a : 𝟙_ C ⟶ U ⊗ U')
    (c : 𝟙_ C ⟶ V ⊗ V') :
    (ρ_ A).inv ≫ A ◁ fieldCopairing a c ≫ (α_ A (U ⊗ V) (U' ⊗ V')).inv ≫
        (fieldCrossing A U V).hom ▷ (U' ⊗ V') ≫ (α_ (U ⊗ V) A (U' ⊗ V')).hom =
      (λ_ A).inv ≫ fieldCopairing a c ▷ A ≫ (α_ (U ⊗ V) (U' ⊗ V') A).hom ≫
        (U ⊗ V) ◁ (fieldCrossing A U' V').inv := by
  rw [← cancel_mono ((U ⊗ V) ◁ (fieldCrossing A U' V').hom)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]
  simp only [fieldCopairing, fieldCrossing, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, tensorμ, crossRightwards, MonoidalCategory.tensorHom_def]
  have yb : A ◁ (β_ U' V).hom ⊗≫ (β_ A V).hom ▷ U' ⊗≫ V ◁ (β_ U' A).inv =
      𝟙 _ ⊗≫ (β_ U' A).inv ▷ V ⊗≫ U' ◁ (β_ A V).hom ⊗≫ (β_ U' V).hom ▷ A ⊗≫ 𝟙 _ := by
    have h := BraidedCategory.yang_baxter U' A V
    rw [← cancel_mono ((V ◁ (β_ U' A).hom)), ← cancel_epi (((β_ U' A).hom ▷ V) ≫ (α_ A U' V).hom)]
    calc _ = 𝟙 _ ⊗≫ (β_ U' A).hom ▷ V ⊗≫ A ◁ (β_ U' V).hom ⊗≫ (β_ A V).hom ▷ U' ⊗≫
          V ◁ ((β_ U' A).inv ≫ (β_ U' A).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((α_ U' A V).inv ≫ (β_ U' A).hom ▷ V ≫ (α_ A U' V).hom ≫ A ◁ (β_ U' V).hom ≫
          (α_ A V U').inv ≫ (β_ A V).hom ▷ U' ≫ (α_ V A U').hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]
        monoidal
      _ = 𝟙 _ ⊗≫ ((β_ U' A).hom ≫ (β_ U' A).inv) ▷ V ⊗≫ U' ◁ (β_ A V).hom ⊗≫
          (β_ U' V).hom ▷ A ⊗≫ V ◁ (β_ U' A).hom ⊗≫ 𝟙 _ := by
        rw [h, Iso.hom_inv_id]
        monoidal
      _ = _ := by monoidal
  have hab : ∀ {X Y : C} (d : 𝟙_ C ⟶ X ⊗ Y), A ◁ d ⊗≫ (β_ X A).inv ▷ Y ⊗≫ X ◁ (β_ Y A).inv =
      𝟙 _ ⊗≫ d ▷ A ⊗≫ 𝟙 _ := by
    intro X Y d
    have h := braiding_inv_naturality_right A d
    rw [braiding_inv_tensorUnit_left, braiding_tensor_left_inv] at h
    calc _ = 𝟙 _ ⊗≫ (A ◁ d ≫ (α_ A X Y).inv ≫ (β_ X A).inv ▷ Y ≫ (α_ X A Y).hom ≫
          X ◁ (β_ Y A).inv ≫ (α_ X Y A).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [h]; monoidal
  have hov : ∀ {X Y : C} (d : 𝟙_ C ⟶ X ⊗ Y), A ◁ d ⊗≫ (β_ A X).hom ▷ Y ⊗≫ X ◁ (β_ A Y).hom =
      𝟙 _ ⊗≫ d ▷ A ⊗≫ 𝟙 _ := by
    intro X Y d
    have h := BraidedCategory.braiding_naturality_right A d
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    calc _ = 𝟙 _ ⊗≫ (A ◁ d ≫ (α_ A X Y).inv ≫ (β_ A X).hom ▷ Y ≫ (α_ X A Y).hom ≫
          X ◁ (β_ A Y).hom ≫ (α_ X Y A).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [h]; monoidal
  calc _ = 𝟙 _ ⊗≫ A ◁ a ⊗≫ A ◁ (U ⊗ U') ◁ c ⊗≫ ((A ⊗ U) ◁ (β_ U' V).hom ▷ V' ≫
        (β_ U A).inv ▷ ((V ⊗ U') ⊗ V')) ⊗≫ U ◁ (β_ A V).hom ▷ (U' ⊗ V') ⊗≫
          U ◁ V ◁ (β_ U' A).inv ▷ V' ⊗≫ U ◁ V ◁ U' ◁ (β_ A V').hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ a ⊗≫ ((A ⊗ U ⊗ U') ◁ c ≫ ((α_ A U U').inv ≫ (β_ U A).inv ▷ U') ▷ (V ⊗ V')) ⊗≫
          U ◁ (A ◁ (β_ U' V).hom ⊗≫ (β_ A V).hom ▷ U' ⊗≫ V ◁ (β_ U' A).inv) ▷ V' ⊗≫
            U ◁ V ◁ U' ◁ (β_ A V').hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ a ⊗≫ (β_ U A).inv ▷ U' ⊗≫
          (U ◁ (A ⊗ U') ◁ c ≫ U ◁ (β_ U' A).inv ▷ (V ⊗ V')) ⊗≫
          U ◁ U' ◁ (β_ A V).hom ▷ V' ⊗≫ U ◁ ((β_ U' V).hom ▷ (A ⊗ V') ≫
            (V ⊗ U') ◁ (β_ A V').hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, yb]
      monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ a ⊗≫ (β_ U A).inv ▷ U' ⊗≫ U ◁ (β_ U' A).inv) ⊗≫
          (U ⊗ U') ◁ (A ◁ c ⊗≫ (β_ A V).hom ▷ V' ⊗≫ V ◁ (β_ A V').hom) ⊗≫
            U ◁ (β_ U' V).hom ▷ V' ▷ A ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
      monoidal
    _ = _ := by
      rw [hab a, hov c]
      calc _ = 𝟙 _ ⊗≫ a ▷ A ⊗≫ (U ⊗ U') ◁ c ▷ A ⊗≫ U ◁ (β_ U' V).hom ▷ V' ▷ A ⊗≫ 𝟙 _ := by
            monoidal
        _ = _ := by monoidal

section Frobenius

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {A : C}

/-- A morphism out of `U ⊗ V` as one out of `(U ⊗ A) ⊗ V`. -/
private def ofCentral [MonObj A] {U V : C} (f : U ⊗ V ⟶ A) : (U ⊗ A) ⊗ V ⟶ A :=
  (α_ U A V).hom ≫ U ◁ (β_ A V).hom ≫ (α_ U V A).inv ≫ f ▷ A ≫ μ[A]

/-- The restriction of a morphism along the unit. -/
private def toCentral [MonObj A] {U V : C} (h : (U ⊗ A) ⊗ V ⟶ A) : U ⊗ V ⟶ A :=
  ((ρ_ U).inv ≫ U ◁ η[A]) ▷ V ≫ h

private theorem ofCentral_mem [MonObj A] {U V : C} {f : U ⊗ V ⟶ A}
    (hf : f ∈ TensorCat.centralHom k (fieldCrossing A U V).hom) :
    ofCentral f ∈ bulkFields k A U V := by
  have hf' : A ◁ f ≫ μ[A] = (fieldCrossing A U V).hom ≫ f ▷ A ≫ μ[A] := hf
  have hβ : μ[A] ▷ V ≫ (β_ A V).hom =
      (α_ A A V).hom ≫ A ◁ (β_ A V).hom ≫ (α_ A V A).inv ≫ (β_ A V).hom ▷ A ≫
        (α_ V A A).hom ≫ V ◁ μ[A] := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensor_left_hom]
    simp
  constructor
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceLeft,
      BimoduleStructure.induceRight, BimoduleStructure.self, crossRightwards, Iso.symm_hom]
    calc A ◁ ofCentral f ≫ μ[A]
        = 𝟙 _ ⊗≫ A ◁ U ◁ (β_ A V).hom ⊗≫ A ◁ f ▷ A ⊗≫ (A ◁ μ[A] ≫ μ[A]) := by
          rw [ofCentral]
          monoidal
      _ = 𝟙 _ ⊗≫ A ◁ U ◁ (β_ A V).hom ⊗≫ (A ◁ f ≫ μ[A]) ▷ A ⊗≫ μ[A] := by
          rw [MonObj.mul_assoc_flip]
          monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ U) ◁ (β_ A V).hom ≫ (β_ U A).inv ▷ (V ⊗ A)) ⊗≫
            U ◁ (β_ A V).hom ▷ A ⊗≫ f ▷ A ▷ A ⊗≫ μ[A] ▷ A ≫ μ[A] := by
          rw [hf', fieldCrossing]
          simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
            crossRightwards]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ U A).inv ▷ (A ⊗ V) ⊗≫
            U ◁ ((α_ A A V).hom ≫ A ◁ (β_ A V).hom ≫ (α_ A V A).inv ≫ (β_ A V).hom ▷ A ≫
              (α_ V A A).hom) ⊗≫ (f ▷ (A ⊗ A) ≫ A ◁ μ[A]) ≫ μ[A] := by
          rw [MonObj.mul_assoc, whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (β_ U A).inv ▷ (A ⊗ V) ⊗≫ U ◁ (μ[A] ▷ V ≫ (β_ A V).hom) ⊗≫
            f ▷ A ≫ μ[A] := by
          rw [← whisker_exchange, hβ]
          monoidal
      _ = _ := by
          rw [ofCentral]
          monoidal
  · simp only [BimoduleStructure.induce, BimoduleStructure.induceLeft,
      BimoduleStructure.induceRight, BimoduleStructure.self, crossLeftwards, Iso.symm_hom]
    calc ofCentral f ▷ A ≫ μ[A]
        = 𝟙 _ ⊗≫ U ◁ (β_ A V).hom ▷ A ⊗≫ f ▷ A ▷ A ⊗≫ (μ[A] ▷ A ≫ μ[A]) := by
          rw [ofCentral]
          monoidal
      _ = 𝟙 _ ⊗≫ U ◁ A ◁ ((β_ A V).inv ≫ (β_ A V).hom) ⊗≫ U ◁ (β_ A V).hom ▷ A ⊗≫
            (f ▷ (A ⊗ A) ≫ A ◁ μ[A]) ≫ μ[A] := by
          rw [MonObj.mul_assoc, Iso.inv_hom_id]
          monoidal
      _ = 𝟙 _ ⊗≫ U ◁ A ◁ (β_ A V).inv ⊗≫ U ◁ (μ[A] ▷ V ≫ (β_ A V).hom) ⊗≫
            f ▷ A ≫ μ[A] := by
          rw [← whisker_exchange, hβ]
          monoidal
      _ = _ := by
          rw [ofCentral]
          monoidal

private theorem toCentral_whiskerLeft [MonObj A] {U V : C} {h : (U ⊗ A) ⊗ V ⟶ A}
    (hh : h ∈ bulkFields k A U V) :
    A ◁ toCentral h ≫ μ[A] = (α_ A U V).inv ≫ (β_ U A).inv ▷ V ≫ h := by
  have hl : A ◁ h ≫ μ[A] = _ := hh.1
  simp only [BimoduleStructure.induce, BimoduleStructure.induceLeft,
    BimoduleStructure.induceRight, BimoduleStructure.self, crossRightwards, Iso.symm_hom] at hl
  calc A ◁ toCentral h ≫ μ[A]
      = 𝟙 _ ⊗≫ A ◁ U ◁ η[A] ▷ V ⊗≫ (A ◁ h ≫ μ[A]) := by
        rw [toCentral]
        monoidal
    _ = 𝟙 _ ⊗≫ ((A ⊗ U) ◁ η[A] ≫ (β_ U A).inv ▷ A) ▷ V ⊗≫ (U ◁ μ[A]) ▷ V ≫ h := by
        rw [hl]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ U A).inv ▷ V ⊗≫ (U ◁ (A ◁ η[A] ≫ μ[A])) ▷ V ≫ h := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

private theorem toCentral_whiskerRight [MonObj A] {U V : C} {h : (U ⊗ A) ⊗ V ⟶ A}
    (hh : h ∈ bulkFields k A U V) :
    toCentral h ▷ A ≫ μ[A] = (α_ U V A).hom ≫ U ◁ (β_ A V).inv ≫ (α_ U A V).inv ≫ h := by
  have hr : h ▷ A ≫ μ[A] = _ := hh.2
  simp only [BimoduleStructure.induce, BimoduleStructure.induceLeft,
    BimoduleStructure.induceRight, BimoduleStructure.self, crossLeftwards, Iso.symm_hom] at hr
  calc toCentral h ▷ A ≫ μ[A]
      = 𝟙 _ ⊗≫ U ◁ η[A] ▷ (V ⊗ A) ⊗≫ (h ▷ A ≫ μ[A]) := by
        rw [toCentral]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (η[A] ▷ (V ⊗ A) ≫ A ◁ (β_ A V).inv) ⊗≫ (U ◁ μ[A]) ▷ V ≫ h := by
        rw [hr]
        monoidal
    _ = 𝟙 _ ⊗≫ U ◁ (β_ A V).inv ⊗≫ (U ◁ (η[A] ▷ A ≫ μ[A])) ▷ V ≫ h := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- **Bulk fields are central morphisms.** -/
def bulkFieldsEquivCentral [MonObj A] (U V : C) :
    bulkFields k A U V ≃ₗ[k] TensorCat.centralHom k (fieldCrossing A U V).hom where
  toFun h := ⟨toCentral h.1, show A ◁ toCentral h.1 ≫ μ[A] = _ by
    rw [toCentral_whiskerLeft k h.2, toCentral_whiskerRight k h.2, fieldCrossing]
    simp [crossRightwards]⟩
  map_add' h h' := Subtype.ext (by simp [toCentral])
  map_smul' c h := Subtype.ext (by simp [toCentral])
  invFun f := ⟨ofCentral f.1, ofCentral_mem k f.2⟩
  left_inv h := Subtype.ext (by
    change ofCentral (toCentral h.1) = h.1
    rw [ofCentral, toCentral_whiskerRight k h.2]
    simp)
  right_inv f := Subtype.ext (by
    change toCentral (ofCentral f.1) = f.1
    have hη : η[A] ▷ V ≫ (β_ A V).hom = (λ_ V).hom ≫ (ρ_ V).inv ≫ V ◁ η[A] := by
      rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
      simp
    calc toCentral (ofCentral f.1)
        = 𝟙 _ ⊗≫ U ◁ (η[A] ▷ V ≫ (β_ A V).hom) ⊗≫ f.1 ▷ A ≫ μ[A] := by
          rw [toCentral, ofCentral]
          monoidal
      _ = 𝟙 _ ⊗≫ ((U ⊗ V) ◁ η[A] ≫ f.1 ▷ A) ≫ μ[A] := by
          rw [hη]
          monoidal
      _ = 𝟙 _ ⊗≫ f.1 ⊗≫ (A ◁ η[A] ≫ μ[A]) := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal)

variable [FrobeniusObj A]

/-- The averaging projects onto the central morphisms. -/
theorem isProj_averageMap_fieldCrossing (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (U V : C) :
    LinearMap.IsProj (TensorCat.centralHom k (fieldCrossing A U V).hom)
      (TensorCat.averageMap k (fieldCrossing A U V).hom (FrobeniusNetwork.copairing A)) := by
  have hb : FrobeniusNetwork.copairing A ≫ μ[A] = η[A] := by
    rw [FrobeniusNetwork.copairing, Category.assoc, hμΔ, Category.comp_id]
  have hc : TensorCat.copairingComul (FrobeniusNetwork.copairing A) =
      (ρ_ A).inv ≫ A ◁ FrobeniusNetwork.copairing A ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
    rw [TensorCat.copairingComul, FrobeniusNetwork.copairing_whiskerRight_mul,
      FrobeniusNetwork.whiskerLeft_copairing_mul, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact ⟨TensorCat.whiskerLeft_average_comp_mul hc (fieldCrossing_mul A U V),
    fun _ hf => TensorCat.average_eq_self hb hf⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The averagings are adjoint.** -/
theorem average_fieldCrossing_adjoint [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hA : TensorCat.IsSpecialSymmetricFrobenius k θ A) {U U' V V' : C} (a : 𝟙_ C ⟶ U ⊗ U')
    (c : 𝟙_ C ⟶ V ⊗ V') (f : U ⊗ V ⟶ A) (g : U' ⊗ V' ⟶ A) :
    fieldCopairing a c ≫
        (TensorCat.average (fieldCrossing A U V).hom (FrobeniusNetwork.copairing A) f ⊗ₘ g) ≫
          μ[A] ≫ ε[A] =
      fieldCopairing a c ≫
        (f ⊗ₘ TensorCat.average (fieldCrossing A U' V').hom (FrobeniusNetwork.copairing A) g) ≫
          μ[A] ≫ ε[A] := by
  refine TensorCat.average_adjoint (fieldCrossing A U' V') _ ε[A] (θ.hom.app A)
    (whiskerLeft_fieldCopairing A a c) (fieldCrossing_slide _ U' V')
    (FrobeniusNetwork.pairing_braiding_twist A hA.isRibbon hA.symmetric) ?_ f g
  rw [BraidedCategory.braiding_naturality_left]
  exact (FrobeniusNetwork.copairing_braiding_twist A hA.isRibbon hA.symmetric).1

end Frobenius

end DefectTQFT

end
