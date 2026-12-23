/-
Two components transposed, at the heads of their slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.Loops

/-!
# Two components transposed at the head

The transposition moved from the caps through the pairs of two components to their cups is the
passage of one component by the other.

## Main results

* `Push.head_exchange`: a transposition moved from caps to cups is the blocks slid past.
* `Push.slide_through`: a component slid past a block, read through the pairs behind.
* `Push.transposed_head`: so the transposition scans to the braiding of the components.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {X₀ X₁ X₂ : B} {U : X₀ ⟶ X₁} {U' : X₁ ⟶ X₂} {K' : X₂ ⟶ X₁}
  {K : X₁ ⟶ X₀} {T : X₂ ⟶ X₂} {BU : X₁ ⟶ X₂} {BK : X₂ ⟶ X₁}

/-- A transposition moved from caps to cups through two blocks is the two blocks slid past each
other's caps and cups. -/
theorem head_exchange {Lb La : X₁ ⟶ X₁} {Lb' La' Mb Ma : X₂ ⟶ X₂}
    (nU : BicatSquare U U' U BU) (nK : BicatSquare U' U K BK) (cU : BicatSquare K K' BU U)
    (cK : BicatSquare K' K BK K) (φU : U' ≫ T ≅ BU) (φC : BK ≅ T ≫ K')
    (hex : nK ≪≫ whiskerLeftIso U' φC ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso φU K' = cU.symm)
    (vb : BicatSquare Lb Lb' BU BU) (wa : BicatSquare La' La BK BK)
    (ub : BicatSquare Lb Mb U' U') (τb : BicatSquare Mb Lb' T T) (τa : BicatSquare La' Ma T T)
    (ka : BicatSquare Ma La K' K') (hv : IsNatural (BicatSquare.comp ub τb) vb φU.hom φU.hom)
    (hw : IsNatural wa (BicatSquare.comp τa ka) φC.hom φC.hom) :
    (𝟙 _ ⊗≫ U ◁ U' ◁ (Mb ≫ La') ◁ cK.inv ⊗≫ U ◁ U' ◁ (Mb ≫ La') ◁ φC.hom ▷ K ⊗≫
        U ◁ U' ◁ Mb ◁ τa.inv ▷ K' ▷ K ⊗≫ U ◁ U' ◁ τb.inv ▷ Ma ▷ K' ▷ K ⊗≫
          U ◁ φU.hom ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫ nU.inv ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫
            U ◁ U' ◁ Lb' ◁ ka.inv ▷ K ⊗≫ 𝟙 _ :
      U ≫ U' ≫ (Mb ≫ La') ≫ K' ≫ K ⟶ U ≫ U' ≫ Lb' ≫ K' ≫ La ≫ K) =
    𝟙 _ ⊗≫ U ◁ ub.hom ▷ La' ▷ K' ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ La' ◁ cK.inv ⊗≫
      U ◁ Lb ◁ U' ◁ wa.inv ▷ K ⊗≫ U ◁ Lb ◁ nK.inv ▷ La ▷ K ⊗≫
        U ◁ Lb ◁ cU.inv ▷ La ▷ K ⊗≫ U ◁ vb.inv ▷ K' ▷ La ▷ K ⊗≫
          nU.inv ▷ Lb' ▷ K' ▷ La ▷ K ⊗≫ 𝟙 _ := by
  have ev : vb.inv = Lb ◁ φU.inv ⊗≫ ub.inv ▷ T ⊗≫ U' ◁ τb.inv ⊗≫ φU.hom ▷ Lb' := by
    have h := hv.changeSides_eq
    rw [← h]
    dsimp [BicatSquare.changeSides, BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
    bicategory
  have ew : wa.inv = La' ◁ φC.hom ⊗≫ τa.inv ▷ K' ⊗≫ T ◁ ka.inv ⊗≫ φC.inv ▷ La := by
    have h := (IsNatural.inv_cells hw).changeSides_eq (p := φC.symm) (q := φC.symm)
    rw [← h]
    dsimp [BicatSquare.changeSides, BicatSquare.comp, whiskerLeftIso, whiskerRightIso]
    bicategory
  have ec : cU.inv = nK.hom ⊗≫ U' ◁ φC.hom ⊗≫ φU.hom ▷ K' := by
    have h := congrArg Iso.hom hex
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h
    rw [← h]
    bicategory
  let p : U ≫ U' ≫ Mb ≫ T ⟶ U ≫ U' ≫ Lb' :=
    𝟙 _ ⊗≫ U ◁ U' ◁ τb.inv ⊗≫ U ◁ φU.hom ▷ Lb' ⊗≫ nU.inv ▷ Lb' ⊗≫ 𝟙 _
  let r : La' ≫ K' ≫ K ⟶ T ≫ K' ≫ La ≫ K :=
    𝟙 _ ⊗≫ La' ◁ cK.inv ⊗≫ La' ◁ φC.hom ▷ K ⊗≫ τa.inv ▷ K' ▷ K ⊗≫ T ◁ ka.inv ▷ K ⊗≫ 𝟙 _
  symm
  calc
    _ = 𝟙 _ ⊗≫ U ◁ ub.hom ▷ (La' ≫ K' ≫ K) ⊗≫ U ◁ Lb ◁ U' ◁ La' ◁ cK.inv ⊗≫
          U ◁ Lb ◁ U' ◁ La' ◁ φC.hom ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ τa.inv ▷ K' ▷ K ⊗≫
          U ◁ Lb ◁ U' ◁ T ◁ ka.inv ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ φC.inv ▷ La ▷ K ⊗≫
          U ◁ Lb ◁ (nK.inv ≫ nK.hom) ▷ La ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ φC.hom ▷ La ▷ K ⊗≫
          U ◁ Lb ◁ φU.hom ▷ K' ▷ La ▷ K ⊗≫ U ◁ Lb ◁ φU.inv ▷ K' ▷ La ▷ K ⊗≫
          U ◁ ub.inv ▷ T ▷ K' ▷ La ▷ K ⊗≫ p ▷ (K' ≫ La ≫ K) ⊗≫ 𝟙 _ := by
      rw [ev, ew, ec]
      dsimp [p]
      bicategory
    _ = 𝟙 _ ⊗≫ U ◁ ub.hom ▷ (La' ≫ K' ≫ K) ⊗≫ U ◁ Lb ◁ U' ◁ La' ◁ cK.inv ⊗≫
          U ◁ Lb ◁ U' ◁ La' ◁ φC.hom ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ τa.inv ▷ K' ▷ K ⊗≫
          U ◁ Lb ◁ U' ◁ T ◁ ka.inv ▷ K ⊗≫ U ◁ Lb ◁ U' ◁ (φC.inv ≫ φC.hom) ▷ La ▷ K ⊗≫
          U ◁ Lb ◁ (φU.hom ≫ φU.inv) ▷ K' ▷ La ▷ K ⊗≫
          U ◁ ub.inv ▷ T ▷ K' ▷ La ▷ K ⊗≫ p ▷ (K' ≫ La ≫ K) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id nK]
      bicategory
    _ = 𝟙 _ ⊗≫ U ◁ (ub.hom ▷ (La' ≫ K' ≫ K) ≫ (Lb ≫ U') ◁ r) ⊗≫
          U ◁ ub.inv ▷ T ▷ K' ▷ La ▷ K ⊗≫ p ▷ (K' ≫ La ≫ K) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id φC, Iso.hom_inv_id φU]
      dsimp [r]
      bicategory
    _ = 𝟙 _ ⊗≫ U ◁ U' ◁ Mb ◁ r ⊗≫ U ◁ (ub.hom ≫ ub.inv) ▷ T ▷ K' ▷ La ▷ K ⊗≫
          p ▷ (K' ≫ La ≫ K) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ U ◁ U' ◁ Mb ◁ La' ◁ cK.inv ⊗≫ U ◁ U' ◁ Mb ◁ La' ◁ φC.hom ▷ K ⊗≫
          U ◁ U' ◁ Mb ◁ τa.inv ▷ K' ▷ K ⊗≫
          ((U ≫ U' ≫ Mb ≫ T) ◁ (ka.inv ▷ K) ≫ p ▷ ((K' ≫ La) ≫ K)) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id ub]
      dsimp [r]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      dsimp [p]
      bicategory

/-- A block slid past a cup, pairs and a cap, read through the pairs behind. -/
theorem slide_through {La' : X₂ ⟶ X₂} {Lb : X₁ ⟶ X₁} {Mb Bb : X₂ ⟶ X₂}
    (ub : BicatSquare Lb Mb U' U') (σ : BicatSquare La' La' Mb Mb) (kb : BicatSquare Mb Lb K' K')
    (cb : BicatSquare U' U' Lb Bb) (lb : BicatSquare La' La' Bb Bb) (eb : BicatSquare K' K' Bb Lb)
    (ψ : Mb ≅ Bb) (hu : IsCompatible ub cb.symm (Iso.refl _) ψ)
    (hσ : IsNatural σ lb ψ.hom ψ.hom) (hk : IsCompatible kb eb.symm ψ (Iso.refl _)) :
    (BicatSquare.paste cb (BicatSquare.paste lb eb)).hom =
      𝟙 _ ⊗≫ ub.inv ▷ La' ▷ K' ⊗≫ U' ◁ σ.hom ▷ K' ⊗≫ U' ◁ La' ◁ kb.inv ⊗≫ 𝟙 _ := by
  simp only [IsCompatible, IsNatural] at hu hσ hk
  have hu' : cb.hom = ub.inv ≫ U' ◁ ψ.hom := by
    rw [← cancel_mono cb.inv, Iso.hom_inv_id]
    simp only [Category.assoc]
    erw [hu]
    simp
  have hl : lb.hom = ψ.inv ▷ La' ≫ σ.hom ≫ La' ◁ ψ.hom := by
    rw [← hσ, inv_hom_whiskerRight_assoc]
  have he : eb.hom = ψ.inv ▷ K' ≫ kb.inv := by
    rw [← cancel_mono eb.inv, Iso.hom_inv_id]
    simp only [Category.assoc, Iso.refl_hom, Bicategory.whiskerLeft_id, Category.id_comp,
      Iso.symm_hom] at hk ⊢
    rw [hk]
    simp
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  rw [hu', hl, he]
  calc
    _ = 𝟙 _ ⊗≫ ub.inv ▷ La' ▷ K' ⊗≫ U' ◁ (ψ.hom ≫ ψ.inv) ▷ La' ▷ K' ⊗≫
          U' ◁ σ.hom ▷ K' ⊗≫ U' ◁ La' ◁ (ψ.hom ≫ ψ.inv) ▷ K' ⊗≫ U' ◁ La' ◁ kb.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The transposition at the heads, scanned, is the braiding of the two scanned surfaces. -/
theorem transposed_head {Z : B} {A : Z ⟶ X₀} {Sa Sb : Z ⟶ Z} {Lb La : X₁ ⟶ X₁}
    {Lb' La' Mb Ma : X₂ ⟶ X₂} (nU : BicatSquare U U' U BU) (nK : BicatSquare U' U K BK)
    (cU : BicatSquare K K' BU U) (cK : BicatSquare K' K BK K) (φU : U' ≫ T ≅ BU)
    (φC : BK ≅ T ≫ K')
    (hex : nK ≪≫ whiskerLeftIso U' φC ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso φU K' = cU.symm)
    (vb : BicatSquare Lb Lb' BU BU) (wa : BicatSquare La' La BK BK)
    (ub : BicatSquare Lb Mb U' U') (τb : BicatSquare Mb Lb' T T) (τa : BicatSquare La' Ma T T)
    (ka : BicatSquare Ma La K' K') (hv : IsNatural (BicatSquare.comp ub τb) vb φU.hom φU.hom)
    (hw : IsNatural wa (BicatSquare.comp τa ka) φC.hom φC.hom) (kb : BicatSquare Mb Lb K' K')
    (σ : BicatSquare La' La' Mb Mb) (sU : BicatSquare (U ≫ La ≫ K) (U' ≫ La' ≫ K') U U)
    (sL : BicatSquare (U' ≫ La' ≫ K') (U' ≫ La' ≫ K') Lb Lb)
    (hL : sL.hom =
      𝟙 _ ⊗≫ ub.inv ▷ La' ▷ K' ⊗≫ U' ◁ σ.hom ▷ K' ⊗≫ U' ◁ La' ◁ kb.inv ⊗≫ 𝟙 _)
    (tab : A ≫ (U ≫ La ≫ K) ≫ (U ≫ Lb ≫ K) ≅ (Sa ≫ Sb) ≫ A)
    (tba : A ≫ (U ≫ Lb ≫ K) ≫ (U ≫ La ≫ K) ≅ (Sb ≫ Sa) ≫ A) (β : Sa ≫ Sb ≅ Sb ≫ Sa)
    (β' : Sb ≫ Sa ≅ Sa ≫ Sb) (hβ : β' ≪≫ β = Iso.refl _)
    (hbr : whiskerLeftIso A (BicatSquare.comp sU (BicatSquare.comp sL
        (BicatSquare.paste nK (BicatSquare.paste wa cK)))) ≪≫ tab =
      tba ≪≫ whiskerRightIso β' A) :
    (𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ (Mb ≫ La') ◁ cK.inv ⊗≫ A ◁ U ◁ U' ◁ (Mb ≫ La') ◁ φC.hom ▷ K ⊗≫
        A ◁ U ◁ U' ◁ Mb ◁ τa.inv ▷ K' ▷ K ⊗≫ A ◁ U ◁ U' ◁ τb.inv ▷ Ma ▷ K' ▷ K ⊗≫
          A ◁ U ◁ φU.hom ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫ A ◁ nU.inv ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫
            A ◁ U ◁ U' ◁ Lb' ◁ ka.inv ▷ K ⊗≫
              A ◁ (BicatSquare.paste nU (BicatSquare.paste vb cU)).hom ▷ La ▷ K ⊗≫ tba.hom :
      A ≫ U ≫ U' ≫ (Mb ≫ La') ≫ K' ≫ K ⟶ (Sb ≫ Sa) ≫ A) =
    𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ σ.hom ▷ K' ▷ K ⊗≫ A ◁ U ◁ U' ◁ La' ◁ kb.inv ▷ K ⊗≫
      A ◁ sU.hom ▷ Lb ▷ K ⊗≫ tab.hom ⊗≫ β.hom ▷ A := by
  let sK := BicatSquare.paste nK (BicatSquare.paste wa cK)
  let sU' := BicatSquare.paste nU (BicatSquare.paste vb cU)
  have hE := head_exchange nU nK cU cK φU φC hex vb wa ub τb τa ka hv hw
  have hβ' : β'.hom ≫ β.hom = 𝟙 _ := congrArg Iso.hom hβ
  have h₁ : A ◁ (BicatSquare.comp sU (BicatSquare.comp sL sK)).hom ≫ tab.hom ≫ β.hom ▷ A =
      tba.hom := by
    have h : A ◁ (BicatSquare.comp sU (BicatSquare.comp sL sK)).hom ≫ tab.hom =
        tba.hom ≫ β'.hom ▷ A :=
      congrArg Iso.hom hbr
    rw [reassoc_of% h, ← comp_whiskerRight, hβ']
    simp
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (𝟙 _ ⊗≫ U ◁ U' ◁ (Mb ≫ La') ◁ cK.inv ⊗≫
          U ◁ U' ◁ (Mb ≫ La') ◁ φC.hom ▷ K ⊗≫ U ◁ U' ◁ Mb ◁ τa.inv ▷ K' ▷ K ⊗≫
          U ◁ U' ◁ τb.inv ▷ Ma ▷ K' ▷ K ⊗≫ U ◁ φU.hom ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫
          nU.inv ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫ U ◁ U' ◁ Lb' ◁ ka.inv ▷ K ⊗≫ 𝟙 _ :
          U ≫ U' ≫ (Mb ≫ La') ≫ K' ≫ K ⟶ U ≫ U' ≫ Lb' ≫ K' ≫ La ≫ K) ⊗≫
          A ◁ sU'.hom ▷ La ▷ K ⊗≫ tba.hom := by
      dsimp [sU', BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ ub.hom ▷ La' ▷ K' ▷ K ⊗≫ A ◁ U ◁ Lb ◁ sK.inv ⊗≫
          A ◁ (sU'.inv ≫ sU'.hom) ▷ La ▷ K ⊗≫ tba.hom := by
      rw [hE]
      dsimp [sK, sU', BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ ub.hom ▷ La' ▷ K' ▷ K ⊗≫ A ◁ U ◁ Lb ◁ (sK.inv ≫ sK.hom) ⊗≫
          A ◁ U ◁ sL.hom ▷ K ⊗≫ A ◁ sU.hom ▷ Lb ▷ K ⊗≫ tab.hom ⊗≫ β.hom ▷ A := by
      rw [Iso.inv_hom_id sU', ← h₁]
      dsimp [sK, BicatSquare.comp, BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = 𝟙 _ ⊗≫ A ◁ U ◁ (ub.hom ≫ ub.inv) ▷ La' ▷ K' ▷ K ⊗≫
          A ◁ U ◁ U' ◁ σ.hom ▷ K' ▷ K ⊗≫ A ◁ U ◁ U' ◁ La' ◁ kb.inv ▷ K ⊗≫
            A ◁ sU.hom ▷ Lb ▷ K ⊗≫ tab.hom ⊗≫ β.hom ▷ A := by
      rw [Iso.inv_hom_id sK, hL]
      bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Cells

end BordismPresentation.Push
