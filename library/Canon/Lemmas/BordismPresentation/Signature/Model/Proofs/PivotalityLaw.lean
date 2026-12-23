/-
The Pivotality law of good data of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.Pivotality
import Canon.Lemmas.BordismPresentation.Signature.Model.BallSplit
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RibbonClasses
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.SourceClosed

/-!
# Pivotality on good data

A bubble one of whose legs is cut by `μ†` and closed by `μ` opens by cells good at their sources
and closes by cells good at their targets, so both halves have weight zero.  The cut bubble
between them is a ball followed by a cap beside a tube, glued along a disc to a cup beside a tube
followed by a ball, so it has the extension property and the weights of the halves add.  So
Pivotality follows from its classes of bordisms.

## Main results

* `BordismPresentation.Signature.pivotalityLaw_of_isGoodData`.
-/

open CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open BordismPresentation.Model
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Signature

variable {B : ComponentwiseSignatureBordismBicategory}

/-- Cells of weight zero compose to one where the middle 1-cell is isomorphic, by a cell good at
its target, to one with the extension property. -/
theorem hasZeroSignature_comp_of_iso {a b : B.toSymMonBicat.carrier} {f g k h : a ⟶ b}
    {η : f ⟶ g} {θ : g ⟶ h} (e : g ≅ k) [TietzeExtension.{0, 0} (B.hom k).bounding.carrier]
    (he : IsTargetGoodCell (B := B) e.inv) (hη : (B.hom₂ η).HasZeroSignature)
    (hθ : (B.hom₂ θ).HasZeroSignature) : (B.hom₂ (η ≫ θ)).HasZeroSignature := by
  refine hasZeroSignature_comp_of_isTargetGood hη hθ ?_
  have h := (isTargetGoodCell_of_tietzeExtension (M := B) (η ≫ e.hom)).comp he
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h

variable {D : ModularObjectData B.toSymMonBicat}

/-- The halves of the bubble with a leg cut have weight zero. -/
theorem IsGoodData.hasZeroSignature_legs (hG : IsGoodData D)
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) :
    ((B.hom₂ (firstLegOpen D)).HasZeroSignature ∧
        (B.hom₂ (firstLegClose D)).HasZeroSignature) ∧
      (B.hom₂ (secondLegOpen D)).HasZeroSignature ∧
        (B.hom₂ (secondLegClose D)).HasZeroSignature := by
  have h := isCellClosed_isGoodZero hdet hgood
  have hs := isCellClosed_isSourceGoodZero hdet hgood
  have hA := HasContractibleParts.of_isDiscBounded hG.disc
  suffices H : (IsSourceGoodZero (B := B) (firstLegOpen D) ∧
      IsGoodZero (B := B) (firstLegClose D)) ∧
      IsSourceGoodZero (B := B) (secondLegOpen D) ∧ IsGoodZero (B := B) (secondLegClose D) from
    ⟨⟨H.1.1.1, H.1.2.1⟩, H.2.1.1, H.2.2.1⟩
  simp only [firstLegOpen, firstLegClose, secondLegOpen, secondLegClose, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> repeat' first
    | exact hG.epsilonDagger
    | exact hG.muDagger
    | exact hG.epsilon
    | exact hG.mu
    | exact hs.id _
    | exact h.id _
    | exact (hs.associator _ _ _).1
    | exact (hs.associator _ _ _).2
    | exact (hs.leftUnitor _).1
    | exact (hs.leftUnitor _).2
    | exact (hs.rightUnitor _).1
    | exact (hs.rightUnitor _).2
    | exact (hs.tensorId _ _).2
    | exact (h.associator _ _ _).1
    | exact (h.associator _ _ _).2
    | exact (h.leftUnitor _).1
    | exact (h.leftUnitor _).2
    | exact (h.rightUnitor _).1
    | exact (h.rightUnitor _).2
    | exact (h.tensorId _ _).1
    | exact hA
    | apply h.small_tensor
    | apply hs.comp
    | apply h.comp
    | apply hs.whiskerLeft
    | apply h.whiskerLeft
    | apply hs.whiskerRight
    | apply h.whiskerRight
    | apply hs.tensor
    | apply h.tensor

/-- **Pivotality on good data**: it follows from its classes of bordisms, where weights
determine and the structure cells are good. -/
theorem pivotalityLaw_of_isGoodData
    (hdet : ∀ a b : B.toSymMonBicat.carrier, WeightsDetermine (B.obj a) (B.obj b))
    (hgood : HasGoodStructureCells B) (hG : IsGoodData D) (hcl : RibbonClasses D) :
    D.PivotalityLaw := by
  let M := B.toSymMonBicat.monoidal
  have h := isCellClosed_isGoodZero hdet hgood
  have hA := HasContractibleParts.of_isDiscBounded hG.disc
  have tA := tietzeExtension_of_isDiscBounded hG.disc
  have t1 := tietzeExtension_hom_id (M := B) hG.disc
  have tm := tietzeExtension_of_isBallBounded hG.mul
  have tco := tietzeExtension_of_isBallBounded hG.comul
  have tu := tietzeExtension_of_isBallBounded hG.unit
  have tce := tietzeExtension_of_isBallBounded hG.counit
  obtain ⟨⟨zo, zc⟩, zo', zc'⟩ := hG.hasZeroSignature_legs hdet hgood
  have z1 := B.bicategoryCells.hom₂_id (𝟙 D.obj)
  refine ⟨hcl.pivotality.1.eq (hdet _ _) ?_ z1, hcl.pivotality.2.eq (hdet _ _) ?_ z1⟩
  · rw [bubble_muLoop_first]
    have : TietzeExtension.{0, 0}
        (B.hom (D.comul ≫ M.tensorHom D.counit (𝟙 D.obj))).bounding.carrier :=
      tietzeExtension_hom_comp_tensor _ _ _
    have : TietzeExtension.{0, 0}
        (B.hom (M.tensorHom D.unit (𝟙 D.obj) ≫ D.mul)).bounding.carrier :=
      tietzeExtension_hom_tensor_comp _ _ _
    have := tietzeExtension_obj_unit_tensor (M := B) (a := D.obj)
    have : TietzeExtension.{0, 0} (B.hom ((D.comul ≫ M.tensorHom D.counit (𝟙 D.obj)) ≫
        (M.tensorHom D.unit (𝟙 D.obj) ≫ D.mul))).bounding.carrier :=
      tietzeExtension_of_isGluing (B.bicategoryCells.isGluing _ _)
    refine hasZeroSignature_comp_of_iso (whiskerLeftIso D.comul
        (whiskerRightIso (M.tensorHomIso (Iso.refl _) (λ_ _).symm ≪≫
          M.tensor.mapComp (D.counit ×ₘ 𝟙 D.obj) (D.unit ×ₘ 𝟙 D.obj)) D.mul ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm) (show IsGoodZero (B := B) _ from ?_).2 zo zc
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
    repeat' first
      | exact (h.associator _ _ _).1
      | exact (h.associator _ _ _).2
      | exact (h.tensorComp _ _ _ _).2
      | exact (h.tensorHomIso ⟨h.id _, h.id _⟩
          ⟨(h.leftUnitor _).2, (h.leftUnitor _).1⟩).2
      | exact hA
      | exact h.small_unit
      | apply h.small_tensor
      | apply h.comp
      | apply h.whiskerLeft
      | apply h.whiskerRight
  · rw [bubble_muLoop_second]
    have : TietzeExtension.{0, 0}
        (B.hom (D.comul ≫ M.tensorHom (𝟙 D.obj) D.counit)).bounding.carrier :=
      tietzeExtension_hom_comp_tensor _ _ _
    have : TietzeExtension.{0, 0}
        (B.hom (M.tensorHom (𝟙 D.obj) D.unit ≫ D.mul)).bounding.carrier :=
      tietzeExtension_hom_tensor_comp _ _ _
    have := tietzeExtension_obj_tensor_unit (M := B) (a := D.obj)
    have : TietzeExtension.{0, 0} (B.hom ((D.comul ≫ M.tensorHom (𝟙 D.obj) D.counit) ≫
        (M.tensorHom (𝟙 D.obj) D.unit ≫ D.mul))).bounding.carrier :=
      tietzeExtension_of_isGluing (B.bicategoryCells.isGluing _ _)
    refine hasZeroSignature_comp_of_iso (whiskerLeftIso D.comul
        (whiskerRightIso (M.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫
          M.tensor.mapComp (𝟙 D.obj ×ₘ D.counit) (𝟙 D.obj ×ₘ D.unit)) D.mul ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm) (show IsGoodZero (B := B) _ from ?_).2 zo' zc'
    simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
    repeat' first
      | exact (h.associator _ _ _).1
      | exact (h.associator _ _ _).2
      | exact (h.tensorComp _ _ _ _).2
      | exact (h.tensorHomIso ⟨(h.leftUnitor _).2, (h.leftUnitor _).1⟩
          ⟨h.id _, h.id _⟩).2
      | exact hA
      | exact h.small_unit
      | apply h.small_tensor
      | apply h.comp
      | apply h.whiskerLeft
      | apply h.whiskerRight

end BordismPresentation.Signature
