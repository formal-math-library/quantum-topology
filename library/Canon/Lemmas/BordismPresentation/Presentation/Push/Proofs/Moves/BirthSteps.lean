/-
Births and deaths at the head scan to birth moves.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Pairless
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# Births and deaths at the head are tracked

At a state without pairs `ν` at the head is the push of a birth and `ν†` is the pull, given that
the two units agree on a new cup.  So both are tracked with the structural moves.

## Main results

* `Push.tracked_nuHead`, `Push.tracked_nuDaggerHead`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Scan

variable {B : Type u₁} [Bicategory.{w, v} B] {x₀ x₁ z z₁ I : B} {fU U₀ : x₀ ⟶ x₁}
  {fC C₀ : x₁ ⟶ x₀} {P : x₀ ⟶ z} {P₁ : x₁ ⟶ z₁} {P' : x₀ ⟶ z₁} {U : z ⟶ z₁} {C : z₁ ⟶ z}
  (Dr : z ⟶ I) (jU : fU ≅ U₀) (jC : fC ≅ C₀) (capC : C₀ ≫ P ≅ P₁ ≫ C) (unitC : U₀ ≫ P₁ ≅ P')

/-- The cell of a path of a cup and a cap at a state without pairs. -/
abbrev cupCapScan :
    (fU ≫ fC ≫ 𝟙 x₀) ≫ P ≫ 𝟙 z ≫ Dr ≅ P' ≫ 𝟙 z₁ ≫ C ≫ Dr :=
  α_ _ _ _ ≪≫ whiskerLeftIso fU (α_ _ _ _ ≪≫ whiskerLeftIso fC (λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerRightIso jC P ≪≫ capC) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso P₁ ((α_ _ _ _).symm ≪≫ whiskerRightIso (ρ_ C ≪≫ (λ_ C).symm) Dr ≪≫
        α_ _ _ _)) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (whiskerRightIso jU P₁ ≪≫ unitC ≪≫ (ρ_ P').symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso P' (λ_ _)

/-- Between the layer cells the scan of a cup and a cap is that of the heads. -/
theorem twoLayers_cupCapScan :
    whiskerRightIso (whiskerLeftIso fU (ρ_ fC) ≪≫ whiskerRightIso jU fC ≪≫
          whiskerLeftIso U₀ jC).symm (P ≫ 𝟙 z ≫ Dr) ≪≫ cupCapScan Dr jU jC capC unitC =
      whiskerLeftIso (U₀ ≫ C₀) (whiskerLeftIso P (λ_ Dr)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso U₀ capC ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso unitC C) Dr ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso P' (λ_ _).symm := by
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ U₀ ◁ jC.inv ▷ P ▷ Dr ⊗≫ jU.inv ▷ (fC ≫ P) ▷ Dr ⊗≫
        (fU ◁ (jC.hom ▷ P ≫ capC.hom) ≫ jU.hom ▷ (P₁ ≫ C)) ▷ Dr ⊗≫ unitC.hom ▷ C ▷ Dr ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ U₀ ◁ jC.inv ▷ P ▷ Dr ⊗≫ (jU.inv ≫ jU.hom) ▷ (fC ≫ P) ▷ Dr ⊗≫
        (U₀ ◁ (jC.hom ▷ P ≫ capC.hom)) ▷ Dr ⊗≫ unitC.hom ▷ C ▷ Dr ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ U₀ ◁ (jC.inv ≫ jC.hom) ▷ P ▷ Dr ⊗≫
        (U₀ ◁ capC.hom) ▷ Dr ⊗≫ unitC.hom ▷ C ▷ Dr ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {capC unitC} (s : P ≫ U ≫ C ≅ (U₀ ≫ C₀) ≫ P) (μ : P ≫ U ≅ P')
  (hk : α_ _ _ _ ≪≫ whiskerLeftIso U₀ capC ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso unitC C =
    s.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso μ C)
include hk

/-- A born cell scans to the born cell of the slots followed by the new cup carried. -/
theorem bornScan {b₁ : 𝟙 x₀ ⟶ U₀ ≫ C₀} {b₂ : 𝟙 z ⟶ U ≫ C} {d : Dr ⟶ U ≫ C ≫ Dr}
    (hn : P ◁ b₂ ≫ s.hom = (Canon.BicatSquare.id P).hom ≫ b₁ ▷ P)
    (hd : d = (λ_ Dr).inv ≫ b₂ ▷ Dr ≫ (α_ _ _ _).hom) :
    (λ_ _).inv ≫ (b₁ ≫ (whiskerLeftIso fU (ρ_ fC) ≪≫ whiskerRightIso jU fC ≪≫
          whiskerLeftIso U₀ jC).inv) ▷ (P ≫ 𝟙 z ≫ Dr) ≫ (cupCapScan Dr jU jC capC unitC).hom =
      P ◁ (𝟙 z ◁ d ≫ (α_ _ _ _).inv ≫ (ρ_ U ≪≫ (λ_ U).symm).inv ▷ (C ≫ Dr) ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ μ.hom ▷ (𝟙 z₁ ≫ C ≫ Dr) := by
  have hs := congrArg Iso.hom (twoLayers_cupCapScan Dr jU jC capC unitC)
  rw [hk, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom] at hs
  rw [comp_whiskerRight, Category.assoc, hs, hd]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Canon.BicatSquare.id] at hn ⊢
  calc _ = 𝟙 _ ⊗≫ (((ρ_ P).hom ≫ (λ_ P).inv) ≫ b₁ ▷ P) ▷ Dr ⊗≫ s.inv ▷ Dr ⊗≫
        μ.hom ▷ C ▷ Dr ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ (b₁ ▷ (P ≫ 𝟙 z ≫ Dr) ≫ (U₀ ≫ C₀) ◁ (P ◁ (λ_ Dr).hom)) ⊗≫
              s.inv ▷ Dr ⊗≫ μ.hom ▷ C ▷ Dr ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ b₂) ▷ Dr ⊗≫ (s.hom ≫ s.inv) ▷ Dr ⊗≫ μ.hom ▷ C ▷ Dr ⊗≫ 𝟙 _ := by
        rw [← hn]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A dying cell scans to the dying cell of the slots after the new cup carried back. -/
theorem dyingScan {b₁ : U₀ ≫ C₀ ⟶ 𝟙 x₀} {b₂ : U ≫ C ⟶ 𝟙 z} {d : U ≫ C ≫ Dr ⟶ Dr}
    (hn : P ◁ b₂ ≫ (Canon.BicatSquare.id P).hom = s.hom ≫ b₁ ▷ P)
    (hd : d = (α_ _ _ _).inv ≫ b₂ ▷ Dr ≫ (λ_ Dr).hom) :
    (cupCapScan Dr jU jC capC unitC).inv ≫ ((whiskerLeftIso fU (ρ_ fC) ≪≫
          whiskerRightIso jU fC ≪≫ whiskerLeftIso U₀ jC).hom ≫ b₁) ▷ (P ≫ 𝟙 z ≫ Dr) ≫
        (λ_ _).hom =
      μ.inv ▷ (𝟙 z₁ ≫ C ≫ Dr) ≫ (α_ _ _ _).hom ≫ P ◁ ((α_ _ _ _).inv ≫
        (ρ_ U ≪≫ (λ_ U).symm).hom ▷ (C ≫ Dr) ≫ (α_ _ _ _).hom ≫ 𝟙 z ◁ d) := by
  have hs := congrArg Iso.inv (twoLayers_cupCapScan Dr jU jC capC unitC)
  rw [hk, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv] at hs
  rw [comp_whiskerRight, Category.assoc, reassoc_of% hs, hd]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Canon.BicatSquare.id] at hn ⊢
  calc _ = 𝟙 _ ⊗≫ μ.inv ▷ C ▷ Dr ⊗≫ (s.hom ≫ b₁ ▷ P) ▷ Dr ⊗≫ 𝟙 _ := by
        calc _ = 𝟙 _ ⊗≫ μ.inv ▷ C ▷ Dr ⊗≫ s.hom ▷ Dr ⊗≫
              ((U₀ ≫ C₀) ◁ (P ◁ (λ_ Dr).inv) ≫ b₁ ▷ (P ≫ 𝟙 z ≫ Dr)) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ μ.inv ▷ C ▷ Dr ⊗≫ (P ◁ b₂) ▷ Dr ⊗≫ 𝟙 _ := by
        rw [← hn]; bicategory
    _ = _ := by bicategory

end Scan

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The comparison of the dropped colours at a birth is the born cell. -/
theorem birth_hom (q : ℕ) :
    (λ_ (Forest.dropAll D.counit q)).inv ≫ (birthUnit D q).inv ▷ _ ≫
      (_ ◁ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ D.nu (𝟙 _) ▷ _) ▷ _ ≫
        (Forest.cupCap D.unit D.counit _).inv ▷ _ ≫ (α_ _ _ _).hom =
      (λ_ (Forest.dropAll D.counit q)).inv ≫
        Forest.bornCell D.nu (Forest.slots D.obj q) ▷ _ ≫ (α_ _ _ _).hom := by
  simp only [Forest.bornCell, Forest.closedUnit, birthUnit, Iso.trans_inv, comp_whiskerRight,
    Category.assoc]

/-- The comparison of the dropped colours at a death is the dying cell. -/
theorem birth_inv (q : ℕ) :
    (α_ _ _ _).inv ≫ (Forest.cupCap D.unit D.counit _).hom ▷ Forest.dropAll D.counit q ≫
      (_ ◁ Canon.SymmetricMonoidalBicategoryData.tensorHom₂ D.nuDagger (𝟙 _) ▷ _) ▷ _ ≫
        (birthUnit D q).hom ▷ _ ≫ (λ_ _).hom =
      (α_ _ _ _).inv ≫ Forest.dyingCell D.nuDagger (Forest.slots D.obj q) ▷ _ ≫
        (λ_ (Forest.dropAll D.counit q)).hom := by
  simp only [Forest.dyingCell, Forest.closedUnit, birthUnit, Iso.trans_hom, comp_whiskerRight,
    Category.assoc]

/-- `ν` at the head is the born cell between the layers. -/
theorem nuHead_eq (L : List PUnit.{u + 1}) :
    nuHead D L = Forest.bornCell D.nu (nest (letterValue D) L) ≫
      (twoLayers D _ _ (cupLayerIso D L) (capLayerIso D L)).inv := by
  simp only [nuHead, Forest.bornCell, Forest.closedUnit, Iso.trans_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  bicategory

/-- `ν†` at the head is the dying cell between the layers. -/
theorem nuDaggerHead_eq (L : List PUnit.{u + 1}) :
    nuDaggerHead D L = (twoLayers D _ _ (cupLayerIso D L) (capLayerIso D L)).hom ≫
      Forest.dyingCell D.nuDagger (nest (letterValue D) L) := by
  simp only [nuDaggerHead, Forest.dyingCell, Forest.closedUnit, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- At a state without pairs `ν` at the head is the push of a birth. -/
theorem conjugateCell_nuHead (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) {q : ℕ}
    {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    conjugateCell (nuHead D L) (⟨q, cs, []⟩ : State L) = (TailMove.birth D q []).push cs := by
  have hk := Forest.cupCap_openForest (e := D.counit) D.leftUnit D.rightUnit hu cs
  have hn := Forest.bornCell_natural D.nu (Forest.openForest D.mul D.unit q cs)
  rw [nuHead_eq]
  exact bornScan (Forest.dropAll D.counit q) (cupLayerIso D L) (capLayerIso D L) _ _ hk hn
    (birth_hom D q)

/-- At a state without pairs `ν†` at the head is the pull of a birth. -/
theorem conjugateCell_nuDaggerHead (hu : Forest.UnitsAgree D.leftUnit D.rightUnit) {q : ℕ}
    {L : List PUnit.{u + 1}} (cs : NestColouring q L) :
    conjugateCell (nuDaggerHead D L) (⟨q, cs, []⟩ : State L) =
      (TailMove.birth D q []).pull cs := by
  have hk := Forest.cupCap_openForest (e := D.counit) D.leftUnit D.rightUnit hu cs
  have hn := Forest.dyingCell_natural D.nuDagger (Forest.openForest D.mul D.unit q cs)
  rw [nuDaggerHead_eq]
  exact dyingScan (Forest.dropAll D.counit q) (cupLayerIso D L) (capLayerIso D L) _ _ hk hn
    (birth_inv D q)

variable {D} (hS : IsScanStable (Step.{w, v, u₁, u} D)) {h : D.RigidityLaw}
  (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
  (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
include hS hQ hu

/-- `ν` at the head is tracked. -/
theorem tracked_nuHead (L : List PUnit.{u + 1}) :
    Tracked (Step.{w, v, u₁, u} D) (nuHead D L) := by
  refine tracked_of_pairless hS hQ (matches_nuHead h) (fun l q c => ?_) L
  have e : Step (D := D) _ _ ((TailMove.birth D q []).push c) := .push c (.birth q [])
  rw [← conjugateCell_nuHead D hu] at e
  exact e

/-- `ν†` at the head is tracked. -/
theorem tracked_nuDaggerHead (L : List PUnit.{u + 1}) :
    Tracked (Step.{w, v, u₁, u} D) (nuDaggerHead D L) := by
  refine tracked_of_pairless hS hQ (matches_nuDaggerHead h) (fun l q c => ?_) L
  have e : Step (D := D) _ _ ((TailMove.birth D q []).pull c) := .pull c (.birth q [])
  rw [← conjugateCell_nuDaggerHead D hu] at e
  exact e

end BordismPresentation.Push
