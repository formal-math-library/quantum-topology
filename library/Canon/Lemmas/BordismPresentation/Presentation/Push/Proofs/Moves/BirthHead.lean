/-
A cell born at the head of an open forest is born on the slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ClosedNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites

/-!
# Births at the head

In front of an open forest a cap adds a colour and a cup then forgets it; their composite is the
exchange with the forest followed by the new cup carried into it, given that the two units of the
pants agree on a new cup.

## Main results

* `Push.Forest.cupCap_openForest`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {e : a ⟶ unit}
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)

/-- The two units of the pants agree on a new cup. -/
def UnitsAgree : Prop :=
  ∀ q : ℕ, cupHead i (slots a q) ◁ (pantsRightUnit r (slots a q)).hom =
    (α_ _ _ _).inv ≫ (cupHeadNat i (cupHead i (slots a q))).inv ▷ pantsHead m (slots a q) ≫
      (α_ _ _ _).hom ≫ cupHead i (slots a q) ◁ (pantsLeftUnit l (slots a q)).hom

/-- Squares of a cup and a cap followed by a merge, given the cubes of their squares. -/
theorem cupCapPast {B : Type u} [Bicategory.{w, v} B] {x₀ x₁ z z₁ z₂ : B} {P : x₀ ⟶ z}
    {U₀ : x₀ ⟶ x₁} {C₀ : x₁ ⟶ x₀} {U : z ⟶ z₁} {C : z₁ ⟶ z} {TP : x₁ ⟶ z₁} {T' TPU : x₁ ⟶ z₂}
    {TU U₁ : z₁ ⟶ z₂} {K : z₂ ⟶ z₁} {P' : x₀ ⟶ z₁} (nP : BicatSquare U₀ U P TP)
    (cP : BicatSquare C₀ C TP P) (k : TP ≫ TU ≅ TPU) (nPU : BicatSquare U₀ U₁ (P ≫ U) TPU)
    (nU : BicatSquare U U₁ U TU) (n' : BicatSquare U₀ U₁ P' T') (μ : P ≫ U ≅ P') (μ' : TPU ≅ T')
    (rr : TU ≫ K ≅ 𝟙 z₁) (ll : U₁ ≫ K ≅ 𝟙 z₁) (hz : IsNatural nPU n' μ.hom μ'.hom)
    (hc : nPU.hom = (BicatSquare.changeSides (Iso.refl (P ≫ U)) k (BicatSquare.comp nP nU)).hom)
    (hu : U ◁ rr.hom = (α_ _ _ _).inv ≫ nU.inv ▷ K ≫ (α_ _ _ _).hom ≫ U ◁ ll.hom) :
    α_ _ _ _ ≪≫ whiskerLeftIso U₀ (cP.symm ≪≫ whiskerRightIso ((ρ_ TP).symm ≪≫
        whiskerLeftIso TP rr.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (k ≪≫ μ') K) C) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso n'.symm K ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P' ll ≪≫ ρ_ P') C =
      (BicatSquare.paste nP cP).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso μ C := by
  ext
  simp only [IsNatural] at hz
  simp only [BicatSquare.changeSides, BicatSquare.comp,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.id_comp, Category.assoc] at hc
  have hX : U ◁ rr.inv ≫ (α_ _ _ _).inv ≫ nU.inv ▷ K ≫ (α_ _ _ _).hom ≫ U ◁ ll.hom = 𝟙 _ := by
    rw [← hu, whiskerLeft_inv_hom]
  have key : nP.hom ⊗≫ U₀ ◁ (TP ◁ rr.inv ⊗≫ (k.hom ≫ μ'.hom) ▷ K) ⊗≫ n'.inv ▷ K ⊗≫
      P' ◁ ll.hom ⊗≫ 𝟙 P' = μ.hom := by
    calc _ = 𝟙 _ ⊗≫ (nP.hom ▷ 𝟙 _ ≫ (U₀ ≫ TP) ◁ rr.inv) ⊗≫
          (U₀ ◁ k.hom) ▷ K ⊗≫ (U₀ ◁ μ'.hom ≫ n'.inv) ▷ K ⊗≫ P' ◁ ll.hom ⊗≫ 𝟙 P' := by bicategory
      _ = 𝟙 _ ⊗≫ (P ≫ U) ◁ rr.inv ⊗≫
          P ◁ (nU.inv ≫ nU.hom) ▷ K ⊗≫ nP.hom ▷ (TU ≫ K) ⊗≫
          (U₀ ◁ k.hom) ▷ K ⊗≫ (U₀ ◁ μ'.hom ≫ n'.inv) ▷ K ⊗≫ P' ◁ ll.hom ⊗≫ 𝟙 P' := by
        rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (P ≫ U) ◁ rr.inv ⊗≫ P ◁ nU.inv ▷ K ⊗≫
          (nPU.hom ≫ U₀ ◁ μ'.hom ≫ n'.inv) ▷ K ⊗≫ P' ◁ ll.hom ⊗≫ 𝟙 P' := by
        rw [hc]; bicategory
      _ = 𝟙 _ ⊗≫ (P ≫ U) ◁ rr.inv ⊗≫ P ◁ nU.inv ▷ K ⊗≫
          (μ.hom ▷ (U₁ ≫ K) ≫ P' ◁ ll.hom) ⊗≫ 𝟙 P' := by
        rw [← reassoc_of% hz, Iso.hom_inv_id, Category.comp_id]; bicategory
      _ = 𝟙 _ ⊗≫ P ◁ (U ◁ rr.inv ≫ (α_ _ _ _).inv ≫ nU.inv ▷ K ≫ (α_ _ _ _).hom ≫
          U ◁ ll.hom) ⊗≫ μ.hom ⊗≫ 𝟙 P' := by
        rw [← whisker_exchange]; bicategory
      _ = μ.hom := by rw [hX]; bicategory
  simp only [BicatSquare.paste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  rw [← cancel_epi ((α_ P U C).inv ≫ nP.hom ▷ C ≫ (α_ U₀ TP C).hom ≫ U₀ ◁ cP.hom ≫
    (α_ U₀ C₀ P).inv)]
  calc _ = 𝟙 _ ⊗≫ nP.hom ▷ C ⊗≫ U₀ ◁ (cP.hom ≫ cP.inv) ⊗≫
        (U₀ ◁ (TP ◁ rr.inv ⊗≫ (k.hom ≫ μ'.hom) ▷ K) ⊗≫ n'.inv ▷ K ⊗≫ P' ◁ ll.hom ⊗≫ 𝟙 P') ▷ C ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (nP.hom ⊗≫ U₀ ◁ (TP ◁ rr.inv ⊗≫ (k.hom ≫ μ'.hom) ▷ K) ⊗≫
        n'.inv ▷ K ⊗≫ P' ◁ ll.hom ⊗≫ 𝟙 P') ▷ C ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = (α_ P U C).inv ≫ μ.hom ▷ C := by rw [key]; bicategory
    _ = _ := by simp

/-- A cup and a cap in front of an open forest. -/
theorem cupCap_openForest (hu : UnitsAgree l r) {q : ℕ} {L : List PUnit.{o + 1}}
    (cs : NestColouring q L) :
    α_ _ _ _ ≪≫ whiskerLeftIso (cupHead i (nest (letterObj a) L)) (capCell e r cs) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (unitCell l (0 : Fin (q + 1)) (cs.map Fin.succ))
          (capHead e (slots a q)) =
      (BicatSquare.paste (cupHeadNat i (openForest m i q cs))
          (capHeadNat e (openForest m i q cs))).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapCell (ColourMap.add m i q) (Iso.refl _) cs) _ := by
  have hz := cupHeadNat_natural (i := i) (mapCell (ColourMap.add m i q) (Iso.refl _) cs).hom
  have hc : (cupHeadNat i (openForest m i q cs ≫ cupHead i (slots a q))).hom = _ :=
    congrArg Iso.hom (cupHeadNat_comp i)
  simp only [capCell, unitCell]
  exact cupCapPast (cupHeadNat i (openForest m i q cs))
    (capHeadNat e (openForest m i q cs)) (compTensorLeft a _ _) _
    (cupHeadNat i (cupHead i (slots a q))) _
    (mapCell (ColourMap.add m i q) (Iso.refl _) cs)
    (tensorIso (Iso.refl (𝟙 a)) (mapCell (ColourMap.add m i q) (Iso.refl _) cs))
    (pantsRightUnit r (slots a q)) (pantsLeftUnit l (slots a q))
    hz hc (hu q)

end BordismPresentation.Push.Forest
