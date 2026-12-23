/-
The scan of an interchange of a layer at the head with a layer behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PathScan

/-!
# Interchanges on open forests

A layer at the head followed by one behind its letters is interchanged with them by the square of
the 1-cell of the first past what follows it.  When that square commutes with the cells by which
the two layers scan, up to a cell between the effects, the scanned interchange is that cell.

## Main results

* `Push.interchangeScan_eq`: the cell between the scanned open forests.
* `Push.openConjugate_inv`: the scan of an inverse cell.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The scanned interchange: the head layers `f₁`, `f₁'` are `g₁`, `g₁'`, the layers behind their
letters are `F`, `G`, the cells `M`, `M'`, `s₁`, `s₂` are the scans and `ψ` compares the
effects. -/
theorem interchangeScan_eq {B : Type u₁} [Bicategory.{w, v} B] {P₀ P₁ Q₀ Q₁ S₀ S₁ T₀ T₁ S : B}
    {f₁ g₁ : P₀ ⟶ P₁} {f₁' g₁' : Q₀ ⟶ Q₁} {F F₀ : P₁ ⟶ Q₁} {G G₀ : P₀ ⟶ Q₀}
    {u₀ : P₀ ⟶ S₀} {K : S₀ ⟶ S₁} {u₁ : P₁ ⟶ S₁} {H : S₁ ⟶ S} {v₁ : Q₁ ⟶ S}
    {w₀ : P₀ ⟶ T₀} {H' : T₀ ⟶ T₁} {v₀ : Q₀ ⟶ T₁} {K' : T₁ ⟶ S}
    (j : f₁ ≅ g₁) (j' : f₁' ≅ g₁') (eF : F ≅ F₀) (eG : G ≅ G₀)
    (X : BicatSquare g₁ g₁' G₀ F₀) (M : g₁ ≫ u₁ ≅ u₀ ≫ K) (s₁ : F ≫ v₁ ≅ u₁ ≫ H)
    (M' : g₁' ≫ v₁ ≅ v₀ ≫ K') (s₂ : G ≫ v₀ ≅ w₀ ≫ H') (ψ : u₀ ≫ K ≫ H ≅ w₀ ≫ H' ≫ K')
    (hc : G₀ ◁ M'.hom ≫ (α_ G₀ v₀ K').inv ≫ (eG.inv ▷ v₀ ≫ s₂.hom) ▷ K' ≫ (α_ w₀ H' K').hom =
      (α_ G₀ g₁' v₁).inv ≫ X.hom ▷ v₁ ≫ (α_ g₁ F₀ v₁).hom ≫
        g₁ ◁ (eF.inv ▷ v₁ ≫ s₁.hom) ≫ (α_ g₁ u₁ H).inv ≫ M.hom ▷ H ≫ (α_ u₀ K H).hom ≫
          ψ.hom)
    (m : f₁ ≫ F ≫ 𝟙 Q₁ ≅ G ≫ f₁' ≫ 𝟙 Q₁)
    (hm : m = (whiskerLeftIso f₁ (λ_ (F ≫ 𝟙 Q₁)).symm ≪≫ (α_ f₁ (𝟙 P₁) (F ≫ 𝟙 Q₁)).symm) ≪≫
      (whiskerRightIso (ρ_ f₁ ≪≫ j) _ ≪≫ whiskerLeftIso g₁ (ρ_ F ≪≫ eF) ≪≫ X.symm ≪≫
        whiskerRightIso (ρ_ G ≪≫ eG).symm g₁' ≪≫
          whiskerLeftIso (G ≫ 𝟙 Q₀) (j'.symm ≪≫ (ρ_ f₁').symm)) ≪≫
      (whiskerLeftIso G (λ_ (f₁' ≫ 𝟙 Q₁)).symm ≪≫
        (α_ G (𝟙 Q₀) (f₁' ≫ 𝟙 Q₁)).symm).symm) :
    (BicatSquare.comp (whiskerRightIso j u₁ ≪≫ M : BicatSquare u₀ u₁ f₁ K)
        (BicatSquare.comp (s₁ : BicatSquare u₁ v₁ F H) (BicatSquare.idSides v₁))).inv ≫
      m.hom ▷ v₁ ≫
        (BicatSquare.comp (s₂ : BicatSquare w₀ v₀ G H')
          (BicatSquare.comp (whiskerRightIso j' v₁ ≪≫ M' : BicatSquare v₀ v₁ f₁' K')
            (BicatSquare.idSides v₁))).hom =
      (whiskerLeftIso u₀ (whiskerLeftIso K (ρ_ H)) ≪≫ ψ ≪≫
        whiskerLeftIso w₀ (whiskerLeftIso H' (ρ_ K').symm)).hom := by
  subst hm
  rw [Iso.inv_comp_eq]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ j.hom ▷ F ▷ v₁ ⊗≫ g₁ ◁ eF.hom ▷ v₁ ⊗≫ X.inv ▷ v₁ ⊗≫ eG.inv ▷ g₁' ▷ v₁ ⊗≫
          G ◁ (j'.inv ≫ j'.hom) ▷ v₁ ⊗≫ G ◁ M'.hom ⊗≫ s₂.hom ▷ K' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ F ▷ v₁ ⊗≫ g₁ ◁ eF.hom ▷ v₁ ⊗≫ X.inv ▷ v₁ ⊗≫
          (eG.inv ▷ (g₁' ≫ v₁) ≫ G ◁ M'.hom) ⊗≫ s₂.hom ▷ K' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ F ▷ v₁ ⊗≫ g₁ ◁ eF.hom ▷ v₁ ⊗≫ X.inv ▷ v₁ ⊗≫
          (G₀ ◁ M'.hom ≫ (α_ G₀ v₀ K').inv ≫ (eG.inv ▷ v₀ ≫ s₂.hom) ▷ K' ≫
            (α_ w₀ H' K').hom) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ F ▷ v₁ ⊗≫ g₁ ◁ eF.hom ▷ v₁ ⊗≫ (X.inv ≫ X.hom) ▷ v₁ ⊗≫
          g₁ ◁ eF.inv ▷ v₁ ⊗≫ g₁ ◁ s₁.hom ⊗≫ M.hom ▷ H ⊗≫ ψ.hom ⊗≫ 𝟙 _ := by
      rw [hc]; bicategory
    _ = 𝟙 _ ⊗≫ j.hom ▷ F ▷ v₁ ⊗≫ g₁ ◁ (eF.hom ≫ eF.inv) ▷ v₁ ⊗≫ g₁ ◁ s₁.hom ⊗≫
          M.hom ▷ H ⊗≫ ψ.hom ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (j.hom ▷ (F ≫ v₁) ≫ g₁ ◁ s₁.hom) ⊗≫ M.hom ▷ H ⊗≫ ψ.hom ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The scan of the inverse of a cell with an invertible scan. -/
theorem openConjugate_inv {q : ℕ} {L L' : List PUnit.{u + 1}} {p p' : Layers RibbonLayer L L'}
    (m : pathValue D p ≅ pathValue D p') {c : NestColouring q L'}
    {X : (pathScan p c).value D ≅ (pathScan p' c).value D}
    (h : openConjugate m.hom c = X.hom) : openConjugate m.inv c = X.inv := by
  refine (Iso.hom_comp_eq_id X).1 ?_
  rw [← h]
  simp [openConjugate]

end BordismPresentation.Push
