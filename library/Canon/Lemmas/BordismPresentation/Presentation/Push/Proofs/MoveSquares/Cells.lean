/-
Cells on tails behind 1-cells which maps pass by squares.
-/
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural

/-!
# Cells behind passed 1-cells

A map which passes a 1-cell by a square carries a cell on what follows to one behind the 1-cell.
Equations between composites of such cells are kept when the squares commute with the comparison
of the maps.

## Main definitions

* `Push.passForward`, `Push.passBackward`.

## Main results

* `Push.passForward_eq`, `Push.passBackward_eq`, `Push.passMate_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

section Cells

variable {B : Type u} [Bicategory.{w, v} B] {Q R P K Q₀ R₀ P' K₀ Z : B} {F : Q ⟶ R} {G : R ⟶ K}
  {F' : Q ⟶ P} {G' : P ⟶ K} {H₁ : Q₀ ⟶ R₀} {J₁ : R₀ ⟶ K₀} {H₁' : Q₀ ⟶ P'} {J₁' : P' ⟶ K₀}
  {P₀ : Q₀ ⟶ Q} {P₁ : R₀ ⟶ R} {P₁' : P' ⟶ P} {P₂ : K₀ ⟶ K} {tq : Q ⟶ Z} {tr : R ⟶ Z}
  {tp : P ⟶ Z} {tk : K ⟶ Z} {φ : F ≫ G ≅ F' ≫ G'} {φ₁ : H₁ ≫ J₁ ≅ H₁' ≫ J₁'}

/-- A cell forward behind a 1-cell which the map passes by a square. -/
abbrev passForward {H : Q ⟶ R} {H₀ : Q₀ ⟶ R₀} (s : BicatSquare P₀ P₁ H₀ H)
    (d : tq ⟶ H ≫ tr) : P₀ ≫ tq ⟶ H₀ ≫ P₁ ≫ tr :=
  P₀ ◁ d ≫ (α_ _ _ _).inv ≫ s.inv ▷ tr ≫ (α_ _ _ _).hom

/-- A cell backward behind a 1-cell which the map passes by a square. -/
abbrev passBackward {H : Q ⟶ R} {H₀ : Q₀ ⟶ R₀} (s : BicatSquare P₀ P₁ H₀ H)
    (e : H ≫ tr ⟶ tq) : H₀ ≫ P₁ ≫ tr ⟶ P₀ ≫ tq :=
  (α_ _ _ _).inv ≫ s.hom ▷ tr ≫ (α_ _ _ _).hom ≫ P₀ ◁ e

variable (sF : BicatSquare P₀ P₁ H₁ F) (sG : BicatSquare P₁ P₂ J₁ G)
  (sF' : BicatSquare P₀ P₁' H₁' F') (sG' : BicatSquare P₁' P₂ J₁' G')
  (hφ : BicatSquare.IsNatural (BicatSquare.comp sF sG) (BicatSquare.comp sF' sG') φ₁.hom φ.hom)
include hφ

/-- Cells forward which agree do so behind a 1-cell which the maps pass alike. -/
theorem passForward_eq {dF : tq ⟶ F ≫ tr} {dG : tr ⟶ G ≫ tk} {dF' : tq ⟶ F' ≫ tp}
    {dG' : tp ⟶ G' ≫ tk}
    (hd : dF ≫ F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom = dF' ≫ F' ◁ dG') :
    passForward sF dF ≫ H₁ ◁ passForward sG dG ≫ (α_ _ _ _).inv ≫ φ₁.hom ▷ _ ≫
        (α_ _ _ _).hom = passForward sF' dF' ≫ H₁' ◁ passForward sG' dG' := by
  have h : (BicatSquare.comp sF sG).inv ≫ φ₁.hom ▷ P₂ =
      P₀ ◁ φ.hom ≫ (BicatSquare.comp sF' sG').inv := by
    simp only [BicatSquare.IsNatural] at hφ
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hφ
  simp only [BicatSquare.comp, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] at h
  calc
    _ = 𝟙 _ ⊗≫ P₀ ◁ dF ⊗≫ (sF.inv ▷ tr ≫ (H₁ ≫ P₁) ◁ dG) ⊗≫
          H₁ ◁ sG.inv ▷ tk ⊗≫ φ₁.hom ▷ P₂ ▷ tk ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P₀ ◁ (dF ≫ F ◁ dG) ⊗≫
          ((α_ P₀ F G).inv ≫ sF.inv ▷ G ≫ (α_ H₁ P₁ G).hom ≫ H₁ ◁ sG.inv ≫
            (α_ H₁ J₁ P₂).inv ≫ φ₁.hom ▷ P₂) ▷ tk ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P₀ ◁ (dF ≫ F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom) ⊗≫
          sF'.inv ▷ G' ▷ tk ⊗≫ H₁' ◁ sG'.inv ▷ tk ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ P₀ ◁ dF' ⊗≫ ((P₀ ≫ F') ◁ dG' ≫ sF'.inv ▷ (G' ≫ tk)) ⊗≫
          H₁' ◁ sG'.inv ▷ tk ⊗≫ 𝟙 _ := by
      rw [hd]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- Cells backward which agree do so behind a 1-cell which the maps pass alike. -/
theorem passBackward_eq {eF : F ≫ tr ⟶ tq} {eG : G ≫ tk ⟶ tr} {eF' : F' ≫ tp ⟶ tq}
    {eG' : G' ≫ tk ⟶ tp}
    (hd : F ◁ eG ≫ eF =
      (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom ≫ F' ◁ eG' ≫ eF') :
    H₁ ◁ passBackward sG eG ≫ passBackward sF eF =
      (α_ _ _ _).inv ≫ φ₁.hom ▷ _ ≫ (α_ _ _ _).hom ≫ H₁' ◁ passBackward sG' eG' ≫
        passBackward sF' eF' := by
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hφ
  calc
    _ = 𝟙 _ ⊗≫ H₁ ◁ sG.hom ▷ tk ⊗≫ ((H₁ ≫ P₁) ◁ eG ≫ sF.hom ▷ tr) ⊗≫ P₀ ◁ eF ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ H₁ ◁ sG.hom ▷ tk ⊗≫ sF.hom ▷ G ▷ tk ⊗≫ P₀ ◁ (F ◁ eG ≫ eF) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((α_ H₁ J₁ P₂).hom ≫ H₁ ◁ sG.hom ≫ (α_ H₁ P₁ G).inv ≫ sF.hom ▷ G ≫
          (α_ P₀ F G).hom ≫ P₀ ◁ φ.hom) ▷ tk ⊗≫ P₀ ◁ (F' ◁ eG' ≫ eF') ⊗≫ 𝟙 _ := by
      rw [hd]; bicategory
    _ = 𝟙 _ ⊗≫ φ₁.hom ▷ P₂ ▷ tk ⊗≫ H₁' ◁ sG'.hom ▷ tk ⊗≫
          (sF'.hom ▷ (G' ≫ tk) ≫ (P₀ ≫ F') ◁ eG') ⊗≫ P₀ ◁ eF' ⊗≫ 𝟙 _ := by
      rw [← hφ]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cell backward then forward agree likewise behind such a 1-cell. -/
theorem passMate_eq {eF : F ≫ tr ⟶ tq} {dF' : tq ⟶ F' ≫ tp} {dG : tr ⟶ G ≫ tk}
    {eG' : G' ≫ tk ⟶ tp}
    (hd : eF ≫ dF' = F ◁ dG ≫ (α_ _ _ _).inv ≫ φ.hom ▷ tk ≫ (α_ _ _ _).hom ≫ F' ◁ eG') :
    passBackward sF eF ≫ passForward sF' dF' =
      H₁ ◁ passForward sG dG ≫ (α_ _ _ _).inv ≫ φ₁.hom ▷ _ ≫ (α_ _ _ _).hom ≫
        H₁' ◁ passBackward sG' eG' := by
  have h : sF.hom ▷ G ≫ (α_ _ _ _).hom ≫ P₀ ◁ φ.hom ≫ (α_ _ _ _).inv ≫ sF'.inv ▷ G' =
      (α_ _ _ _).hom ≫ H₁ ◁ sG.inv ≫ (α_ _ _ _).inv ≫ φ₁.hom ▷ P₂ ≫ (α_ _ _ _).hom ≫
        H₁' ◁ sG'.hom ≫ (α_ _ _ _).inv := by
    simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hφ
    rw [← cancel_epi ((α_ H₁ J₁ P₂).hom ≫ H₁ ◁ sG.hom ≫ (α_ H₁ P₁ G).inv)]
    simp only [Category.assoc]
    rw [← reassoc_of% hφ]
    simp
  calc
    _ = 𝟙 _ ⊗≫ sF.hom ▷ tr ⊗≫ P₀ ◁ (eF ≫ dF') ⊗≫ sF'.inv ▷ tp ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (sF.hom ▷ tr ≫ (P₀ ≫ F) ◁ dG) ⊗≫ P₀ ◁ φ.hom ▷ tk ⊗≫
          ((P₀ ≫ F') ◁ eG' ≫ sF'.inv ▷ tp) ⊗≫ 𝟙 _ := by
      rw [hd]; bicategory
    _ = 𝟙 _ ⊗≫ (H₁ ≫ P₁) ◁ dG ⊗≫ (sF.hom ▷ G ≫ (α_ _ _ _).hom ≫ P₀ ◁ φ.hom) ▷ tk ⊗≫
          ((P₀ ≫ F') ◁ eG' ≫ sF'.inv ▷ tp) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (H₁ ≫ P₁) ◁ dG ⊗≫
          (sF.hom ▷ G ≫ (α_ _ _ _).hom ≫ P₀ ◁ φ.hom ≫ (α_ _ _ _).inv ≫ sF'.inv ▷ G') ▷ tk ⊗≫
            (H₁' ≫ P₁') ◁ eG' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ H₁ ◁ (P₁ ◁ dG ≫ (α_ _ _ _).inv ≫ sG.inv ▷ tk) ⊗≫ φ₁.hom ▷ P₂ ▷ tk ⊗≫
          H₁' ◁ (sG'.hom ▷ tk ≫ (α_ _ _ _).hom ≫ P₁' ◁ eG') ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by bicategory

end Cells

end BordismPresentation.Push
