/-
Cubes of carrying cells from respected squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide

/-!
# Cubes from respected squares

A square of 1-morphisms which respects composites of carrying cells makes the cube of these cells
commute.

## Main results

* `Push.Forest.Respects.isCompatible`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {A₀ A₁ A₂ A₃ X Y Y' Z : B} {p : A₀ ⟶ X} {r : A₁ ⟶ Y}
  {r' : A₂ ⟶ Y'} {s : A₃ ⟶ Z} {g : X ⟶ Y} {h : Y ⟶ Z} {g' : X ⟶ Y'} {h' : Y' ⟶ Z}
  {tg : A₀ ⟶ A₁} {th : A₁ ⟶ A₃} {tg' : A₀ ⟶ A₂} {th' : A₂ ⟶ A₃} {tgh tgh' : A₀ ⟶ A₃}

/-- The cube of composites from the equation read along changed sides. -/
theorem cube_respects (cL : tg ≫ th ≅ tgh) (cR : tg' ≫ th' ≅ tgh') (P : tgh' ≅ tgh)
    (φ : g' ≫ h' ≅ g ≫ h) (A : tg ≫ r ≅ p ≫ g) (T : th ≫ s ≅ r ≫ h) (N : tg' ≫ r' ≅ p ≫ g')
    (R : th' ≫ s ≅ r' ≫ h')
    (he : P.inv ▷ s ≫ cR.inv ▷ s ≫ (α_ _ _ _).hom ≫ tg' ◁ R.hom ≫ (α_ _ _ _).inv ≫
        N.hom ▷ h' ≫ (α_ _ _ _).hom =
      (cL.inv ▷ s ≫ (α_ _ _ _).hom ≫ tg ◁ T.hom ≫ (α_ _ _ _).inv ≫ A.hom ▷ h ≫
        (α_ _ _ _).hom) ≫ p ◁ φ.inv) :
    𝟙 ((tg' ≫ th') ≫ s) ⊗≫ tg' ◁ R.hom ⊗≫ N.hom ▷ h' ⊗≫ p ◁ φ.hom =
      𝟙 ((tg' ≫ th') ≫ s) ⊗≫ (cR.hom ≫ P.hom ≫ cL.inv) ▷ s ⊗≫ tg ◁ T.hom ⊗≫ A.hom ▷ h ⊗≫
        𝟙 (p ≫ g ≫ h) := by
  calc
    _ = (cR.hom ≫ (P.hom ≫ P.inv) ≫ cR.inv) ▷ s ⊗≫ tg' ◁ R.hom ⊗≫ N.hom ▷ h' ⊗≫ p ◁ φ.hom := by
      rw [Iso.hom_inv_id, Category.id_comp, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (cR.hom ≫ P.hom) ▷ s ⊗≫
          (P.inv ▷ s ≫ cR.inv ▷ s ≫ (α_ _ _ _).hom ≫ tg' ◁ R.hom ≫ (α_ _ _ _).inv ≫
            N.hom ▷ h' ≫ (α_ _ _ _).hom) ⊗≫ p ◁ φ.hom := by bicategory
    _ = 𝟙 _ ⊗≫ (cR.hom ≫ P.hom) ▷ s ⊗≫ cL.inv ▷ s ⊗≫ tg ◁ T.hom ⊗≫ A.hom ▷ h ⊗≫
          p ◁ (φ.inv ≫ φ.hom) := by rw [he]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Abstract

variable {X Y Y' Z : M} {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y}
  {r' : tensorObj a Y' ⟶ Y'} {s : tensorObj a Z ⟶ Z} {g : X ⟶ Y} {h : Y ⟶ Z} {g' : X ⟶ Y'}
  {h' : Y' ⟶ Z}

/-- A square of 1-morphisms which respects the composites makes the cube commute. -/
theorem Respects.isCompatible {A : Carries p r g} {T : Carries r s h} {N : Carries p r' g'}
    {R : Carries r' s h'} {φ : BicatSquare g h' g' h}
    (hr : Respects φ.symm (A.comp T) (N.comp R)) :
    IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) φ) T)
      (BicatSquare.paste N φ) A R := by
  rw [show BicatSquare.tensor (BicatSquare.id (𝟙 a)) φ = compTensorLeft a g' h' ≪≫
    tensorIso (Iso.refl (𝟙 a)) φ ≪≫ (compTensorLeft a g h).symm from
      Iso.ext (tensor_id_hom φ)]
  have k := cube_respects (compTensorLeft a g h) (compTensorLeft a g' h')
    (tensorIso (Iso.refl (𝟙 a)) φ) φ A T N R ?_
  · simp only [IsCompatible]
    generalize compTensorLeft a g h = C at k ⊢
    generalize compTensorLeft a g' h' = C' at k ⊢
    generalize tensorIso (Iso.refl (𝟙 a)) φ = P at k ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = 𝟙 _ ⊗≫ (𝟙 ((tensorHom (𝟙 a) g' ≫ tensorHom (𝟙 a) h') ≫ s) ⊗≫
          tensorHom (𝟙 a) g' ◁ R.hom ⊗≫ N.hom ▷ h' ⊗≫ p ◁ φ.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by
        rw [k]
        bicategory
  · simp only [Respects, BicatSquare.IsNatural] at hr
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom, whiskerLeft_id, Category.comp_id, Category.assoc] at hr ⊢
    exact hr

end BordismPresentation.Push.Forest
