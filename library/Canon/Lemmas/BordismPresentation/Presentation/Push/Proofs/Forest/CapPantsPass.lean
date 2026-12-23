/-
A cap slid past the pants at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsEq
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects

/-!
# A cap and pants in either order

The slide of the cap respects what the newest colour carries: behind the pants it is their
square, and at the head it is the passage through the exchange, which agree.

## Main results

* `Push.Forest.respects_capSlide_newest`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  (e : a ⟶ unit) (m : tensorObj a a ⟶ a)

/-- The slide of the cap respects the pants behind it and those at the head. -/
theorem respects_capSlide_newest :
    Respects
      ((ρ_ _).symm ≪≫ (capSlide e X).symm :
        tensorHom (𝟙 a) (capHead e X) ≅ swapHead a a X ≫ capHead e (tensorObj a X))
      (pantsHeadNat m (capHead e X)) ((pantsSwap m X).comp (capCarries e (pantsHead m X))) := by
  have h : capThroughSwap e m X = (pantsHeadNat m (capHead e X)).symm := capThroughSwap_eq e m X
  have h₁ : passSwap m a X = pantsSwap m X := rfl
  have h₂ : ∀ Y : M, capPast e a Y = capSlide e Y := fun _ => rfl
  have h₃ : BicatSquare.paste (BicatSquare.tensor (BicatSquare.idSides e)
        (BicatSquare.id (pantsHead m X))) (leftUnitorNat (pantsHead m X)) =
      capHeadNat e (pantsHead m X) := rfl
  have h' : pantsHeadNat m (capHead e X) = (capThroughSwap e m X).symm := by
    rw [h, Iso.symm_symm_eq]
  rw [h']
  simp only [Respects, BicatSquare.IsNatural, capThroughSwap, capCarries, Carries.comp, h₁, h₂]
  rw [h₃]
  generalize capHeadNat e (pantsHead m X) = N
  generalize pantsSwap m X = P
  generalize compTensorLeft a (swapHead a a X) (capHead e (tensorObj a X)) = C
  generalize capSlide e (tensorObj a X) = S₁
  generalize capSlide e X = S₀
  rw [show tensorIso (Iso.refl (𝟙 a)) ((ρ_ _).symm ≪≫ S₀.symm) =
    (tensorIso (Iso.refl (𝟙 a)) (S₀ ≪≫ ρ_ _)).symm from rfl]
  generalize tensorIso (Iso.refl (𝟙 a)) (S₀ ≪≫ ρ_ _) = φ'
  dsimp [whiskerLeftIso, whiskerRightIso, BicatSquare.changeEnds]
  calc
    _ = 𝟙 _ ⊗≫ φ'.inv ▷ pantsHead m X ⊗≫ C.inv ▷ pantsHead m X ⊗≫
          tensorHom (𝟙 a) (swapHead a a X) ◁ S₁.inv ▷ pantsHead m X ⊗≫
          (tensorHom (𝟙 a) (swapHead a a X) ≫ swapHead a a (tensorObj a X)) ◁ N.inv ⊗≫
          P.hom ▷ capHead e (tensorObj a X) ⊗≫
          pantsHead m (tensorObj a X) ◁ 𝟙 (swapHead a a X ≫ capHead e (tensorObj a X)) := by
      bicategory
    _ = 𝟙 _ ⊗≫ φ'.inv ▷ pantsHead m X ⊗≫ C.inv ▷ pantsHead m X ⊗≫
          tensorHom (𝟙 a) (swapHead a a X) ◁ S₁.inv ▷ pantsHead m X ⊗≫
          (tensorHom (𝟙 a) (swapHead a a X) ≫ swapHead a a (tensorObj a X)) ◁ N.inv ⊗≫
          P.hom ▷ capHead e (tensorObj a X) ⊗≫
          pantsHead m (tensorObj a X) ◁ (S₀.hom ≫ S₀.inv) := by
      rw [Iso.hom_inv_id]
    _ = _ := by bicategory

end BordismPresentation.Push.Forest
