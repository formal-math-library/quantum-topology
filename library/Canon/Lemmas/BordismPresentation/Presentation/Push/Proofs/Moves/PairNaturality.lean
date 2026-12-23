/-
The carrying of colours past a pair is natural along squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural

/-!
# Pairs past squares

A square along which three colours are carried, commuting with the passages of the first past the
two others, commutes with the carrying of the first past the pair of the two others.  So the square
of a pair respects what is carried.

## Main results

* `Push.Forest.isCompatible_pairCarries`, `Push.Forest.respects_pairSquare`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (k : unit ⟶ tensorObj a a) {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {F : X ⟶ Y}

/-- A colour carried past an inserted pair is natural. -/
theorem isCompatible_coevCarries (e : Carries p r F) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat k F))
        e.shift.shift)
      (BicatSquare.paste e (coevHeadNat k F))
      (whiskerLeftIso _ (shiftTwice p).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlide k a X) _ ≪≫ (coevHeadNat k p).symm)
      (whiskerLeftIso _ (shiftTwice r).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlide k a Y) _ ≪≫ (coevHeadNat k r).symm) := by
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_shiftTwice e).symm
      | exact coevHeadSlide_natural k (𝟙 a) F
      | exact (isCompatible_coevHeadNat_squares (obj := fun _ : PUnit.{1} => a)
          (a := PUnit.unit) (b := PUnit.unit) k e).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- A square respects what is carried past its two sides when it commutes with the carrying. -/
theorem respects_of_isCompatible {X' Y' : M} {p' : tensorObj a X' ⟶ X'}
    {r' : tensorObj a Y' ⟶ Y'} {G : X' ⟶ Y'} {A : X ⟶ X'} {B : Y ⟶ Y'}
    {π : BicatSquare A B F G} {e : Carries p r F} {e' : Carries p' r' G} {a' : Carries p p' A}
    {b' : Carries r r' B}
    (h : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) π) e')
      (BicatSquare.paste e π) a' b') :
    Respects π (e.comp b') (a'.comp e') := by
  have hT : (BicatSquare.tensor (BicatSquare.id (𝟙 a)) π).hom =
      (compTensorLeft a F B).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) π.hom ≫
        (compTensorLeft a A G).inv := by
    simp [unitors_equal]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp
  rw [show BicatSquare.tensor (BicatSquare.id (𝟙 a)) π =
    compTensorLeft a F B ≪≫ tensorIso (Iso.refl _) π ≪≫ (compTensorLeft a A G).symm from
      Iso.ext hT] at h
  simp only [BicatSquare.IsCompatible] at h
  simp only [Respects, BicatSquare.IsNatural]
  dsimp only [Carries.comp, BicatSquare.changeSides]
  generalize compTensorLeft a F B = C, compTensorLeft a A G = C' at h ⊢
  dsimp only [BicatSquare.paste, BicatSquare.comp] at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc] at h ⊢
  generalize (tensorIso (Iso.refl (𝟙 a)) π).hom = T at h ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ C.inv ▷ r' ⊗≫ (tensorHom (𝟙 a) F ◁ b'.hom ≫ (α_ _ _ _).inv ≫ e.hom ▷ B ≫
          (α_ _ _ _).hom ≫ p ◁ π.hom ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((C.inv ≫ C.hom) ≫ T) ▷ r' ⊗≫ C'.inv ▷ r' ⊗≫ tensorHom (𝟙 a) A ◁ e'.hom ⊗≫
          a'.hom ▷ G ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

variable {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (β : m ≅ braiding a a ≫ m) {q q' : ℕ} {H : slots a q ⟶ slots a q'} {c d x : Fin q}
  {c' d' x' : Fin q'}

/-- A colour carried past a pair is natural along squares which commute with its passages past
the two colours of the pair. -/
theorem isCompatible_pairCarries (ec : Carries (act m q c) (act m q' c') H)
    (ed : Carries (act m q d) (act m q' d') H) (ex : Carries (act m q x) (act m q' x') H)
    (hc : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ec) ex)
      (BicatSquare.paste ex.shift ec) (pass m α β q x c) (pass m α β q' x' c'))
    (hd : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed) ex)
      (BicatSquare.paste ex.shift ed) (pass m α β q x d) (pass m α β q' x' d')) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairSquare k ec ed)) ex)
      (BicatSquare.paste ex (pairSquare k ec ed))
      (pairCarries m α β k c d x) (pairCarries m α β k c' d' x') :=
  isCompatible_carriesComp (isCompatible_coevCarries k ex)
    (isCompatible_carriesComp (isCompatible_shift hd) hc)

/-- The square of a pair respects a carried colour. -/
theorem respects_pairSquare (ec : Carries (act m q c) (act m q' c') H)
    (ed : Carries (act m q d) (act m q' d') H) (ex : Carries (act m q x) (act m q' x') H)
    (hc : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ec) ex)
      (BicatSquare.paste ex.shift ec) (pass m α β q x c) (pass m α β q' x' c'))
    (hd : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed) ex)
      (BicatSquare.paste ex.shift ed) (pass m α β q x d) (pass m α β q' x' d')) :
    Respects (pairSquare k ec ed) (ex.comp (pairCarries m α β k c' d' x'))
      ((pairCarries m α β k c d x).comp ex) :=
  respects_of_isCompatible (isCompatible_pairCarries k α β ec ed ex hc hd)

end BordismPresentation.Push.Forest
