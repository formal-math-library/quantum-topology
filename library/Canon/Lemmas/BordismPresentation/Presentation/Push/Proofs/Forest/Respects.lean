/-
Cells which respect carried actions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Carried
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cubes
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# Cells respecting carried actions

A cell between two 1-morphisms which carry one action to another respects them when it commutes
with the two squares.  Such cells are closed under composition, inversion, whiskering with
carrying 1-morphisms and putting a factor in front, and contain the associators and unitors of
composition.  A flipped exchange of two actions is flipped back by flipping it again.

## Main definitions

* `Push.Forest.Respects`: the condition.

## Main results

* `Push.Forest.Respects.trans`, `Push.Forest.Respects.symm`, `Push.Forest.Respects.whiskerLeft`,
  `Push.Forest.Respects.whiskerRight`, `Push.Forest.respects_assoc`,
  `Push.Forest.respects_leftUnitor`, `Push.Forest.respects_rightUnitor`,
  `Push.Forest.respects_compTensorLeft`.
* `Push.Forest.Carries.flip_flip`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Z W : M}
  {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {p'' : tensorObj a Z ⟶ Z}
  {r : tensorObj a W ⟶ W}

/-- A cell between carrying 1-morphisms which commutes with their squares. -/
def Respects {F G : X ⟶ Y} (φ : F ≅ G) (e : Carries p p' F) (e' : Carries p p' G) : Prop :=
  BicatSquare.IsNatural e e' (tensorIso (Iso.refl (𝟙 a)) φ).hom φ.hom

/-- An identity respects. -/
theorem respects_refl {F : X ⟶ Y} (e : Carries p p' F) : Respects (Iso.refl F) e e := by
  simp only [Respects, tensorIso_refl]
  exact BicatSquare.isNatural_refl e

/-- Composites respect. -/
theorem Respects.trans {F G H : X ⟶ Y} {φ : F ≅ G} {ψ : G ≅ H} {e : Carries p p' F}
    {e' : Carries p p' G} {e'' : Carries p p' H} (h : Respects φ e e') (h' : Respects ψ e' e'') :
    Respects (φ ≪≫ ψ) e e'' := by
  have k := BicatSquare.IsNatural.trans h h'
  simp only [Respects] at k ⊢
  convert k using 1
  swap; · rfl
  change tensorHom₂ (𝟙 _) (φ.hom ≫ ψ.hom) = tensorHom₂ (𝟙 _) φ.hom ≫ tensorHom₂ (𝟙 _) ψ.hom
  rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]

/-- Inverses respect. -/
theorem Respects.symm {F G : X ⟶ Y} {φ : F ≅ G} {e : Carries p p' F} {e' : Carries p p' G}
    (h : Respects φ e e') : Respects φ.symm e' e :=
  BicatSquare.IsNatural.inv_cells h

/-- A respecting cell behind a carrying 1-morphism respects. -/
theorem Respects.whiskerLeft {F : X ⟶ Y} (e : Carries p p' F) {G H : Y ⟶ Z} {ψ : G ≅ H}
    {e₁ : Carries p' p'' G} {e₂ : Carries p' p'' H} (h : Respects ψ e₁ e₂) :
    Respects (whiskerLeftIso F ψ) (e.comp e₁) (e.comp e₂) := by
  refine ((BicatSquare.isNatural_refl e).comp h).changeSides ?_ ?_
  · simp only [id_whiskerRight, Category.id_comp, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, whiskerLeftIso_hom]
    exact (HomFunctor.compTensorLeft_natural_right a F ψ.hom).symm
  · simp

/-- A respecting cell in front of a carrying 1-morphism respects. -/
theorem Respects.whiskerRight {G H : X ⟶ Y} {ψ : G ≅ H} {e₁ : Carries p p' G}
    {e₂ : Carries p p' H} (h : Respects ψ e₁ e₂) {F : Y ⟶ Z} (e : Carries p' p'' F) :
    Respects (whiskerRightIso ψ F) (e₁.comp e) (e₂.comp e) := by
  refine (BicatSquare.IsNatural.comp h (BicatSquare.isNatural_refl e)).changeSides ?_ ?_
  · simp only [Bicategory.whiskerLeft_id, Category.comp_id, PrelaxFunctor.map₂Iso_hom,
      Iso.prod_hom, Iso.refl_hom, whiskerRightIso_hom]
    exact (HomFunctor.compTensorLeft_natural_left a ψ.hom F).symm
  · simp

/-- The associator of composition respects. -/
theorem respects_assoc {F : X ⟶ Y} {G : Y ⟶ Z} {H : Z ⟶ W} (e : Carries p p' F)
    (e' : Carries p' p'' G) (e'' : Carries p'' r H) :
    Respects (α_ F G H) ((e.comp e').comp e'') (e.comp (e'.comp e'')) := by
  simp only [Carries.comp]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides, BicatSquare.changeSides_changeSides]
  refine (BicatSquare.isNatural_comp_assoc e e' e'').changeSides ?_ ?_
  · have h := compTensorLeft_assoc a F G H
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom] at h ⊢
    exact h
  · simp

/-- The left unitor of composition respects. -/
theorem respects_leftUnitor {F : X ⟶ Y} (e : Carries p p' F) :
    Respects (λ_ F) ((Carries.id p).comp e) e := by
  simp only [Carries.comp, Carries.id]
  rw [BicatSquare.comp_changeSides_left, BicatSquare.changeSides_changeSides]
  refine Eq.subst (motive := fun t => BicatSquare.IsNatural _ t _ _)
    (BicatSquare.changeSides_refl e) ?_
  refine (BicatSquare.isNatural_idSides_comp e).changeSides ?_ ?_
  · have h := compTensorLeft_id_comp a F
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc, Iso.refl_hom,
      Category.comp_id, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
    exact h
  · simp

/-- The right unitor of composition respects. -/
theorem respects_rightUnitor {F : X ⟶ Y} (e : Carries p p' F) :
    Respects (ρ_ F) (e.comp (Carries.id p')) e := by
  simp only [Carries.comp, Carries.id]
  rw [BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
  refine Eq.subst (motive := fun t => BicatSquare.IsNatural _ t _ _)
    (BicatSquare.changeSides_refl e) ?_
  refine (BicatSquare.isNatural_comp_idSides e).changeSides ?_ ?_
  · have h := compTensorLeft_comp_id a F
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, Iso.refl_hom,
      Category.comp_id, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom] at h ⊢
    exact h
  · simp

/-- A respecting cell behind a further factor respects. -/
theorem Respects.shift {F G : X ⟶ Y} {φ : F ≅ G} {e : Carries p p' F} {e' : Carries p p' G}
    (h : Respects φ e e') :
    Respects (tensorIso (Iso.refl (𝟙 a)) φ) e.shift e'.shift := by
  exact (swapHeadNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 a)) φ.hom).paste
    ((BicatSquare.isNatural_id (𝟙 (𝟙 a))).tensor h)

/-- The comparison of composites behind a factor respects. -/
theorem respects_compTensorLeft {F : X ⟶ Y} {G : Y ⟶ Z} (e : Carries p p' F)
    (e' : Carries p' p'' G) :
    Respects (compTensorLeft a F G) (e.shift.comp e'.shift) (e.comp e').shift := by
  have hN := swapHeadNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 a)).hom (𝟙 (F ≫ G))
  rw [swapHeadNat_comp] at hN
  have hT : BicatSquare.IsNatural
      (BicatSquare.tensor (BicatSquare.comp (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a)))
        (BicatSquare.comp e e'))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (e.comp e'))
      (tensorHom₂ (λ_ (𝟙 a)).hom (compTensorLeft a F G).hom)
      (tensorHom₂ (λ_ (𝟙 a)).hom (𝟙 (F ≫ G))) := by
    rw [BicatSquare.id_comp]
    exact (BicatSquare.isNatural_id (λ_ (𝟙 a)).hom).tensor
      (BicatSquare.isNatural_changeSides (BicatSquare.comp e e') (compTensorLeft a F G)
        (Iso.refl _))
  rw [BicatSquare.tensor_comp] at hT
  have hN' := (BicatSquare.isNatural_changeSides _ _ _).trans hN
  have hT' := (BicatSquare.isNatural_changeSides _ _ _).trans hT
  have m₁ : (tensorComp (𝟙 a) (tensorHom (𝟙 a) F) (𝟙 a) (tensorHom (𝟙 a) G)).hom ≫
        tensorHom₂ (λ_ (𝟙 a)).hom (compTensorLeft a F G).hom =
      (tensorComp (𝟙 a) (tensorHom (𝟙 a) F) (𝟙 a) (tensorHom (𝟙 a) G) ≪≫
          tensorIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (tensorComp (𝟙 a) F (𝟙 a) G)).hom ≫
        tensorHom₂ (λ_ (𝟙 a)).hom (tensorHom₂ (λ_ (𝟙 a)).hom (𝟙 (F ≫ G))) := by
    simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp]
    simp
  rw [m₁] at hT'
  have key := hN'.paste hT'
  rw [BicatSquare.comp_paste] at key
  simp only [Respects]
  have h₀ := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) F)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e))
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) G)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e')))
    (compTensorLeft a (tensorHom (𝟙 a) F) (tensorHom (𝟙 a) G))
    (Iso.refl (tensorHom (𝟙 a) F ≫ tensorHom (𝟙 a) G))).inv_cells
  convert h₀.trans key using 1
  · simp only [Iso.trans_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc,
      Iso.inv_hom_id_assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp only [Category.id_comp, Iso.inv_hom_id]
  · simp

variable {q : tensorObj a X ⟶ X}

/-- A flipped exchange flipped again is the exchange. -/
theorem Carries.flip_flip (e : Carries (Forest.shift p) p q) : e.flip.flip = e := by
  have z := isZigzag_swapHeadInvolution a a X
  simp only [IsZigzag] at z
  simp only [Carries.flip]
  generalize swapHeadInvolution a a X = I at z ⊢
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (I.inv ▷ (tensorHom (𝟙 a) q ≫ p) ≫
          (swapHead a a X ≫ swapHead a a X) ◁ e.hom) ⊗≫
          (swapHead a a X ◁ I.hom ≫ (ρ_ _).hom) ▷ (tensorHom (𝟙 a) p ≫ q) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ I.inv ▷ ((swapHead a a X ≫ tensorHom (𝟙 a) p) ≫ q) ⊗≫
          ((α_ _ _ _).inv ≫ I.hom ▷ swapHead a a X ≫ (λ_ _).hom) ▷
            (tensorHom (𝟙 a) p ≫ q) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, z]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ⊗≫ (I.inv ≫ I.hom) ▷ ((swapHead a a X ≫ tensorHom (𝟙 a) p) ≫ q) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end BordismPresentation.Push.Forest
