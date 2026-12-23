import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.InterchangeLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LiftPaths

/-!
# A factor in front of a square followed by a composite

Tensoring on the left with an object distributes over the composites by which a square is carried
along a layer in front and a composite behind.

## Main results

* `CobordismLow.tensor_id_square`: a square tensored with an identity, through the comparisons.
* `CobordismLow.lift_square_step`: the distribution.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- Tensoring on the left respects composites of 2-cells. -/
theorem tensorLeft_comp (x : M) {p q : M} {f g h : p ⟶ q} (η : f ⟶ g) (θ : g ⟶ h) :
    tensorHom₂ (𝟙 (𝟙 x)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 x)) η ≫ tensorHom₂ (𝟙 (𝟙 x)) θ := by
  rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]

/-- A square tensored with an identity on the left, through the comparisons of composition. -/
theorem tensor_id_square (x : M) {p q r s : M} {u : p ⟶ q} {v : r ⟶ s} {f : p ⟶ r} {g : q ⟶ s}
    (σ : BicatSquare u v f g) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 x)) σ).hom =
      (compTensorLeft x f v).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) σ.hom ≫ (compTensorLeft x u g).inv := by
  simp only [BicatSquare.id, unitors_equal, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv, Category.assoc]
  erw [← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M)),
    ← reassoc_of% (HomFunctor.tensorHom₂_comp (B := M))]
  simp

/-- A factor in front of a square carried along a layer and followed by a composite. -/
theorem lift_square_step (x : M) {L L₁ L₂ L' L₁' : M} {f g : L ⟶ L₁} {p : L₁ ⟶ L₂}
    {P : L ⟶ L'} {P' : L₁ ⟶ L₁'} {g' : L' ⟶ L₁'} {q : L₁' ⟶ L₂} (j : f ≅ g) (i : p ≅ P' ≫ q)
    (N : g ≫ P' ≅ P ≫ g') :
    (compTensorLeft x f p).hom ≫
        tensorHom₂ (𝟙 (𝟙 x))
          (j.hom ▷ p ≫ g ◁ i.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ q ≫ (α_ _ _ _).hom) ≫
        (compTensorLeft x P (g' ≫ q)).inv ≫
          tensorHom (𝟙 x) P ◁ (compTensorLeft x g' q).inv =
      tensorHom₂ (𝟙 (𝟙 x)) j.hom ▷ _ ≫
        tensorHom (𝟙 x) g ◁ (tensorHom₂ (𝟙 (𝟙 x)) i.hom ≫ (compTensorLeft x P' q).inv) ≫
        (α_ _ _ _).inv ≫
        ((compTensorLeft x g P').hom ≫ tensorHom₂ (𝟙 (𝟙 x)) N.hom ≫
          (compTensorLeft x P g').inv) ▷ _ ≫ (α_ _ _ _).hom := by
  have h₁ := HomFunctor.compTensorLeft_natural_left x j.hom p
  have h₂ := HomFunctor.compTensorLeft_natural_right x g i.hom
  have h₃ := HomFunctor.compTensorLeft_natural_left x N.hom q
  have a₁ := compTensorLeft_assoc x g P' q
  have a₂ := compTensorLeft_assoc x P g' q
  rw [tensorLeft_comp, tensorLeft_comp, tensorLeft_comp, tensorLeft_comp]
  generalize compTensorLeft x f p = K₁, compTensorLeft x g p = K₂ at h₁ h₂ ⊢
  simp only [Category.assoc, Bicategory.whiskerLeft_comp, comp_whiskerRight]
  have e₁ : (compTensorLeft x g (P' ≫ q)).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ g P' q).inv =
      tensorHom (𝟙 x) g ◁ (compTensorLeft x P' q).inv ≫ (α_ _ _ _).inv ≫
        (compTensorLeft x g P').hom ▷ _ ≫ (compTensorLeft x (g ≫ P') q).hom := by
    rw [← cancel_mono (tensorIso (Iso.refl (𝟙 x)) (α_ g P' q)).hom]
    change _ ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ g P' q).hom = _ ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ g P' q).hom
    simp only [Category.assoc]
    rw [a₁, ← tensorLeft_comp, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have e₂ : (compTensorLeft x (P ≫ g') q).hom ≫ tensorHom₂ (𝟙 (𝟙 x)) (α_ P g' q).hom ≫
      (compTensorLeft x P (g' ≫ q)).inv ≫ tensorHom (𝟙 x) P ◁ (compTensorLeft x g' q).inv =
        (compTensorLeft x P g').inv ▷ _ ≫ (α_ _ _ _).hom := by
    rw [← cancel_epi ((compTensorLeft x P g').hom ▷ tensorHom (𝟙 x) q),
      hom_inv_whiskerRight_assoc, reassoc_of% a₂, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv,
      Category.comp_id]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, reassoc_of% e₁, ← reassoc_of% h₃, e₂]

end CobordismLow
