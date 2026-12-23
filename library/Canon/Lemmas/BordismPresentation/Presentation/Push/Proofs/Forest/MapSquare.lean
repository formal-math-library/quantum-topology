/-
Maps of colours as squares between open forests.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities

/-!
# The square of a map of colours

The cell by which a map of colours carries an open forest, read as a square with an identity side,
is built letter by letter from the squares by which the map carries the colours.

## Main definitions

* `Push.Forest.mapSquare`: the square of a map of colours at an open forest.

## Main results

* `Push.Forest.mapSquare_cons`: at a further letter.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' : ℕ} (F : ColourMap m q q')
  (h : addAll i q ≫ F.hom ≅ addAll i q') {L : List PUnit.{o + 1}}

/-- The square of a map of colours at an open forest. -/
abbrev mapSquare (cs : NestColouring q L) :
    BicatSquare (openForest m i q cs) (openForest m i q' (cs.map F.toFun)) (𝟙 _) F.hom :=
  λ_ _ ≪≫ (mapCell F h cs).symm

/-- A factor in front of a square, by the comparisons of composites. -/
theorem tensor_id_hom {X Y X' Y' : M} {u : X ⟶ Y} {v : X' ⟶ Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (s : BicatSquare u v f g) :
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s).hom =
      (compTensorLeft a f v).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) s.hom ≫ (compTensorLeft a u g).inv := by
  simp [unitors_equal]
  erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
  simp

/-- The square of a map of colours at a further letter. -/
theorem mapSquare_cons (x : Fin q) (cs : NestColouring q L) :
    mapSquare F h (L := PUnit.unit :: L) (x, cs) =
      BicatSquare.changeSides (tensorId a _) (Iso.refl _)
        (stepSquare (mapSquare F h cs) (F.carries x)) := by
  have hC := compTensorLeft_id_comp a (openForest m i q' (cs.map F.toFun))
  have hT : tensorHom₂ (𝟙 (𝟙 a))
        ((λ_ (openForest m i q' (cs.map F.toFun))).hom ≫ (mapCell F h cs).inv) =
      tensorHom₂ (𝟙 (𝟙 a)) (λ_ _).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (mapCell F h cs).inv := by
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  ext
  change (λ_ _).hom ≫ (α_ _ _ _ ≪≫ whiskerLeftIso _ (F.carries x).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft a _ _ ≪≫
        tensorIso (Iso.refl _) (mapCell F h cs)) _).inv =
    (tensorId a _).inv ▷ _ ≫ ((α_ _ _ _).inv ≫
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (mapSquare F h cs)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ (F.carries x).hom ≫ (α_ _ _ _).inv) ≫ _ ◁ 𝟙 _
  rw [tensor_id_hom]
  generalize compTensorLeft a (openForest m i q cs) F.hom = C
  generalize compTensorLeft a (𝟙 (nest (letterObj a) L)) (openForest m i q' (cs.map F.toFun)) = A
    at hC ⊢
  generalize tensorId a (nest (letterObj a) L) = J at hC ⊢
  simp only [mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, comp_whiskerRight, Category.assoc,
    Bicategory.whiskerLeft_id, Category.comp_id, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv,
    Iso.refl_inv]
  rw [hT, comp_whiskerRight]
  generalize tensorHom₂ (𝟙 (𝟙 a)) (λ_ (openForest m i q' (cs.map F.toFun))).hom = ℓ at hC ⊢
  change (λ_ (tensorHom (𝟙 a) (openForest m i q' (cs.map F.toFun)) ≫
      act m q' (F.toFun x))).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (mapCell F h cs).inv ▷ _ ≫ _ = _
  generalize tensorHom₂ (𝟙 (𝟙 a)) (mapCell F h cs).inv = ζ
  let p' := act m q' (F.toFun x)
  calc
    _ = 𝟙 _ ⊗≫ (J.inv ▷ tensorHom (𝟙 a) (openForest m i q' (cs.map F.toFun)) ≫ A.hom ≫ ℓ) ▷ p'
          ⊗≫ (ζ ▷ p' ≫ C.inv ▷ p' ≫ (α_ _ _ _).hom ≫
            _ ◁ (F.carries x).hom ≫ (α_ _ _ _).inv) := by
      rw [hC]; bicategory
    _ = _ := by bicategory

end BordismPresentation.Push.Forest
