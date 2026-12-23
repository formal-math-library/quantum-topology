/-
A colour passes two merged colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinBraid
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality

/-!
# A colour passes merged colours

Passing a colour twice past another one and merging is merging and passing it once.  Turned over,
this is the compatibility of the merge with the action of a colour, with the reverse braiding in
place of the braiding.

## Main results

* `Push.Forest.pass_flip`: the passage by the reverse braiding is the passage turned over.
* `Push.Forest.isCompatible_pass_merge`, `Push.Forest.respects_merge_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β γ : m ≅ braiding a a ≫ m}

/-- The passage by the reverse braiding is the passage turned over. -/
theorem pass_flip {q : ℕ}
    (hγ : pantsBraid m γ (slots a q) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a q)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a q)).symm)
    (x c : Fin q) : (pass m α β q x c).flip = pass m α γ q c x := by
  by_cases e : x = c
  · subst e
    simp only [pass, dif_pos, passSelf]
    rw [show Carries.flip (_ : Carries (shift (act m q x)) (act m q x) (act m q x)) = _ from
      flip_passage (swapHeadInvolution a a (slots a q)) (merge m α q x)
        (pantsBraid m β (slots a q))]
    simp only [hγ]
  · rw [pass, dif_neg e, pass, dif_neg (Ne.symm e), passDistinct_symm m x c e]

/-- A colour passed by two merged colours one after the other is passed by their merge. -/
theorem isCompatible_pass_merge
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α γ q).IsNatural α l)
    (hγ : ∀ q, pantsBraid m γ (slots a q) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a q)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a q)).symm)
    {q : ℕ} (x c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
        (pass m α β q x c))
      (BicatSquare.paste (pass m α β q x c).shift (merge m α q c))
      (pantsCarries m (act m q x)) (pass m α β q x c) := by
  have hM : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α γ q c x))
        (pass m α γ q c x))
      (BicatSquare.paste (pantsHeadNat m (act m q x)) (pass m α γ q c x))
      (merge m α (q + 1) c.succ) (merge m α q c) := isCompatible_merge_pass ht hj q c x
  rw [← pass_flip (hγ q) x c] at hM
  refine collide_of_merge (swapHeadInvolution a a (slots a q))
    (swapHeadInvolution a a (slots a (q + 1)))
    (cancelTensorLeft a (swapHeadInvolution a a (slots a q)))
    (compTensorLeft a _ _) (compTensorLeft a _ _) (pass m α β q x c) (merge m α q c)
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q x c))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q x c).flip)
    (swapHeadNat (𝟙 a) (𝟙 a) (act m q c))
    (pantsHeadNat m (act m q x)) (pantsSlide m (slots a q))
    (pantsSwap m (slots a q)) ?_ ?_ ?_ ?_ ?_ hM
  · exact whiskerLeft_inv_of_isZigzag (isZigzag_swapHeadInvolution a a _)
  · refine whiskerLeft_inv_of_isZigzag ?_
    rw [cancelTensorLeft_eq]
    exact IsZigzag.map (SymmetricMonoidalHomomorphism.leftTensoring a)
      (isZigzag_swapHeadInvolution a a (slots a q))
  · rw [tensor_id_eq_leftTensoring, tensor_id_eq_leftTensoring, cancelTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact mapPseudofunctor_flip (SymmetricMonoidalHomomorphism.leftTensoring a) _ _
  · refine (pantsSwap_slide m (slots a q)).trans ?_
    dsimp [swapPair, slots]
    bicategory
  · have h := swapHeadInvolution_natural (𝟙 a) (𝟙 a) (act m q c)
    simp only [BicatSquare.IsCompatible] at h
    dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso] at h
    calc
      _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) (tensorHom (𝟙 a) (act m q c)) ◁
            (swapHeadInvolution a a (slots a q)).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [h]; bicategory

/-- The merge of a colour respects the passages of a colour by the merged ones. -/
theorem respects_merge_pass
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α γ q).IsNatural α l)
    (hγ : ∀ q, pantsBraid m γ (slots a q) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a q)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a q)).symm)
    {q : ℕ} (x c : Fin q) :
    Respects (merge m α q c) ((pass m α β q x c).shift.comp (pass m α β q x c))
      ((pantsCarries m (act m q x)).comp (pass m α β q x c)) :=
  respects_of_isCompatible (isCompatible_pass_merge ht hj hγ x c)

end BordismPresentation.Push.Forest
