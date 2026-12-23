/-
The compatibility of the braiding with the unit at the head, from the hexagon.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinBase
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinUnit

/-!
# The braiding and the unit at the head

The flip of a passage by a braiding is the passage by its reverse.  So by the hexagon the braiding
respects the flipped passage and the exchange back followed by the associativity.  The latter
keeps the absorption of a cup, by the naturality of transpositions and Kelly's lemma; hence so
does the former.

## Main results

* `Push.Forest.respects_headPass_flip`: the braiding respects the flipped passage.
* `Push.Forest.braidUnit_of_headHexagon`: the compatibility of the braiding with the unit.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {T W Z : B} {σ : T ⟶ T} {A P' : T ⟶ W}
  {P : W ⟶ Z} (ι : σ ≫ σ ≅ 𝟙 T)

/-- A comparison reversed along an involution. -/
abbrev reverseAlong (g : P' ≅ σ ≫ P') : P' ≅ σ ≫ P' :=
  (λ_ P').symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ g.symm

/-- The reverse of the reverse is the comparison. -/
theorem reverseAlong_reverseAlong (z : IsZigzag ι ι) (g : P' ≅ σ ≫ P') :
    reverseAlong ι (reverseAlong ι g) = g := by
  have hι := whiskerLeft_inv_of_isZigzag z
  ext
  simp only [reverseAlong, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc
    _ = 𝟙 P' ⊗≫ (ι.inv ▷ P' ≫ (σ ≫ σ) ◁ g.hom) ⊗≫ σ ◁ ι.hom ▷ P' ⊗≫ 𝟙 (σ ≫ P') := by
      bicategory
    _ = g.hom ⊗≫ (𝟙 σ ⊗≫ ι.inv ▷ σ ⊗≫ 𝟙 (σ ≫ σ ≫ σ)) ▷ P' ⊗≫ σ ◁ ι.hom ▷ P' ⊗≫
          𝟙 (σ ≫ P') := by
      rw [← whisker_exchange]; bicategory
    _ = g.hom ⊗≫ (σ ◁ ι.inv) ▷ P' ⊗≫ σ ◁ ι.hom ▷ P' ⊗≫ 𝟙 (σ ≫ P') := by
      rw [hι]; bicategory
    _ = g.hom ⊗≫ σ ◁ (ι.inv ≫ ι.hom) ▷ P' ⊗≫ 𝟙 (σ ≫ P') := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The flip of a passage is the passage by the reversed comparison. -/
theorem flip_passage (pA : A ≫ P ≅ P' ≫ P) (g : P' ≅ σ ≫ P') :
    (λ_ (A ≫ P)).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso σ ((α_ σ A P).symm ≪≫
          (pA ≪≫ whiskerRightIso g P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso σ pA.symm ≪≫
            (α_ _ _ _).symm).symm) ≪≫ (α_ σ A P).symm =
      pA ≪≫ whiskerRightIso (reverseAlong ι g) P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso σ pA.symm ≪≫
        (α_ _ _ _).symm := by
  ext
  simp only [reverseAlong, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (ι.inv ▷ (A ≫ P) ≫ (σ ≫ σ) ◁ pA.hom) ⊗≫ σ ◁ g.inv ▷ P ⊗≫ σ ◁ pA.inv ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv} {β : m ≅ braiding a a ≫ m} {Y : M}

/-- With the hexagon, the braiding of the two newest slots respects the flipped passage of a
colour by itself and the exchange back followed by the associativity. -/
theorem respects_headPass_flip (hx : HeadHexagon α β Y) :
    Respects (pantsBraid m β Y) (headPass α β Y).flip
      ((pantsSwapBack m Y).comp (pantsAssoc α Y)) := by
  have z := isZigzag_swapHeadInvolution a a (tensorObj a Y)
  rw [show (headPass α β Y).flip = _ from flip_passage (swapHeadInvolution a a (tensorObj a Y))
    (pantsAssoc α Y) (pantsBraid m β (tensorObj a Y))]
  exact isNatural_reverse (swapHeadInvolution a a (tensorObj a Y)) (pantsAssoc α Y)
    (reverseAlong (swapHeadInvolution a a (tensorObj a Y)) (pantsBraid m β (tensorObj a Y)))
    (pantsBraid m β Y) (pantsBraid m β (tensorObj a Y))
    (pantsSlide m Y) (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m β Y)) (compTensorLeft a _ _) z
    (reverseAlong_reverseAlong _ z _).symm hx

/-- **The hexagon gives the compatibility of the braiding with the unit at the head.** -/
theorem braidUnit_of_headHexagon (hP : ∀ q, HeadPentagon α (slots a q))
    (hT : ∀ q, HeadTriangle α l r (slots a q))
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hx : ∀ q, HeadHexagon α β (slots a q)) : BraidUnit α l β := fun q =>
  (respects_headPass_flip (hx q)).isCompatible_absorb
    (Carries.isCompatible_comp_absorb (e := pantsSwapBack m (slots a q))
      (e' := pantsAssoc α (slots a q)) ((ht q).absorb (Fin.succ 0))
      (pantsAssoc_leftUnit (hP q) (hT q) (hT (q + 1))))

end BordismPresentation.Push.Forest
