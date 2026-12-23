/-
Joining exactly two colours is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadHexagon

/-!
# The join of two colours

The join of exactly two colours is natural: at the newest colour by the pentagon and the unit law
at the head, and at the other, read by the hexagon as a transposition followed by the newest one.
With the transpositions this makes every join natural.

## Main results

* `Push.Forest.Carries.isCompatible_comp_merge`, `Push.Forest.Carries.isCompatible_comp_absorb`:
  composites of carrying 1-morphisms keep compatibility.
* `Push.Forest.isNatural_join_zero`: the join of two colours is natural.
* `Push.Forest.isNatural_join`: joins of colours are natural.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv} {β γ : m ≅ braiding a a ≫ m}

section

variable {X Y Z : M} {F : X ⟶ Y} {G : Y ⟶ Z} {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y}
  {p'' : tensorObj a Z ⟶ Z} {e : Carries p p' F} {e' : Carries p' p'' G}

/-- Composites are compatible with merges. -/
theorem Carries.isCompatible_comp_merge {μ : tensorHom (𝟙 a) p ≫ p ≅ pantsHead m X ≫ p}
    {μ' : tensorHom (𝟙 a) p' ≫ p' ≅ pantsHead m Y ≫ p'}
    {μ'' : tensorHom (𝟙 a) p'' ≫ p'' ≅ pantsHead m Z ≫ p''}
    (h : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e) e)
      (BicatSquare.paste (pantsHeadNat m F) e) μ μ')
    (h' : IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e')
      (BicatSquare.paste (pantsHeadNat m G) e') μ' μ'') :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (e.comp e')) (e.comp e'))
      (BicatSquare.paste (pantsHeadNat m (F ≫ G)) (e.comp e')) μ μ'' := by
  have k := h.comp h'
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at k
  rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
    BicatSquare.paste_changeSides]
  exact k.changeSides _ _

/-- Composites are compatible with absorptions. -/
theorem Carries.isCompatible_comp_absorb {μ : cupHead i X ≫ p ≅ 𝟙 X}
    {μ' : cupHead i Y ≫ p' ≅ 𝟙 Y} {μ'' : cupHead i Z ≫ p'' ≅ 𝟙 Z}
    (h : IsCompatible (BicatSquare.paste (cupHeadNat i F) e) (BicatSquare.id F) μ μ')
    (h' : IsCompatible (BicatSquare.paste (cupHeadNat i G) e') (BicatSquare.id G) μ' μ'') :
    IsCompatible (BicatSquare.paste (cupHeadNat i (F ≫ G)) (e.comp e')) (BicatSquare.id (F ≫ G))
      μ μ'' := by
  have k := h.comp h'
  rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at k
  rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]
  exact k

end

/-- The join of exactly two colours is natural. -/
theorem isNatural_join_zero (hP : HeadPentagon α (slots a 0))
    (hT : HeadTriangle α l r (slots a 0)) (hT' : HeadTriangle α l r (slots a 1))
    (ht : (ColourMap.transpose (m := m) 0).IsNatural α l) (hx : HeadHexagon α γ (slots a 0))
    (hγ : pantsBraid m γ (slots a 1) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a 1)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a 1)).symm) :
    (ColourMap.join α β 0).IsNatural α l := by
  have hA := pantsAssoc_leftUnit hP hT hT'
  have H := respects_headPass (β := β) hx hγ
  refine ⟨fun c => ?_, fun c => ?_, fun c d _ h' => absurd (Fin.subsingleton_one.elim _ _) h'⟩
  · induction c using Fin.cases with
    | zero => exact hP
    | succ c =>
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact H.isCompatible_merge
        (Carries.isCompatible_comp_merge (e := pantsSwapBack m (slots a 0))
          (e' := pantsAssoc α (slots a 0)) (ht.merge (Fin.succ 0)) hP)
  · induction c using Fin.cases with
    | zero => exact hA
    | succ c =>
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact H.isCompatible_absorb
        (Carries.isCompatible_comp_absorb (e := pantsSwapBack m (slots a 0))
          (e' := pantsAssoc α (slots a 0)) (ht.absorb (Fin.succ 0)) hA)

/-- Joins of colours are natural. -/
theorem isNatural_join (hP : HeadPentagon α (slots a 0))
    (hT : HeadTriangle α l r (slots a 0)) (hT' : HeadTriangle α l r (slots a 1))
    (ht : ∀ k, (ColourMap.transpose (m := m) k).IsNatural α l)
    (hx : HeadHexagon α γ (slots a 0))
    (hγ : pantsBraid m γ (slots a 1) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a 1)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a 1)).symm) (q : ℕ) :
    (ColourMap.join α β q).IsNatural α l :=
  isNatural_join_of_zero β ht (isNatural_join_zero hP hT hT' (ht 0) hx hγ) q

end BordismPresentation.Push.Forest
