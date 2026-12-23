/-
Natural maps of colours behind a further slot are natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural

/-!
# Natural maps behind a slot

A natural map of colours behind a further slot, which it keeps, is natural: the pants, the slide
past them and the exchanges at the head are natural in what follows.

## Main results

* `Push.Forest.ColourMap.IsNatural.behind`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {q q' : ℕ} {F : ColourMap m q q'}

/-- A natural map of colours behind a further slot is natural. -/
theorem ColourMap.IsNatural.behind (hF : F.IsNatural α l) : F.behind.IsNatural α l where
  merge c := by
    induction c using Fin.cases with
    | zero => exact pantsAssoc_natural m α F.hom
    | succ c =>
      exact isCompatible_carriesComp (pantsSwap_natural F.hom m)
        (isCompatible_shift (hF.merge c))
  absorb c := by
    induction c using Fin.cases with
    | zero => exact pantsLeftUnit_natural F.hom l
    | succ c =>
      have h := ((cupSwap_natural i F.hom).pasteRight
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries c)))
      exact (isCompatible_paste_assoc _ _ _).symm.trans (h.trans
        ((isCompatible_compTensorLeft _ _ _).trans
          (((isCompatible_refl _).tensor (hF.absorb c)).trans (isCompatible_tensor_id _ _))))
  pass c d h h' := by
    induction c using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => exact absurd rfl h
      | succ d => exact isCompatible_flip (isCompatible_pantsCarries (F.carries d) m)
    | succ c =>
      induction d using Fin.cases with
      | zero => exact isCompatible_pantsCarries (F.carries c) m
      | succ d =>
        have hcd : c ≠ d := fun e => h (congrArg Fin.succ e)
        have hne : F.toFun c ≠ F.toFun d := fun e => h' (congrArg Fin.succ e)
        rw [passDistinct_succ_succ m c d hcd]
        have k := isCompatible_carriesComp (isCompatible_swapCarries (F.carries c))
          (isCompatible_shift (hF.pass c d hcd hne))
        rw [← passDistinct_succ_succ m (F.toFun c) (F.toFun d) hne] at k
        exact k

end BordismPresentation.Push.Forest
