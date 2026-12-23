/-
A colour past a pair commutes with passages.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShiftPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites

/-!
# A colour past a pair commutes with passages

The squares by which two colours pass a pair commute with the passage of one by the other, once
their exchanges with the colours of the pair do.

## Main results

* `Push.Forest.isCompatible_pairCarriesOf_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {q : ℕ}

/-- A colour past a pair commutes with a passage, when its two exchanges do. -/
theorem isCompatible_pairCarriesOf_pass (k : unit ⟶ tensorObj a a) {x y c d : Fin q}
    {pxy : Carries (shift (act m q x)) (act m q x) (act m q y)}
    {pxc : Carries (shift (act m q x)) (act m q x) (act m q c)}
    {pxd : Carries (shift (act m q x)) (act m q x) (act m q d)}
    {pyc : Carries (shift (act m q y)) (act m q y) (act m q c)}
    {pyd : Carries (shift (act m q y)) (act m q y) (act m q d)}
    (hc : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pyc) pxc)
      (BicatSquare.paste pxc.shift pyc)
      ((swapCarries (act m q x)).comp pxy.shift) pxy)
    (hd : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pyd) pxd)
      (BicatSquare.paste pxd.shift pyd)
      ((swapCarries (act m q x)).comp pxy.shift) pxy) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairCarriesOf k pyc pyd))
        (pairCarriesOf k pxc pxd))
      (BicatSquare.paste (pairCarriesOf k pxc pxd).shift (pairCarriesOf k pyc pyd))
      pxy pxy := by
  have hB := isCompatible_carriesComp (isCompatible_swapCarries pxd) (isCompatible_shift hd)
  have h₁ := hB.comp hc
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h₁
  have h₁' := h₁.changeSides (compTensorLeftTwice a a _ _) (Iso.refl _)
  have hS : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pyd.shift.comp pyc))
        (pxd.shift.comp pxc))
      (BicatSquare.paste (pxd.shift.comp pxc).shift (pyd.shift.comp pyc))
      ((swapCarries (shift (act m q x))).comp
        (((swapCarries (act m q x)).comp pxy.shift).shift)) pxy := by
    rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
      BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
    exact h₁'
  have h := (isCompatible_pairShiftPass k pxy).comp hS
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
  simp only [pairCarriesOf]
  rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact h.changeSides (compTensorLeftTwice a a _ _) (Iso.refl _)

end BordismPresentation.Push.Forest
