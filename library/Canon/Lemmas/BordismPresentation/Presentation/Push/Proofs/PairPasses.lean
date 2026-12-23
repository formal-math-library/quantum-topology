/-
The passage of a pair along composites and related maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ColourMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Pairless
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchangeNatural

/-!
# Passages of pairs

The passage of a pair along a composite is composed of the two passages, and cells which respect
both actions commute with it.

## Main results

* `Push.pairPass_comp`, `Push.pairPass_congr`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorIso tensorHom₂ compTensorLeft
  coevHead coevHeadNat)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r s : ℕ}
  {F : Forest.slots D.obj q ⟶ Forest.slots D.obj r}
  {G : Forest.slots D.obj r ⟶ Forest.slots D.obj s} {a b : Fin q} {a' b' : Fin r}
  {a'' b'' : Fin s}

/-- The passage along a composite is composed of the two passages. -/
theorem pairPass_comp (ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F)
    (eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F)
    (ga : Forest.Carries (Forest.act D.mul r a') (Forest.act D.mul s a'') G)
    (gb : Forest.Carries (Forest.act D.mul r b') (Forest.act D.mul s b'') G) :
    pairPass D (ea.comp ga) (eb.comp gb) =
      BicatSquare.comp (pairPass D ea eb) (pairPass D ga gb) := by
  simp only [pairPass_eq, Forest.pairSquare, Forest.tensor_carriesComp]
  rw [Canon.SymmetricMonoidalBicategoryData.coevHeadNat_comp]
  simp only [Forest.Carries.comp, Canon.SymmetricMonoidalBicategoryData.compTensorLeftTwice,
    compTensorLeft, Iso.trans_assoc, Forest.tensorIso_trans_tensorIso, Iso.trans_refl,
    Iso.refl_trans]
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.changeSides_refl, BicatSquare.comp_paste, BicatSquare.comp_paste]

/-- Cells which respect both actions commute with the passage. -/
theorem pairPass_congr {F' : Forest.slots D.obj q ⟶ Forest.slots D.obj r} {φ : F ≅ F'}
    {ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F}
    {eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F}
    {ea' : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F'}
    {eb' : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F'}
    (ha : Forest.Respects φ ea ea') (hb : Forest.Respects φ eb eb') :
    BicatSquare.IsNatural (pairPass D ea eb) (pairPass D ea' eb') φ.hom φ.hom := by
  rw [pairPass_eq, pairPass_eq]
  exact (Canon.SymmetricMonoidalBicategoryData.coevHeadNat_natural _ φ.hom).paste
    (((BicatSquare.isNatural_id (𝟙 (𝟙 D.obj))).tensor hb).paste ha)

end BordismPresentation.Push
