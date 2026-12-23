/-
Maps of colours natural in the cells of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Maps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites

/-!
# Natural maps of colours

A map of colours is natural when the squares by which it carries the colours commute with the
merge of each colour, with the absorption of a cup and with the exchange of two colours whose
images differ.  Such maps are closed under composition.

## Main definitions

* `Push.Forest.ColourMap.IsNatural`: the condition.

## Main results

* `Push.Forest.ColourMap.IsNatural.comp`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) {q q' q'' : ℕ}

/-- A map of colours which commutes with merges, absorptions and exchanges of colours. -/
structure ColourMap.IsNatural (F : ColourMap m q q') : Prop where
  /-- It commutes with the merge of each colour. -/
  merge (c : Fin q) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries c)) (F.carries c))
      (BicatSquare.paste (pantsHeadNat m F.hom) (F.carries c))
      (Forest.merge m α q c) (Forest.merge m α q' (F.toFun c))
  /-- It commutes with the absorption of a cup by each colour. -/
  absorb (c : Fin q) :
    BicatSquare.IsCompatible (BicatSquare.paste (cupHeadNat i F.hom) (F.carries c))
      (BicatSquare.id F.hom) (Forest.absorb m l q c) (Forest.absorb m l q' (F.toFun c))
  /-- It commutes with the exchange of two colours whose images differ. -/
  pass (c d : Fin q) (h : c ≠ d) (h' : F.toFun c ≠ F.toFun d) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (F.carries d)) (F.carries c))
      (BicatSquare.paste (F.carries c).shift (F.carries d))
      (passDistinct m q c d h) (passDistinct m q' (F.toFun c) (F.toFun d) h')

variable {α l} {F : ColourMap m q q'} {G : ColourMap m q' q''}

/-- Natural maps of colours compose. -/
theorem ColourMap.IsNatural.comp (hF : F.IsNatural α l) (hG : G.IsNatural α l) :
    (F.comp G).IsNatural α l where
  merge c := by
    have h := (hF.merge c).comp (hG.merge (F.toFun c))
    rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
    simp only [ColourMap.comp, Function.comp_apply]
    rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides]
    exact h.changeSides _ _
  absorb c := by
    have h := (hF.absorb c).comp (hG.absorb (F.toFun c))
    rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
    simp only [ColourMap.comp, Function.comp_apply]
    rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides, BicatSquare.changeSides_refl]
    exact h
  pass c d h h' := by
    have hne : F.toFun c ≠ F.toFun d := fun e => h' (congrArg G.toFun e)
    have k := (hF.pass c d h hne).comp (hG.pass (F.toFun c) (F.toFun d) hne h')
    rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at k
    simp only [ColourMap.comp, Function.comp_apply]
    rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
      BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
    exact k.changeSides _ _

end BordismPresentation.Push.Forest
