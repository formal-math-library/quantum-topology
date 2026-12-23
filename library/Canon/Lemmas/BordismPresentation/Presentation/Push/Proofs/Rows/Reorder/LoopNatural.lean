/-
A loop inserted before or after a map of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopConj
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairInsert
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# A loop past a map of colours

The cell which puts in a pair of one colour is an absorption backwards, `u ◁ ε†` and the pair as
a padded cup.  A map of colours which commutes with merges and absorptions carries all three, so
a loop put in after the map is one put in before it, carried; likewise for a loop taken out.

## Main definitions

* `Push.loopCell`, `Push.unloopCell`: the cells of a loop on the slots.

## Main results

* `Push.ColourMap.loopCell_natural`, `Push.ColourMap.unloopCell_natural`: they pass a natural map.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom₂)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q r : ℕ}

/-- A pair of one colour put in by `u ◁ ε†`. -/
abbrev loopCell (c : Fin q) :
    𝟙 (Forest.slots D.obj q) ⟶ Forest.pairAct D.mul (D.unit ≫ D.comul) c c :=
  Forest.pairInsert D.assoc D.leftUnit (D.unit ≫ D.comul)
    ((ρ_ _).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv) c

/-- A pair of one colour taken out by `u ◁ ε`. -/
abbrev unloopCell (c : Fin q) :
    Forest.pairAct D.mul (D.unit ≫ D.comul) c c ⟶ 𝟙 (Forest.slots D.obj q) :=
  Forest.pairRemove D.assoc D.leftUnit (D.unit ≫ D.comul)
    ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ _).hom) c

variable {D} {F : ColourMap D q r} (hF : F.IsNatural D.assoc D.leftUnit) (c : Fin q)
include hF

/-- **A loop passes a natural map of colours.** -/
theorem ColourMap.loopCell_natural :
    loopCell D c ▷ F.hom ≫ (F.pairNat c c).inv =
      (λ_ F.hom).hom ≫ (ρ_ F.hom).inv ≫ F.hom ◁ loopCell D (F.toFun c) := by
  have h := Forest.pairInsert_natural (k := D.unit ≫ D.comul) (F.carries c) (hF.merge c)
    (hF.absorb c) ((ρ_ _).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv)
  rw [← pairPass_eq] at h
  simp only [BicatSquare.id, Iso.trans_hom, Category.assoc] at h
  rw [ColourMap.pairNat, Iso.comp_inv_eq]
  simp [h]

/-- **A loop taken out passes a natural map of colours.** -/
theorem ColourMap.unloopCell_natural :
    (F.pairNat c c).hom ≫ unloopCell D c ▷ F.hom ≫ (λ_ F.hom).hom =
      F.hom ◁ unloopCell D (F.toFun c) ≫ (ρ_ F.hom).hom := by
  have h := Forest.pairRemove_natural (k := D.unit ≫ D.comul) (F.carries c) (hF.merge c)
    (hF.absorb c) ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ _).hom)
  rw [← pairPass_eq] at h
  simp only [BicatSquare.id, Iso.trans_hom] at h
  rw [ColourMap.pairNat, ← reassoc_of% h]
  simp

end BordismPresentation.Push
