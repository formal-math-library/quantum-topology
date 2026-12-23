/-
A pair is a natural map of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ColourMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Interchanges

/-!
# A pair is a natural map of colours

A pair moves no colour and carries each past it as its effect does at the head.  So when effects
are natural at the head, a pair commutes with merges, absorptions and exchanges of colours.

## Main results

* `Push.IsHeadNatural.isNatural_pair`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A pair is natural when effects are natural at the head. -/
theorem IsHeadNatural.isNatural_pair (hN : IsHeadNatural D) {q : ℕ} (a b : Fin q) :
    (ColourMap.pair D a b).IsNatural D.assoc D.leftUnit where
  merge c := hN.merge (Effect.pair a b) c
  absorb c := hN.absorb (Effect.pair a b) c
  pass c d h h' := by
    have e := hN.pass (Effect.pair a b) c d
    simp only [Effect.shift] at e
    rw [show Forest.pass D.mul D.assoc D.braid q c d = Forest.passDistinct D.mul q c d h from
      dif_neg h] at e
    exact e

end BordismPresentation.Push
