/-
States on lists of letters: colours, pairs of colours, and their 1-cells to the unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LayerHeads

/-!
# States

A state on a list of letters is a number of colours, a colour for each letter and a list of pairs
of colours.  Its value is a 1-cell to the unit: all colours are added, the letters act by their
colours, the pairs are put in, the newest first, and all colours are dropped; without pairs it is
the forest of the colouring.  Pulling a state back along a layer changes only the colouring, or
adds a colour or a pair.

## Main definitions

* `Push.pairsRun`: pairs put in.
* `Push.State`, `Push.State.value`: states and their 1-cells.
* `Push.StepClass`: classes of cells between values of states.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Pairs put into the slots, the head of the list first. -/
def pairsRun {q : ℕ} :
    List (Fin q × Fin q) → (Forest.slots D.obj q ⟶ Forest.slots D.obj q)
  | [] => 𝟙 _
  | p :: ps => Forest.pairAct D.mul (D.unit ≫ D.comul) p.1 p.2 ≫ pairsRun ps

/-- A state on a list: colours, a colour for each letter and pairs of colours. -/
structure State (L : List PUnit.{u + 1}) where
  /-- The number of colours. -/
  count : ℕ
  /-- The colours of the letters. -/
  colouring : NestColouring count L
  /-- The pairs, the newest first. -/
  pairs : List (Fin count × Fin count)

/-- The 1-cell of a state. -/
def State.value {L : List PUnit.{u + 1}} (s : State L) :
    nest (letterValue D) L ⟶ N.monoidal.tensorUnit.unit :=
  Forest.openForest D.mul D.unit s.count s.colouring ≫
    pairsRun D s.pairs ≫ Forest.dropAll D.counit s.count

/-- A class of cells between values of states. -/
abbrev StepClass : Type (max u w) :=
  ∀ ⦃L : List PUnit.{u + 1}⦄ (s t : State L), (s.value D ⟶ t.value D) → Prop

end BordismPresentation.Push
