/-
Counting the circles of the states of a link diagram as a function of the set of `B`-smoothed
crossings.
-/
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.StateCircles.Basic
import Canon.Lemmas.LinkPoly.BracketStateSum

/-!
# Circle counts of the states of a diagram

The model-free lemmas on circles of smoothings (`Canon.Lemmas.StateCircles`) are brought to the
codes of link diagrams, in the form used by the degree estimates for the Kauffman bracket: the
number of circles of a state as a function of its set `S` of `B`-smoothed crossings.

* `Diagram.PD.numCircles_stateOf`: the circle count of the state with `B`-smoothed set `S`.
* `Diagram.PD.lipschitz_numCircles`: switching one crossing changes the number of circles by at
  most one.
* `Diagram.PD.IsConnected.numCircles_stateOf_add_le`: the dual state lemma `s_A + s_B ≤ n + 2` for
  a connected diagram, in these terms.
-/

namespace Diagram

namespace PD

open StateCircles LinkPoly

variable (D : PD)

/-- The smoothing of the state with `B`-smoothed set `S`, in the language of state pairings. -/
theorem smooth_stateOf (S : Finset D.Crossing) :
    D.smooth (stateOf D S) =
      statePairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst S := by
  funext d
  by_cases h : d.1 ∈ S <;> simp [smooth, stateOf, statePairing, h]

/-- The circle count of a state as a function of its set of `B`-smoothed crossings. -/
theorem numCircles_stateOf (S : Finset D.Crossing) :
    D.numCircles (stateOf D S) =
      StateCircles.numCircles D.edge
        (statePairing (D.smooth fun _ => true) (D.smooth fun _ => false) Prod.fst S) + D.loops := by
  rw [D.numCircles_eq, D.smooth_stateOf]

/-- Switching one crossing of a state changes its number of circles by at most one. -/
theorem lipschitz_numCircles : StateSum.Lipschitz fun S => D.numCircles (stateOf D S) := by
  intro S x _
  simp only [D.numCircles_stateOf]
  have h := D.isSmoothingPair.symm
  have h1 := h.numCircles_insert_le S x
  have h2 := h.numCircles_le_insert S x
  omega

/-- The dual state lemma for a connected diagram, for the count of circles as a function of the
set of `B`-smoothed crossings. -/
theorem IsConnected.numCircles_stateOf_add_le {D : PD} (h : D.IsConnected) :
    D.numCircles (stateOf D ∅) + D.numCircles (stateOf D Finset.univ) ≤
      Fintype.card D.Crossing + 2 := by
  rw [stateOf_empty, stateOf_univ, Fintype.card_fin]
  exact h.numCircles_add_numCircles_le

end PD

end Diagram
