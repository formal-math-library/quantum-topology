/-
The Kauffman–Lins evaluation of a coloured framed link diagram.
-/
import Canon.Khovanov.ColouredHomology
import Canon.TemperleyLieb.JonesWenzl
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The Kauffman–Lins evaluation

The coloured Jones polynomial of a framed link diagram is the bracket of its cable with the
Jones–Wenzl idempotent of each colour inserted in the band of each component, rescaled so that a
crossing is the difference of its `0`-smoothing and `q` times its `1`-smoothing and a circle is
`q + q⁻¹`.

## Main definitions

* `Diagram.PD.stateLoops`: the circles of a state of the cut cable with diagrams in the boxes.
* `Diagram.PD.kauffmanLins`: the evaluation, a rational function of `q`.
-/

namespace Diagram

namespace PD

open BarNatan TemperleyLiebB

variable {P : PD} {k : ℕ} {o : P.Orientation}

/-- The smoothings put into the holes of a cut cable by a state `s` of the crossings and a choice
`E` of a diagram for each box. -/
def stateSlots (Q : PD) {n : Fin k → ℕ} (s : Q.State)
    (E : ∀ j, TemperleyLiebB.Diagram (n j) (n j)) :
    ∀ i : Fin Q.numCrossings ⊕ₗ Fin k, Smoothing (ArcDiagram.cutSizes (fun _ => 4) n i)
  | Sum.inl c => crossingSmoothing (Q.oddOver c) (s c)
  | Sum.inr j => Smoothing.ofDiagram (E j)

variable (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The number of circles when the crossings of the cut cable are smoothed by the state `s` and
the box `j` is filled with the diagram `E j`. -/
def stateLoops (s : (P.cable (colourMult e n)).State)
    (E : ∀ j, TemperleyLiebB.Diagram (n j) (n j)) : ℕ :=
  ((cutCable e n hn cut).smoothing (stateSlots _ s E)).loopCount

/-- **The Kauffman–Lins evaluation** of a coloured diagram, the framed coloured Jones polynomial
as a rational function of `q`.  A component of colour `n` becomes a band of `n` parallel strands
through one box, which holds the Jones–Wenzl idempotent.  The value is the bracket of this
picture, with `⟨crossing⟩ = ⟨0-smoothing⟩ - q ⟨1-smoothing⟩` and `q + q⁻¹` for a circle, times
`(-1) ^ n₋ q ^ (n₊ - 2 n₋)`, where `n₊` and `n₋` count the crossings of the cable.

Written out, the bracket is the sum over the states `s` of the cable and over the choices of a
basis diagram in every box of `(-q)` to the number of `1`-smoothings, times the coefficients of
these diagrams in the Jones–Wenzl idempotents at loop value `q + q⁻¹`, times `(q + q⁻¹)` to the
number of circles.  A component without crossings has a box too: the cut cable has no free circle,
and there the band is closed up around the box, so such a component contributes the trace of its
idempotent.  The colours are positive: a component of colour zero has no strands and is left out of
the diagram, and the diagram without components has the value `1`.

Cooper and Krushkal print the relation for a negative crossing with the other overall sign, with
which the second Reidemeister move would give `-1`.

Convention: Khovanov's normalisation, a crossing being `q⟨∥⟩ - q²⟨turnback⟩` if positive, `q⁻¹⟨∥⟩ - q⁻²⟨turnback⟩` if negative, `∥` the oriented smoothing; `q = -A⁻²`; own colours `n ≥ 1`, of dimension `n + 1`, colour `0` leaving a component out; the unframed unknot gets the quantum integer `n + 1`, no sign.

See more: armond-head-tail-conjecture p.7
See more: bar-natan-khovanov-2002 p.3
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.5
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.6 -/
noncomputable def kauffmanLins : RatFunc ℚ :=
  (-1) ^ cableNumNegative P o (colourMult e n) *
      RatFunc.X ^ ((cableNumPositive P o (colourMult e n) : ℤ) -
        2 * cableNumNegative P o (colourMult e n)) *
    ∑ s : (P.cable (colourMult e n)).State, ∑ E : ∀ j, TemperleyLiebB.Diagram (n j) (n j),
      (-RatFunc.X) ^ (Finset.univ.filter fun c => s c = true).card *
        (∏ j, (TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j)).repr
          (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j)) (E j)) *
        (RatFunc.X + RatFunc.X⁻¹) ^ stateLoops e n hn cut s E

end PD

end Diagram
