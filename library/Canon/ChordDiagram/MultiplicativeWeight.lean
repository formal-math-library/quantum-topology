/-
Multiplicative framed weight systems.
-/
import Canon.ChordDiagram.Algebra
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Multiplicative weight systems

A framed weight system is a linear function on chord diagrams that respects the four-term
relations: a linear functional on the space `ChordDiagram.Space R 1` of chord diagrams on a
circle modulo the four-term relations. This space is an algebra, whose product is the connected
sum of diagrams and whose unit is the diagram without chords. A framed weight system is
multiplicative when it respects the unit and the product of diagrams.

## Main definitions

* `ChordDiagram.FramedWeightSystem.IsMultiplicative w`: the framed weight system `w` takes the
  value `1` on the diagram without chords and sends the product of two chord diagrams to the
  product of their values.
-/

namespace ChordDiagram

/-- A framed weight system `w` with values in `R`, a linear functional on the space
`ChordDiagram.Space R 1` of chord diagrams on a circle modulo the four-term relations, is
multiplicative when its value at the chord diagram without chords is `1` and
`w (D₁ · D₂) = w D₁ * w D₂` for all chord diagrams `D₁` and `D₂`. Here `D₁ · D₂` is the product
of the two diagrams in the algebra of chord diagrams, their connected sum.

See more: cdm-vassiliev-book p.111
See more: cdm-vassiliev-book p.112
See more: cdm-vassiliev-book p.111
See more: cdm-vassiliev-book p.112
Convention: the values lie in any commutative ring, a field of characteristic zero in the source; a framed weight system is any linear functional on the space of chord diagrams of all orders on a circle modulo the four-term relations, as in the source's completed space of weight systems. -/
def FramedWeightSystem.IsMultiplicative {R : Type*} [CommRing R]
    (w : Module.Dual R (Space R 1)) : Prop :=
  w (Space.of R (OnCircles.mk (fun _ => []) isCode_empty)) = 1 ∧
    ∀ D₁ D₂ : OnCircles 1,
      w (Space.of R D₁ * Space.of R D₂) = w (Space.of R D₁) * w (Space.of R D₂)

end ChordDiagram
