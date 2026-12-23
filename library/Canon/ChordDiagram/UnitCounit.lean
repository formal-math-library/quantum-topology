/-
The unit and the counit of the algebra of chord diagrams.
-/
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.OrderFunctional
import Canon.Lemmas.ChordDiagram.Splice

/-!
# The unit and the counit of the algebra of chord diagrams

The space `ChordDiagram.Space R 1` of chord diagrams on a circle modulo the four-term relations is
graded by the number of chords, and its part of degree zero is spanned by the class of the diagram
without chords. The unit sends a scalar `x` to `x` times this class. The counit sends an element
to the coefficient of the diagram without chords: it is the linear map whose value at the class
of a diagram is `1` if the diagram has no chord and `0` if it has at least one. The counit is
well defined because the four diagrams of a four-term relation have the same number of chords.

## Main definitions

* `ChordDiagram.Space.unitCounit R`: the pair of the unit `R → A` and the counit `A → R`.
-/

noncomputable section

namespace ChordDiagram

/-- The unit and the counit of the algebra of chord diagrams on a circle modulo the four-term
relations, over a commutative ring `R`, as a pair of linear maps. The first is the unit
`ι : R → A`, which sends `x` to `x` times the class of the chord diagram without chords. The
second is the counit `ε : A → R`, whose value at the class of a chord diagram is `1` when the
diagram has no chord and `0` when it has at least one chord, so that `ε` sends a combination of
diagrams to the coefficient of the diagram without chords.

See more: cdm-vassiliev-book p.109
See more: cdm-vassiliev-book p.109
Convention: chord diagrams on one oriented circle are recorded by Gauss codes and the diagram without chords by the empty word; the coefficients are any commutative ring, the real numbers in the source; the space of chord diagrams of all orders is the quotient of the free module on all chord diagrams by the four-term relations, which is the direct sum of its parts of each degree. -/
def Space.unitCounit (R : Type*) [CommRing R] : (R →ₗ[R] Space R 1) × (Space R 1 →ₗ[R] R) :=
  (LinearMap.toSpanSingleton R (Space R 1) (Space.of R (OnCircles.mk (fun _ => []) isCode_empty)),
    (fourTerm R 1).liftQ
      (Finsupp.linearCombination R fun D : OnCircles 1 => if D.order = 0 then (1 : R) else 0)
      (fourTerm_le_ker_linearCombination_order R 1 fun n => if n = 0 then (1 : R) else 0))

end ChordDiagram

end
