/-
The exponential of the chord diagram with one chord.
-/
import Canon.ChordDiagram.Algebra
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.ChordDiagram.Degree

/-!
# The exponential `exp(αΘ)` of the chord diagram with one chord

The chord diagrams on a circle span, modulo the four-term relations, a commutative graded
algebra: the product is the connected sum and the degree is the number of chords.  In its graded
completion every series with a term in each degree has a sum.  For the diagram `Θ` with exactly
one chord and a scalar `α` the exponential series of `αΘ` is such a series.

* `ChordDiagram.theta`: the chord diagram `Θ` with one chord.
* `ChordDiagram.thetaSeries R α`: the element `αΘ` of the completed algebra.
* `ChordDiagram.expTheta R α`: the element `exp(αΘ)` of the completed algebra.
-/

noncomputable section

namespace ChordDiagram

/-- The chord diagram `Θ` on a circle that has exactly one chord. -/
def theta : OnCircles 1 :=
  OnCircles.mk ![[0, 0]] (by decide)

/-- The element `αΘ` of the completed algebra of chord diagrams on a circle: the formal sum whose
only term is `α` times the class of the diagram `Θ` with one chord, in degree `1`. -/
def thetaSeries (R : Type*) [CommRing R] (α : R) : GradedCompletion (Space.degree R 1) :=
  ⟨PowerSeries.monomial 1 (α • Space.of R theta), fun d => by
    rw [PowerSeries.coeff_monomial]
    split_ifs with h
    · rw [h]
      exact Submodule.smul_mem _ α (Space.of_mem_degree R theta)
    · exact Submodule.zero_mem _⟩

/-- The exponential `exp(αΘ) = ∑ αⁿ Θⁿ / n!`, summed over `n ≥ 0`, of the chord diagram `Θ` with
exactly one chord, for a scalar `α`: an element of the degree-completed algebra `Â^fr` of chord
diagrams on a circle modulo the four-term relations.  Here `Θⁿ` is the product of `n` copies of
`Θ`, with `Θ⁰ = 1` the diagram without chords; it is homogeneous of degree `n`, so the `n`-th
term of the series is its term of degree `n`, and the series has a sum in the completion.

See more: cdm-vassiliev-book p.124
Convention: `Â^fr` is the completion `GradedCompletion` of `ChordDiagram.Space R 1`, chord diagrams on a circle modulo four-term relations, graded by the number of chords, with connected sum as product; `α` lies in the coefficient ring `R`, any commutative `ℚ`-algebra; the series is `GradedCompletion.exp`. -/
def expTheta (R : Type*) [CommRing R] [Algebra ℚ R] (α : R) :
    GradedCompletion (Space.degree R 1) :=
  GradedCompletion.exp (thetaSeries R α)

end ChordDiagram

end
