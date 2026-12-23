/-
The knots `5_2` and `6_1` are prime knots with crossing numbers five and six.
-/
import Canon.Knot.SmallTwistKnots
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Tait.Proofs
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.HyperbolicPrime
import Canon.VolumeConjecture.SixOne.Proofs

/-!
# Crossing numbers of the knots `5_2` and `6_1`

The name of a knot in the table begins with its crossing number.

* `Checks.SmallTwistKnots.crossingNumber_eq_numCrossings`: the number of crossings of a reduced
  alternating diagram is the crossing number of the knot.
* `Checks.SmallTwistKnots.crossingNumber_eq_five`, `crossingNumber_eq_six`: the crossing numbers
  of `5_2` and `6_1`.
* `Checks.SmallTwistKnots.isPrime_of_isSixOne`: the knot `6_1` is prime.
-/

open scoped Manifold

namespace Checks.SmallTwistKnots

open Knot Diagram

/-- If a knot has, up to isotopy in the 3-sphere, an alternating diagram that is not reducible,
then its crossing number is the number of crossings of that diagram. -/
theorem crossingNumber_eq_numCrossings {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD}
    {o : P.Orientation} (h : P.IsDiagramOfSphere o L.toSphere) (ha : P.IsAlternating)
    (hr : ¬P.IsReducible) : crossingNumber L = P.numCrossings := by
  obtain ⟨K, hK, hP⟩ := h
  have hL : P.IsDiagramOf o L := hP.of_isotopic (Link.isotopic_of_isotopic_toSphere hK).symm
  have hle : crossingNumber L ≤ P.numCrossings := Nat.sInf_le hL.exists_crossingNumber_eq
  refine hle.antisymm ?_
  obtain ⟨Q, q, hQ, hc⟩ := PD.exists_isDiagramOf_numCrossings_eq L
  rw [← hc]
  exact Tait.numCrossings_le_of_isDiagramOf_proved L L (.refl L) P Q o q hL hQ ha hr

/-- The knot `5_2` has crossing number five. -/
theorem crossingNumber_eq_five {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsFiveTwo L.toSphere) : crossingNumber L = 5 := by
  rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
  all_goals exact crossingNumber_eq_numCrossings ho (by decide +kernel) (by decide +kernel)

/-- The knot `6_1` has crossing number six. -/
theorem crossingNumber_eq_six {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSixOne L.toSphere) : crossingNumber L = 6 := by
  rcases h with ⟨o, ho⟩ | ⟨o, ho⟩
  all_goals exact crossingNumber_eq_numCrossings ho (by decide +kernel) (by decide +kernel)

/-- The knot `6_1` is prime. -/
theorem isPrime_of_isSixOne {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsSixOne K) : K.IsPrime :=
  VolumeConjecture.Expansion.isPrime_of_isHyperbolic
    (VolumeConjecture.volumeConjecture_sixOne_proved K h).1

end Checks.SmallTwistKnots
