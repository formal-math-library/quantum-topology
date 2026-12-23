/-
Least diagrams of the knots that may have Jones polynomial one.
-/
import Canon.JonesUnknot.Proofs.LeastDiagrams

/-!
# The knots that are left

A knot all of whose least diagrams are prime has a diagram with the least number of crossings, and
the conditions on it are those under which two discs draw the knot.  So the Jones polynomial detects
the unknot among the knots with at most `n` crossings if no such diagram with `3` to `n` crossings
has Jones polynomial `1`.

## Main results

* `RefinedNotions.JonesUnknot.exists_least_diagram`: a knot has such a diagram.
* `RefinedNotions.JonesUnknot.isotopic_unknot_of_forall_least_diagram`: these diagrams are enough.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open Knot Diagram LinkPoly ConjectureProofs.JonesUnknot VolumeConjecture.Expansion

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **A knot has a diagram with the least number of crossings**; here all such diagrams are
prime. -/
theorem exists_least_diagram (hK : HasPrimeLeastDiagrams K) (hL : L.toSphere.IsotopicB K) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o K ∧ P.numCrossings = crossingNumber L ∧
      ∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
        P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime) := by
  obtain ⟨P, o, hP, hc⟩ := PD.exists_isDiagramOf_numCrossings_eq L
  refine ⟨P, o, ⟨L, hL.symm, hP⟩, hc, fun Q q ⟨M, hM, hQ⟩ => ?_⟩
  have h := Link.isotopic_of_isotopic_toSphere (hL.trans hM)
  refine ⟨hc ▸ crossingNumber_le (hQ.of_isotopic h.symm), fun h2 =>
    hK hM.symm.equivalent.unorientedEquivalent hQ (le_antisymm ?_ (crossingNumber_le hQ))⟩
  rw [h2, hc]
  exact crossingNumber_le_of_unorientedEquivalent h.symm.equivalent.unorientedEquivalent

/-- **Least diagrams are enough.**  Let no knot have Jones polynomial `1` whose least diagrams are
prime and have from `3` to `n` crossings.  Then the Jones polynomial detects the unknot among all
knots with at most `n` crossings. -/
theorem isotopic_unknot_of_forall_least_diagram {n : ℕ}
    (h : ∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : PD)
      (o : P.Orientation), P.IsDiagramOfSphere o K →
        (∀ (Q : PD) (q : Q.Orientation), Q.IsDiagramOfSphere q K →
          P.numCrossings ≤ Q.numCrossings ∧ (Q.numCrossings = P.numCrossings → Q.IsPrime)) →
        2 < P.numCrossings → P.numCrossings ≤ n → jones P o ≠ 1)
    (hL : K.IsotopicB L.toSphere) (hc : crossingNumber L ≤ n) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hV : jones P o = 1) : K.IsotopicB unknot.toSphere := by
  refine isotopic_unknot_of_forall_jones_ne_one (fun K L P o hK h₀ h2 hn hP hV => ?_) hL hc hP hV
  obtain ⟨Q, q, hQ, hQc, hmin⟩ := exists_least_diagram hK h₀
  refine h K Q q hQ hmin (hQc ▸ h2) (hQc ▸ hn) ?_
  obtain ⟨M, hM, hQM⟩ := hQ
  rw [← hV, jones_eq_of_isDiagramOf_of_isotopic
    (Link.isotopic_of_isotopic_toSphere (h₀.trans hM)) hP hQM]

end RefinedNotions.JonesUnknot
