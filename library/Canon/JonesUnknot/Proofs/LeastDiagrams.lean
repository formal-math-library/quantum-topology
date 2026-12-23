/-
The Jones polynomial and the unknot: knots with prime least diagrams are enough.
-/
import Canon.JonesUnknot.Proofs.Composite
import Canon.JonesUnknot.Proofs.SimpleDiagrams

/-!
# Knots with prime least diagrams are enough

Let the Jones polynomial detect the unknot among the knots with few crossings.  A nontrivial knot
with Jones polynomial `1` and one crossing more has only prime diagrams with so few crossings.  So,
by induction, only knots with prime least diagrams have to be looked at.

## Main results

* `ConjectureProofs.JonesUnknot.isotopic_unknot_of_forall_jones_ne_one`
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open Knot Diagram LinkPoly VolumeConjecture.Expansion

/-- **Knots with prime least diagrams are enough.**  Let no knot with prime least diagrams and a
crossing number from `3` to `n` have Jones polynomial `1`.  Then the Jones polynomial detects the
unknot among all knots with at most `n` crossings. -/
theorem isotopic_unknot_of_forall_jones_ne_one {n : ℕ}
    (hprime : ∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (P : PD)
      (o : P.Orientation), HasPrimeLeastDiagrams K → L.toSphere.IsotopicB K →
        2 < crossingNumber L → crossingNumber L ≤ n → P.IsDiagramOf o L → jones P o ≠ 1)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.IsotopicB L.toSphere) (hc : crossingNumber L ≤ n) {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hV : jones P o = 1) : K.IsotopicB unknot.toSphere := by
  obtain h2 | h2 := le_or_gt (crossingNumber L) 2
  · exact isotopic_unknot_of_crossingNumber_le_two hL h2
  by_contra hK
  obtain ⟨M, hKM, hPM⟩ := hP
  have hPL : P.IsDiagramOf o L :=
    hPM.of_isotopic (Link.isotopic_of_isotopic_toSphere (hKM.symm.trans hL))
  refine hprime K L P o (hasPrimeLeastDiagrams_of_jones_eq_one (fun L' P' o' hP' hlt hV' => ?_)
    hL rfl hPL hV hK) hL.symm h2 hc hPL hV
  have hlt' := (crossingNumber_le hP').trans_lt hlt
  exact Link.isotopic_of_isotopic_toSphere (isotopic_unknot_of_forall_jones_ne_one hprime
    (.refl _) (hlt'.le.trans hc) ⟨L', .refl _, hP'⟩ hV')
termination_by crossingNumber L

end ConjectureProofs.JonesUnknot
