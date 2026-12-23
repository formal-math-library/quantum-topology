/-
The Jones polynomial detects the unknot among knots with adequate diagrams or very few crossings.
-/
import Canon.JonesUnknot.Statements
import Canon.Diagram.Adequate
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.TuraevGenus.JonesSpan

/-!
# The Jones polynomial and the unknot: diagrams without cancellation

The Jones unknot conjecture for two classes of knots.

* A knot with at most two crossings is trivial, whatever its Jones polynomial.
* An adequate diagram with `c` crossings of a knot has a Jones polynomial of breadth
  `c + s_A + s_B - 2`, and the numbers `s_A`, `s_B` of circles of the extreme states are positive,
  so the Jones polynomial is `1` only if there is no crossing (Kauffman, Murasugi, Thistlethwaite).

These are special cases of `JonesUnknot.isotopic_unknot_of_jones_eq_one`, not proofs of it.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open Diagram LinkPoly

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- A knot in space with crossing number at most two is trivial. -/
theorem isUnknot_of_crossingNumber_le_two (hc : Knot.crossingNumber L ≤ 2) :
    L.IsotopicB Knot.unknot := by
  obtain ⟨P, o, hP, hn⟩ := PD.exists_isDiagramOf_numCrossings_eq L
  obtain ⟨D, hD, hDn⟩ := hP.exists_crossingNumber_eq
  exact hD.isotopic_unknot_of_crossingNumber_le_two (by omega)

/-- A knot of the sphere with a diagram with at most two crossings is trivial. -/
theorem isotopic_unknot_of_numCrossings_le_two (hP : P.IsDiagramOfSphere o K)
    (hc : P.numCrossings ≤ 2) : K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨L, hKL, hPL⟩ := hP
  obtain ⟨D, hD, hDn⟩ := hPL.exists_crossingNumber_eq
  exact hKL.trans (hD.isotopic_unknot_of_crossingNumber_le_two (by omega)).toSphere

/-- The Jones polynomial detects the unknot among the knots with at most two crossings; the case
of the bound `2` in place of `22`. -/
theorem isotopic_unknot_of_crossingNumber_le_two (hL : K.IsotopicB L.toSphere)
    (hc : Knot.crossingNumber L ≤ 2) : K.IsotopicB Knot.unknot.toSphere :=
  hL.trans (isUnknot_of_crossingNumber_le_two hc).toSphere

/-- Two diagrams of a knot of the sphere have the same Jones polynomial. -/
theorem jones_eq_of_isDiagramOfSphere (hP : P.IsDiagramOfSphere o K)
    (hP' : P'.IsDiagramOfSphere o' K) : jones P o = jones P' o' := by
  obtain ⟨L, hKL, hPL⟩ := hP
  obtain ⟨L', hKL', hPL'⟩ := hP'
  exact jones_eq_of_isDiagramOf_of_isotopic
    (Knot.Link.isotopic_of_isotopic_toSphere (hKL.symm.trans hKL')) hPL hPL'

/-- An adequate diagram of a knot with Jones polynomial `1` has no crossing. -/
theorem numCrossings_eq_zero_of_jones_eq_one (hP : P.IsDiagramOf o L) (ha : P.IsAdequate)
    (hV : jones P o = 1) : P.numCrossings = 0 := by
  have hne := (PD.isConnected_of_numComponents_eq_one _ hP.numComponents_eq).crossing_or_loop
  obtain ⟨s, hs⟩ := exists_breadth_jones P o hne
  have hb := breadth_jones_add_two_eq_of_isAdequate P o hne ha hs
  have h1 : (jones P o).breadth = ((0 : ℕ) : WithBot ℕ) := by
    rw [hV, LaurentPolynomial.breadth]
    have hsupp : (LaurentPolynomial.T 0 : LaurentPolynomial ℤ).coeff.support = {0} :=
      Finsupp.support_single 0 (by decide)
    rw [← LaurentPolynomial.T_zero]
    simp only [hsupp, Finset.singleton_nonempty, ↓reduceDIte, Finset.max'_singleton,
      Finset.min'_singleton, sub_self, Int.toNat_zero]
  rw [hs] at h1
  have h0 : s = 0 := WithBot.coe_injective h1
  have hA := PD.numCircles_pos P (by rw [hP.numComponents_eq]; omega) (fun _ => false)
  have hB := PD.numCircles_pos P (by rw [hP.numComponents_eq]; omega) (fun _ => true)
  omega

/-- The Jones polynomial detects the unknot among the knots with an adequate diagram. -/
theorem isotopic_unknot_of_jones_eq_one_of_isAdequate (hP : P.IsDiagramOfSphere o K)
    (hV : jones P o = 1) (hP' : P'.IsDiagramOfSphere o' K) (ha : P'.IsAdequate) :
    K.IsotopicB Knot.unknot.toSphere := by
  have hV' : jones P' o' = 1 := (jones_eq_of_isDiagramOfSphere hP' hP).trans hV
  obtain ⟨L, hKL, hPL⟩ := hP'
  exact isotopic_unknot_of_numCrossings_le_two ⟨L, hKL, hPL⟩
    (by have := numCrossings_eq_zero_of_jones_eq_one hPL ha hV'; omega)

/-- The Jones polynomial detects the unknot among the alternating knots. -/
theorem isotopic_unknot_of_jones_eq_one_of_isAlternating (hP : P.IsDiagramOfSphere o K)
    (hV : jones P o = 1) (hP' : P'.IsDiagramOfSphere o' K) (ha : P'.IsAlternating)
    (hr : P'.IsReduced) : K.IsotopicB Knot.unknot.toSphere :=
  isotopic_unknot_of_jones_eq_one_of_isAdequate hP hV hP' (hr.isAdequate_of_isAlternating ha)

end ConjectureProofs.JonesUnknot
