/-
The coloured Jones polynomials detect the unknot among the fibred knots.
-/
import Canon.JonesUnknot.Colored.Proofs.AlexanderOne
import Canon.Khovanov.UnknotDetection.Proofs.HatRankGenus
import Canon.Lemmas.Braid.ClosureStrands
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibredDegree

/-!
# The coloured Jones polynomials and fibred knots

A knot with the coloured Jones polynomials of the unknot has the normalised Alexander polynomial
`1`.  The Alexander polynomial of a fibred knot has a non-zero coefficient at the genus, so such a
knot is trivial if it is fibred.  This proves the open clause of
`JonesUnknot.isotopic_unknot_iff_coloredJones_eq` for fibred knots; it is a partial result, not a
proof of the conjecture.
-/

open scoped Manifold

namespace FurtherProofs

open Diagram LinkPoly Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot with the coloured Jones polynomials of the unknot has the normalised Alexander
polynomial `1`. -/
theorem isNormalizedAlexanderPolynomial_one_of_coloredJones_eq
    (hJ : ∀ N : ℕ, 1 ≤ N → ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement 1 := by
  obtain ⟨L, hL⟩ := K.exists_isotopic_toSphere
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk L
  have : NeZero m := hw.neZero_of_word
  exact (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hL.symm hw 1).2
    (ConjectureProofs.JonesUnknot.alexander_eq_one_of_coloredJones_eq hL hJ hw).symm

/-- **The coloured Jones polynomials detect the unknot among the fibred knots.** -/
theorem isotopic_unknot_of_coloredJones_eq_of_isFibred
    (hJ : ∀ N : ℕ, 1 ≤ N → ∃ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
      P.IsDiagramOfSphere o K ∧ P'.IsDiagramOfSphere o' unknot.toSphere ∧
        coloredJones P o N = coloredJones P' o' N)
    (hK : IsFibred K) : K.IsotopicB unknot.toSphere := by
  refine FarTopology.KH.isotopicB_unknot_of_genus_eq_zero ?_
  have h := FarFloer.FibredDetection.coeff_genus_ne_zero_of_isFibred hK
    (isNormalizedAlexanderPolynomial_one_of_coloredJones_eq hJ)
  by_contra h0
  refine h ?_
  rw [← LaurentPolynomial.T_zero]
  exact Finsupp.single_eq_of_ne (by exact_mod_cast h0)

end FurtherProofs
