/-
Algebraically slice knots that are not slice: the proofs.
-/
import Canon.Bridge.Proofs.CassonGordon.TwistObstruction
import Canon.Bridge.Proofs.Knot.TwistSeifertMatrix
import Canon.Knot.CassonGordon.Statements

/-!
# Algebraically slice knots that are not slice: proofs

The twist knots follow Casson and Gordon: a locally flat disc bounded by an algebraically slice
twist knot `K_n` with `n = k (k + 1)` gives a character on its double branched cover, and the
signature of the associated covering is too large once `k ≥ 2`.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Algebraically slice twist knots that are slice.**

Route: the Seifert matrix of the plumbed bands gives the invariants and Levine's criterion
`n = k (k + 1)` (`Knot.IsDoubleTwist.twistKnot_invariants`).  The double branched cover is the lens
space `L((2 k + 1)², 2)` (`Knot.IsDoubleTwist.exists_lensCovering`), and the double cover of the
ball branched over a locally flat disc has a character of prime power order which is not trivial on
it (`Knot.IsDoubleTwist.nonempty_sliceCoverData`).  The primitive signature of the covering of this
character is bounded (`CassonGordon.SliceCoverData.natAbs_signatureOn_primitive_le`), while the
lens space makes it a sum of sawtooth values
(`Knot.CassonGordon.exists_signatureOn_fixedPart_sub`), too large for `k ≥ 2`
(`Knot.LensDefect.lt_natAbs_defect`).  So `k ≤ 1`
(`Knot.IsDoubleTwist.le_one_of_isTopologicallySliceKnot`).
Departure: the formula for Casson–Gordon invariants of lens spaces, which rests on the
`G`-signature theorem, is not used.  The covering is capped off by the square of a surface with a
cyclic action, and on the closed manifold all characters see one signature
(`AlgebraicTopology.Oriented.card_mul_signatureOn_weighted_of_free`). -/
theorem eq_zero_or_two_of_isTopologicallySliceKnot_twistKnot_proved (n : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsDoubleTwist (-2) (2 * n) K) :
    IsSphereSeifertMatrix K !![-1, 1; 0, n] ∧
    ((n = 0 → K.IsotopicB unknot.toSphere) ∧ (n = 1 → K.IsotopicB figureEight.toSphere) ∧
      (n = -1 → K.IsotopicB rightTrefoil.toSphere ∨ K.IsotopicB leftTrefoil.toSphere) ∧
      (n = 2 → IsSixOne K)) ∧
    Alexander.IsAlexanderPolynomial ↥K.complement
      (LaurentPolynomial.C n * LaurentPolynomial.T 2 -
        LaurentPolynomial.C (2 * n + 1) * LaurentPolynomial.T 1 + LaurentPolynomial.C n) ∧
    (IsAlgebraicallySlice K ↔ IsSquare (4 * n + 1)) ∧
    (IsSquare (4 * n + 1) ↔ ∃ k : ℕ, n = (k : ℤ) * (k + 1)) ∧
    (IsAlgebraicallySlice K → TopManifold.IsTopologicallySliceKnot K.carrier →
      (n = 0 ∨ n = 2) ∧ (K.IsotopicB unknot.toSphere ∨ IsSixOne K)) := by
  obtain ⟨hS, hsmall, hA, halg, hsq⟩ := hK.twistKnot_invariants
  refine ⟨hS, hsmall, hA, halg, hsq, fun ha ht => ?_⟩
  obtain ⟨k, rfl⟩ := hsq.1 (halg.1 ha)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hK.le_one_of_isTopologicallySliceKnot ht) with
    rfl | rfl
  · exact ⟨Or.inl (by norm_num), Or.inl (hsmall.1 (by norm_num))⟩
  · exact ⟨Or.inr (by norm_num), Or.inr (hsmall.2.2.2 (by norm_num))⟩

end Knot
