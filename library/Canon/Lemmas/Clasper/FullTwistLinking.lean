/-
The two circles that carry a full twist are linked, so they are not `P'_2`-equivalent to two
concentric circles.
-/
import Canon.Lemmas.Clasper.FullTwistLinkingIntegral
import Canon.Lemmas.Clasper.PEquivalenceLinking
import Canon.Lemmas.Clasper.PureBraid

/-!
# A full twist is not `P'_2`-trivial

As `P'_k`-equivalence keeps the linking integrals for `k ≥ 2`, two concentric circles and the
two circles that carry a full twist are `P'_k`-equivalent for no `k ≥ 2`, though they are
`P'_1`-equivalent.

## Main results

* `Clasper.not_pEquivalentUpToIsotopy_fullTwist`.
-/

open Set Function GaussLinking Braid Braid.ClosedBraid

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- **Not `P'_k`-equivalent for `k ≥ 2`.** Two concentric circles and the two circles that carry
the full twist are `P'_k`-equivalent for no `k ≥ 2`. -/
theorem not_pEquivalentUpToIsotopy_fullTwist {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
    {k : ℕ} (hk : 2 ≤ k) :
    ¬ (Link.ofLink (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil) :
        Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 2).PEquivalentUpToIsotopy k
      (Link.ofLink (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true))) := fun h => by
  have e : Knot.linkingIntegral
      (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true) 0)
      (braidCircles ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (strandPerm_pair 0 true true) 1) =
      Knot.linkingIntegral (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil 0)
        (braidCircles ([] : List (Fin (2 - 1) × Bool)) strandPerm_nil 1) :=
    h.linkingIntegral_eq hk (j := 0) (l := 1) (by decide)
  rw [linkingIntegral_braidCircles_nil] at e
  exact absurd e linkingIntegral_braidCircles_fullTwist_pos.ne'

end Clasper
