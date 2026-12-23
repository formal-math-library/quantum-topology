/-
Proof that the two ribbon discs of the knot of Hayden and Sundberg are topologically isotopic.
-/
import Canon.Knot.BallSurface.Statements
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.Existence
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BallPotentials
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DistinctDiscs
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwoDiscs

/-!
# The two discs of the knot `J`

## Main results

* `Knot.topologicallyIsotopicRelBoundary_of_isDiscPair_proved`.
-/

noncomputable section

open Metric Set
open scoped Manifold

namespace Knot

open FurtherProofs FurtherProofs.HaydenSundberg

/-- Topological isotopy rel boundary of the discs `D` and `D'` of the knot `J`.

Route: the source computes that both complements have infinite cyclic fundamental groups and cites
the theorem of Conway and Powell, by which discs with such complements and one boundary are
topologically isotopic.  The groups are
`FurtherProofs.HaydenSundberg.nonempty_fundamentalGroup_mulEquiv_int_of_isBandDisc`.  Departures:
the groups are read off the levels of the cobordisms, not off handle diagrams, and the theorem of
Conway and Powell is not used.  In its place, a homeomorphism carries `J` and its two bands to the
boundary of a plumbing of two bands (`FurtherProofs.HaydenSundberg.Plumbing.exists_frame_model`).
Each of `D` and `D'` is there the sheet of the plumbing, compressed along a disc over one of the
bands (`FurtherProofs.HaydenSundberg.Plumbing.exists_stripSurface_firstSurgery` and
`FurtherProofs.HaydenSundberg.Plumbing.exists_stripSurface_secondSurgery`, with
`FurtherProofs.HaydenSundberg.exists_strip_of_isBandDisc` and
`FurtherProofs.HaydenSundberg.carries_strip_of_isSplitCap`).  A flat Whitney move
(`FurtherProofs.CyclicFour.exists_homeomorph_flatWhitneyMove_of_finrank`) moves these two discs
apart except for one point of their boundaries
(`FurtherProofs.HaydenSundberg.Plumbing.exists_homeomorph_separation`), and then both compressed
sheets are the same up to a homeomorphism
(`FurtherProofs.HaydenSundberg.Plumbing.exists_homeomorph_surgeries`).  That `D` and `D'` exist as
ribbon discs is `FurtherProofs.DiscPair.exists_isDiscPair_isRibbonDisc`, and that these two are
different is `FurtherProofs.HaydenSundberg.ne_of_isDiscPair`, by their maps on Khovanov
homology. -/
theorem topologicallyIsotopicRelBoundary_of_isDiscPair_proved :
    (∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))),
      HaydenSundberg.IsDiscPair K D D' ∧ IsRibbonDisc K D ∧ IsRibbonDisc K D' ∧ D ≠ D') ∧
    ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))),
      HaydenSundberg.IsDiscPair K D D' →
      IsProperBallSurface K D 0 ∧ IsProperBallSurface K D' 0 ∧
      (∃ x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ D),
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ)) ∧
      (∃ x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 \ D'),
        Nonempty (FundamentalGroup _ x ≃* Multiplicative ℤ)) ∧
      TopologicallyIsotopicRelBoundary D D' := by
  refine ⟨?_, fun K D D' h => ?_⟩
  · obtain ⟨K, D, D', h, hD, hD'⟩ := DiscPair.exists_isDiscPair_isRibbonDisc
    exact ⟨K, D, D', h, hD, hD', ne_of_isDiscPair h⟩
  obtain ⟨F, hK, hD, hD'⟩ := h
  exact ⟨isProperBallSurface_of_isBandDisc hK hD, isProperBallSurface_of_isBandDisc hK hD',
    nonempty_fundamentalGroup_mulEquiv_int_of_isBandDisc hK hD,
    nonempty_fundamentalGroup_mulEquiv_int_of_isBandDisc hK hD',
    topologicallyIsotopicRelBoundary_of_isBandDisc hD hD'⟩

end Knot

end
