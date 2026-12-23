import Canon.AlgebraicSet.Zariski
import Canon.CharacterVariety.Abelian
import Canon.CharacterVariety.CharRing
import Canon.Knot.Hyperbolic
import Canon.Knot.TwoBridge
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# The character ring of a hyperbolic two-bridge knot
-/

open scoped Manifold
open AlgebraicSet CharacterVariety

namespace Export

/-- For a hyperbolic two-bridge knot and any base point of its complement at which the character
ring of the knot group has exactly two minimal primes, the character variety has exactly two
components, the abelian one and one in which the non-abelian characters are dense, and the
character ring is reduced.

Catalogue: qt-thm-w-export-characterconditions-of-istwobridge
Convention: the hypothesis on the minimal primes is taken at the base point at which the conclusions are drawn; the character ring is the universal ring of invariants, nilpotents allowed. -/
theorem characterConditions_of_isTwoBridge
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h2b : ∃ (p : ℕ) (m : ℤ), Knot.IsTwoBridge p m K) (hyp : K.IsHyperbolic)
    (x : K.complement)
    (h : (minimalPrimes (CharRing ℂ (FundamentalGroup K.complement x))).ncard = 2) :
    (∃ C : Set (characterSet (FundamentalGroup K.complement x)),
        C ≠ abelianCharacters (FundamentalGroup K.complement x) ∧
        AlgebraicSet.irreducibleComponents
            (characterCoordinateRing (FundamentalGroup K.complement x)) =
          {abelianCharacters (FundamentalGroup K.complement x), C} ∧
        @closure _ (zariskiTopology (characterCoordinateRing (FundamentalGroup K.complement x)))
            (C \ abelianCharacters (FundamentalGroup K.complement x)) = C) ∧
      IsReduced (CharRing ℂ (FundamentalGroup K.complement x)) := sorry

end Export
