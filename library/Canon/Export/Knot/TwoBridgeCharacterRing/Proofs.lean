import Canon.Bridge.Proofs.Export.Knot.CharacterComponents
import Canon.Export.Knot.TwoBridgeCharacterRing.Statements

/-!
# The character ring of a hyperbolic two-bridge knot: proof
-/

open scoped Manifold
open AlgebraicSet CharacterVariety

namespace Export

/-- The character ring of a hyperbolic two-bridge knot with two minimal primes.

Route: the older lemmas behind `characterConditions_of_isTwoBridge`, namely
`isReduced_characterRing_of_represents` and `hasAbelianAndNonabelianComponent_of_represents`,
carried over by `Export.CharacterComponents.isReduced_and_irreducibleComponents_eq`; a reduced
universal ring has as many minimal primes as there are components
(`Export.CharacterComponents.ncard_minimalPrimes_charRing`), and the non-abelian characters are
dense by `Export.CharacterComponents.closure_sdiff_abelianCharacters`. -/
theorem characterConditions_of_isTwoBridge_proved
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
      IsReduced (CharRing ℂ (FundamentalGroup K.complement x)) := by
  obtain ⟨p, m, hK⟩ := h2b
  obtain ⟨hred, hcomp⟩ := CharacterComponents.isReduced_and_irreducibleComponents_eq hK hyp x
  obtain ⟨C, hne, hC⟩ := hcomp h
  have := Knot.Link.pathConnectedSpace_complement_knot K
  exact ⟨⟨C, hne, hC, CharacterComponents.closure_sdiff_abelianCharacters hne hC⟩, hred⟩

end Export
