import Canon.AlgebraicGeometry.FarguesFontaine.CoverFunctions.Leg
import Canon.Lemmas.ComplementaryLemmas.HeckeLeg.GeometricPair
import Canon.Lemmas.ComplementaryLemmas.HeckeLeg.LegNorm

noncomputable section

namespace LegEquationSanity

open ComplementaryLemmas CurveFunctions PairExamples

variable {p : ℕ} [Fact p.Prime]

/-- Frobenius multiplies the equation of a leg by `p`, so it is a section of `𝒪(1)`. -/
theorem frobenius_eq {k O : Type} [Field k] [CharP k p] [CommRing O] [Algebra k O] [PerfectRing O p]
    {ϖ a : O} (ha : SameZeros a ϖ) :
    frobeniusEquiv ϖ k (legEquation k ϖ a) = p * legEquation k ϖ a :=
  frobeniusEquiv_legEquation k ha

/-- A map of perfectoid spaces pulls the equation of a leg back to the equation of a leg. -/
theorem map_eq {k O O' : Type} [Field k] [CharP k p] [CommRing O] [Algebra k O] [PerfectRing O p]
    [CommRing O'] [Algebra k O'] [PerfectRing O' p] {ϖ a : O} {ϖ' : O'} (f : O →ₐ[k] O')
    (hf : SameZeros (f ϖ) ϖ') (ha : SameZeros a ϖ) :
    map (f : O →+* O') hf (legEquation (p := p) k ϖ a) = legEquation k ϖ' (f a) :=
  map_legEquation f hf ha

/-- The equation of a leg has zeros, for example on the curve of a geometric point. -/
theorem not_isUnit_legEquation : ¬ IsUnit (legEquation (p := p) (AlgebraicClosure (ZMod p))
    (geometricPair p).uniformizer (geometricPair p).uniformizer) :=
  LegNorm.not_isUnit_legEquation (geometricValuation_le_one p)
    (geometricValuation_uniformizer_ne_zero p) (geometricValuation_uniformizer_lt_one p) _ (.refl _)

/-- The equation of a leg does not vanish everywhere. -/
theorem not_isNilpotent_legEquation : ¬ IsNilpotent (legEquation (p := p)
    (AlgebraicClosure (ZMod p)) (geometricPair p).uniformizer (geometricPair p).uniformizer) :=
  fun ⟨n, h⟩ => LegNorm.legEquation_pow_ne_zero (geometricValuation_le_one p)
    (geometricValuation_uniformizer_ne_zero p) (geometricValuation_uniformizer_lt_one p) _ (.refl _)
    n h

end LegEquationSanity

end
