/-
The alternately normalised final Kontsevich integral of a knot.
-/
import Canon.Kontsevich.Normalized

/-!
# The alternately normalised final Kontsevich integral

The final Kontsevich integral `I(K)` of a knot is not multiplicative under the connected sum of
knots: on a connected sum it is the product of the final integrals of the two knots times the
Kontsevich integral `Z(H)` of the hump. Multiplying `I(K)` once by `Z(H)` gives the alternate
normalisation `I'(K) = Z(H) · I(K)`, which is multiplicative and takes the value one on the
unknot.

## Main definitions

* `Kontsevich.alternateFinalIntegral`: the invariant `I'(K) = Z(H) · I(K)` of a knot `K`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The alternately normalised final Kontsevich integral `I'(K) = Z(H) · I(K)` of a knot `K` in
`ℝ³ = ℂ × ℝ`: the product, in the completed algebra of chord diagrams on a circle, of the
Kontsevich integral `Z(H)` of the hump `H` and the final Kontsevich integral `I(K)` of `K`. For a
Morse knot `K` on which the height has `c` critical points, `I(K)` is `Z(K) / Z(H) ^ (c / 2)`.

See more: chmutov-duzhin-kontsevich-integral p.7
See more: chmutov-duzhin-kontsevich-integral p.7
Convention: defined for every knot through `Kontsevich.finalIntegral`, which for a knot that is not in Morse position is its value on the Morse knots isotopic to the knot; the source takes a knot in Morse position. -/
def alternateFinalIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Completed ℂ 1 :=
  integral hump * finalIntegral K

end Kontsevich

end
