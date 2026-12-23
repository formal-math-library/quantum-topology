/-
The Kontsevich integral of the unknot: the inverse of the Kontsevich integral of the hump.
-/
import Canon.Kontsevich.Normalized

/-!
# The Kontsevich integral of the unknot

The Kontsevich integral `Z` is not an invariant of knots: it changes when a knot gets a new pair
of critical points of the height. Its value on the hump `H`, the unknot drawn with two maxima and
two minima, measures this change, and the invariant `I(K) = Z(K) / Z(H) ^ (c / 2)` takes on the
unknot the value `Z(H)⁻¹`, not one. This element of the completed algebra of chord diagrams is
called the Kontsevich integral of the unknot.

## Main definitions

* `Kontsevich.unknotIntegral`: the series `I(O) = Z(H)⁻¹`.
-/

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The Kontsevich integral of the unknot `I(O)`: the inverse `Z(H)⁻¹` of the Kontsevich integral
`Z(H)` of the hump `H`, in the completed algebra of unframed chord diagrams on a circle over the
complex numbers. The hump is the unknot embedded in `ℝ³ = ℂ × ℝ` as a Morse knot with one more
maximum and one more minimum of the height than a round circle: two maxima and two minima. The
series `I(O)` is the value of the final Kontsevich integral, `Z(K) / Z(H) ^ (c / 2)` on a Morse
knot `K`, on every knot isotopic to the unknot, and it begins `1 - (1/24) X`, with `X` the
diagram of two crossing chords; it is not the unit.

See more: chmutov-duzhin-kontsevich-integral p.10
See more: chmutov-duzhin-kontsevich-integral p.10
Convention: the hump is the curve `s ↦ (cos s, 0, sin s + cos² s - 1/2)`, and every Morse knot isotopic to the unknot with four critical points has the same Kontsevich integral; the inverse is `Ring.inverse`, the inverse of `Z(H)` in the algebra, which exists as `Z(H)` begins with the diagram without chords. -/
def unknotIntegral : Completed ℂ 1 :=
  Ring.inverse (integral hump)

end Kontsevich

end
