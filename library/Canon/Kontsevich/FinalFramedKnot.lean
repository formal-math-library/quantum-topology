/-
The final framed Kontsevich integral of a framed knot.
-/
import Canon.Kontsevich.Framed

/-!
# The final framed Kontsevich integral of a framed knot

The framed Kontsevich integral `Z^fr(K)` of a framed knot in Morse position lives in the
completed algebra of chord diagrams on a circle modulo the four-term relations, in which the
diagram `Θ` with one chord is not zero. It changes when a maximum and a minimum of the height are
added to the knot. The quotient by the power `c / 2` of the framed integral of the hump with
framing zero, `c` being the number of critical points of the height on the knot, does not.

## Main definitions

* `Kontsevich.finalFramedKnotIntegral`: `I^fr(K) = Z^fr(K) · Z^fr(H) ^ (-c / 2)` for a knot `K`
  with framing number `w`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The final framed Kontsevich integral `I^fr(K)` of a knot `K` in `ℝ³ = ℂ × ℝ` framed with
self-linking number `w`: the product, in the completed algebra of chord diagrams on a circle
modulo the four-term relations, of the framed Kontsevich integral `Z^fr(K)` and of the power
`c / 2` of the inverse of `Z^fr(H)`. Here `H` is the hump with framing zero and `c` is the number
of critical points of the height on `K`. The product of this algebra is the connected sum of
chord diagrams, and the inverse of `Z^fr(H)` is its inverse as a series, `Z^fr(H)` beginning with
the diagram without chords.

The framed integral `Z^fr` is `Kontsevich.framedIntegral`, which is `Z(K) · exp(w Θ / 2)`. The
definition is read for every knot; the source's case is a framed Morse knot, for which `c` is
finite and even.

See more: cdm-vassiliev-book p.261
See more: cdm-vassiliev-book p.260
Convention: off Morse knots the formula is kept as a default: `c / 2` is rounded down, and `c` is zero when the height has infinitely many critical points; `Ring.inverse` is zero without inverse, but `Z^fr(H)` has one; a framed knot is a knot with the self-linking number `w` of its framing. -/
def finalFramedKnotIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (w : ℤ) :
    Space.Completed ℂ 1 :=
  framedIntegral K (fun _ => w) * Ring.inverse (framedIntegral hump 0) ^ (numCritical K 0 / 2)

end Kontsevich

end
