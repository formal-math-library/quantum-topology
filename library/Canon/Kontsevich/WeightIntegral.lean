/-
The integration of a weight system by the Kontsevich integral.
-/
import Canon.Kontsevich.Normalized
import Canon.Lemmas.ChordDiagram.RealPart

/-!
# Integration of a weight system

A weight system of degree `m` is a real linear functional on the part of degree `m` of the
space of chord diagrams on the circle, modulo the four-term relations and the diagrams with an
isolated chord. Its integration is the invariant of knots got by applying it to the term of
degree `m` of the normalised Kontsevich integral.

## Main definition

* `Kontsevich.weightIntegral m W K`: the value at the knot `K` of the integration of the weight
  system `W` of degree `m`.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The integration `V(W)` of a weight system `W` of degree `m`, evaluated at a knot `K` in
`ℝ³`: `V(W)(K) = W(Z̃(K))`. Here `W` is a real linear functional on the part of degree `m` of
the space of chord diagrams on the circle with real coefficients, modulo the four-term relations
and the diagrams with an isolated chord. It is extended by zero on the parts of the other
degrees, so that on a series of diagrams only the term of degree `m` counts. And `Z̃(K)` is the
normalised Kontsevich integral of `K`, the integral `Z(K)` divided by `Z(H) ^ (c / 2 - 1)` for
the hump `H` and the number `c` of critical points of the height on `K`. So the value is `W` at
the term of degree `m` of `Z̃(K)`.

See more: bar-natan-vassiliev-invariants p.27
See more: bar-natan-vassiliev-invariants p.27
Convention: the Kontsevich integral has complex coefficients, which are real; `W` is applied to the real part of its term of degree `m`, taken coefficient by coefficient: that term as a class of diagrams with real coefficients; the knot need not be Morse, the normalised integral is defined for all knots. -/
def weightIntegral (m : ℕ) (W : ReducedSpace.degree ℝ 1 m →ₗ[ℝ] ℝ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  W (ReducedSpace.degreeRealPart 1 m (normalizedIntegral K m))

end Kontsevich

end
