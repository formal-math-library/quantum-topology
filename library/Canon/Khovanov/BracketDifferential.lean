/-
The Khovanov differential of a link diagram, from each height of the cube to the next.
-/
import Canon.Khovanov.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Khovanov differential, height by height

The chain group `⟦D⟧^r` of the Khovanov bracket of a link diagram `D` is the sum of the spaces at
the vertices of height `r` of the cube of resolutions, the vertices at which `r` crossings carry
the 1-smoothing.  The space of a vertex has one factor `V` for every circle of its smoothing, so
`⟦D⟧^r` has a basis indexed by the enhanced states of height `r`: a vertex of height `r` with a
label `v₊` or `v₋` on every circle.  The differential `d^r : ⟦D⟧^r → ⟦D⟧^{r+1}` is the sum of the
maps of the edges of the cube that leave a vertex of height `r`, each with its sign.

## Main definition

* `KhovanovB.bracketDifferential D r`: the map `d^r`, with rational coefficients, on the
  functions on the enhanced states of height `r`.
-/

namespace KhovanovB

open Diagram

/-- The Khovanov differential `d^r : ⟦D⟧^r → ⟦D⟧^{r+1}` of the link diagram `D`, with rational
coefficients.  The chain group `⟦D⟧^r` is the sum of the spaces `V_α` of the vertices `α` of
height `r` of the cube of resolutions; with one factor `V = ⟨v₊, v₋⟩` for each circle of the
smoothing at `α`, it is the space of the rational functions on the enhanced states of height
`r`, the function that is one at an enhanced state and zero at the others being the tensor of
the labels of its circles.  The map `d^r` is the sum, over the edges `ξ` of the cube that start
at a vertex of height `r`, of the edge maps `d_ξ` with the signs `(-1)^ξ`.  An edge changes one
crossing `j` from the 0-smoothing to the 1-smoothing, and its sign is `-1` to the number of
crossings before `j` that carry the 1-smoothing.  Its map keeps the labels of the circles that
do not pass through `j`; if the change merges two circles, it multiplies their labels by
`m(v₊ ⊗ v₊) = v₊`, `m(v₊ ⊗ v₋) = m(v₋ ⊗ v₊) = v₋`, `m(v₋ ⊗ v₋) = 0`; if it splits a circle, it
sends its label to `Δ(v₊) = v₊ ⊗ v₋ + v₋ ⊗ v₊` or `Δ(v₋) = v₋ ⊗ v₋`.  So the coefficient of the
enhanced state `y` of height `r + 1` in the image of the enhanced state `x` of height `r` is
`KhovanovB.differentialCoeff D y x`.

See more: bar-natan-khovanov-2002 p.7
See more: bar-natan-khovanov-2002 p.6
See more: bar-natan-khovanov-2002 p.7
Convention: the crossings are ordered by their numbers in the code `D`; the tensor factors of a vertex space are indexed by the circles themselves, so that its basis is the set of labellings of the circles; `d^r` is given for every integer `r` and is a map from or to the zero space unless `0 ≤ r < n`, with `n` the number of crossings. -/
def bracketDifferential (D : PD) (r : ℤ) :
    ({x : EnhancedState D // x.height = r} → ℚ) →ₗ[ℚ]
      ({x : EnhancedState D // x.height = r + 1} → ℚ) :=
  Matrix.vecMulLinear (Matrix.of fun x y => (differentialCoeff D y.1 x.1 : ℚ))

end KhovanovB
