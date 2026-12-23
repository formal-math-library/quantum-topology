/-
The cube of resolutions of a diagram for a rank two Frobenius system.
-/
import Canon.Khovanov.Basic
import Canon.Khovanov.SignAssignment

/-!
# The cube of a rank two Frobenius system

For a commutative ring `R` with elements `h` and `t` the algebra `A = R[X]/(X² - hX - t)` has the
basis `1`, `X`, and the cube of smoothings of a link diagram puts on each smoothing the tensor
power of `A` over its circles, whose basis is the labellings of the circles by `1` and `X`.  This
file gives the matrix, on enhanced states, of the signed sum of the maps of its edges.

## Main definitions

* `KhovanovB.rankTwoMulCoeff`, `KhovanovB.rankTwoComulCoeff`: the structure constants of `A`;
* `KhovanovB.rankTwoEdgeCoeff`: the matrix of the edges that change one crossing;
* `KhovanovB.rankTwoIncidence`: their sum with the signs of a sign assignment.
-/

namespace KhovanovB

open Diagram

universe u

variable {R : Type u} [CommRing R]

/-- The structure constants of the product of `A = R[X]/(X² - hX - t)` in the basis `1`, `X`
(`false`, `true`): `rankTwoMulCoeff h t a b c` is the coefficient of `c` in the product of `a` and
`b`, so that `1 · 1 = 1`, `1 · X = X · 1 = X` and `X · X = h X + t`. -/
def rankTwoMulCoeff (h t : R) (a b c : Bool) : R :=
  if a && b then (if c then h else t) else if c = (a || b) then 1 else 0

/-- The structure constants of the comultiplication of `A` in the basis `1`, `X` (`false`,
`true`): `rankTwoComulCoeff h t a b c` is the coefficient of `b ⊗ c` in `Δ a`, so that
`Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and `Δ X = X ⊗ X + t (1 ⊗ 1)`. -/
def rankTwoComulCoeff (h t : R) (a b c : Bool) : R :=
  if a then (if b && c then 1 else if !b && !c then t else 0)
  else if b != c then 1 else if !b && !c then -h else 0

/-- The matrix, on enhanced states, of the maps of the edges of the cube that change the crossing
`c`, without signs, for the algebra `A = R[X]/(X² - hX - t)`: the entry at `x`, `y` is the
coefficient of `y` in the image of `x`.  It vanishes unless `c` has the 0-smoothing in `x`, the
state of `y` is that of `x` with `c` changed and the labels of the circles that do not pass through
`c` agree.  The two arcs of a smoothing at `c` pass through the darts `(c, 0)` and `(c, 2)`: if
their circles are two in `x` and one in `y` the entry is a structure constant of the product, if
they are one in `x` and two in `y` one of the comultiplication, and zero otherwise. -/
def rankTwoEdgeCoeff (h t : R) (D : PD) (c : D.Crossing) (x y : EnhancedState D) : R :=
  if x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l) then
    if D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2) ∧
        D.dartCircle y.state (c, 0) = D.dartCircle y.state (c, 2) then
      rankTwoMulCoeff h t (x.label (D.dartCircle x.state (c, 0)))
        (x.label (D.dartCircle x.state (c, 2))) (y.label (D.dartCircle y.state (c, 0)))
    else if D.dartCircle x.state (c, 0) = D.dartCircle x.state (c, 2) ∧
        D.dartCircle y.state (c, 0) ≠ D.dartCircle y.state (c, 2) then
      rankTwoComulCoeff h t (x.label (D.dartCircle x.state (c, 0)))
        (y.label (D.dartCircle y.state (c, 0))) (y.label (D.dartCircle y.state (c, 2)))
    else 0
  else 0

/-- The matrix of the differential of the cube of smoothings of the diagram `D` for the algebra
`A = R[X]/(X² - hX - t)` and a sign assignment `σ` of its edges, that is signs `±1` with which
every square anticommutes: the entry at `x`, `y` is the coefficient of the enhanced state `y` in
the image of `x`.  It is the sum over the crossings `c` of the sign of the edge that leaves the
state of `x` and changes `c`, times the entry of that edge's map, which is the product of `A` on
two merging circles or its comultiplication on a splitting circle, and the identity on the labels
of the other circles.

See more: khovanov-link-homology-frobenius p.3
See more: bar-natan-khovanov-2002 p.7
Convention: the edge signs σ are any sign assignment (±1, squares anticommuting), of which the source's (-1)^ξ is `KhovanovB.edgeSign`, and any two give conjugate matrices; `false` is `1`, `true` is `X`; a crossing that neither merges nor splits, absent in link diagrams, gives zero. -/
def rankTwoIncidence (h t : R) (D : PD) (σ : D.State → D.Crossing → ℤ)
    (_hσ : IsSignAssignment D σ) (x y : EnhancedState D) : R :=
  ∑ c : D.Crossing, (σ x.state c : R) * rankTwoEdgeCoeff h t D c x y

end KhovanovB
