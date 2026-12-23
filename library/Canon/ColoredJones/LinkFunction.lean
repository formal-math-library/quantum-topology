import Canon.Braid.Closure
import Canon.ColoredJones.StateSum
import Canon.Knot.Framed

/-!
# The coloured Jones function of a framed link

Garoufalidis and Lê obtain the `sl₂` coloured Jones function of a framed oriented link with `p`
components from a braid whose closure is the link: the quantum trace of the braid is restricted
to the colourings of the strands that are constant along the components of the closure, which
gives a function of the `p` colours of the components.  The components of the link are numbered,
and the `i`-th variable of the function is the colour of the `i`-th component.

## Main definitions

* `ColoredJones.IsColoredJonesFunction L J`: the function `J` of `p` colours is the coloured
  Jones function of the framed link `L` with `p` components.
-/

open LaurentPolynomial

namespace ColoredJones

/-- `IsColoredJonesFunction L J` says that `J` is the coloured Jones function of the framed
oriented link `L` in `ℝ³` with `p` components.  The link `L` is isotopic, as a framed link, to
the closed braid `K` of a braid word `w` on `m` strands with the vertical field, its blackboard
framing.  The strands of `w` in one cycle of the permutation of `w` close up to one component of
`K`, and `c k` is the number of the component of the strand in position `k`: the component that
passes through the point `(m - k, 0, 0)`, where this strand starts.  The value `J n` is the
quantum trace of `w` in which the strand in position `k` carries the colour `n (c k)` of its
component: the quantum trace of the braid restricted to the colourings that are constant on the
cycles of its permutation, as a function of the colours of the `p` components.

The source's `q ^ (1 / 4)` is the inverse of the variable `T` of `J`: then the right-handed trefoil
has the source's value at every colour (`ColoredJones.isColoredJonesFunction_rightTrefoil`).  With
`q ^ (1 / 4)` for `T`, as in `ColoredJones.quantumTraceB`, this value asks that the source's
generators close to negative crossings; here they close to positive ones, and the function is the
same (`ColoredJones.isColoredJonesFunction_invert_iff_negative_crossings`).

See more: garoufalidis-le-q-holonomic p.12
Convention: a letter of the word closes to a positive crossing, so T⁻¹ is the source's q^(1/4), as its trefoil shows; the closed braid has the blackboard framing; its strand in position k starts at (m - k, 0, 0), so variable i of J is the colour of component i of L; a positive kink multiplies J by T^(1 - n^2). -/
def IsColoredJonesFunction {p : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)
    (J : (Fin p → ℕ) → ℤ[T;T⁻¹]) : Prop :=
  ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) p)
    (c : Fin m → Fin p),
    Braid.IsClosedBraid w K.toLink ∧ K.IsBlackboard ∧
      K.IsotopicB L ∧ (∀ k k', c k = c k' ↔ (Braid.strandPerm w).SameCycle k k') ∧
      (∀ k : Fin m, ∃ t : ℝ, K.toFun (c k) t = !₂[(m : ℝ) - k, 0, 0]) ∧
      ∀ n, J n = quantumTraceB w fun k => n (c k)

end ColoredJones
