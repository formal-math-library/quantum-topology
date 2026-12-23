/-
Two-bridge links `b(p, q)` of the 3-sphere, mirror images and orientations kept apart.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Rational
import Canon.Knot.OrientationPreservingEquivalence

/-!
# The two-bridge links `b(p, q)`

For coprime integers `p ≥ 0` and `q`, the two-bridge link `b(p, q)` is drawn as the numerator
closure of a rational tangle with fraction `p / q`: two unknotted arcs outside the ball of the
tangle join `NW` to `NE` and `SW` to `SE`.  The rational tangle of a continued fraction is
`Diagram.rationalTangle`; tangles with one fraction are isotopic, so every continued fraction
with the value `p / q` is admitted.

For odd `q` there is also Schubert's oriented link `b(p, q)`, which depends on `q` modulo `2p`.  It
is given by Schubert's normal form: two bridges that run alike above a 2-sphere and two arcs
beneath it.  The sphere is the pillowcase, the plane modulo the translations by even vectors and the
point reflection in the origin; in it the bridges are straight segments of direction `(1, 0)` and
the arcs beneath them straight segments of direction `(q, p)`.  Without its directions Schubert's
`b(p, q)` is the numerator closure for `p / -q`: the two ways to name the links differ by a mirror
image.

## Main definitions

* `Knot.IsTwoBridgeLink p q K`: the link `K` is the unoriented link `b(p, q)`, the numerator
  closure of the rational tangle of fraction `p / q`.
* `Knot.pillowcase ε x y`: the point of the pillowcase with the coordinates `x` and `y`, in the
  upper or in the lower half of the 3-sphere.
* `Knot.schubertArcs p q`: the four arcs of Schubert's normal form.
* `Knot.IsSchubertTwoBridge p q K`: the oriented link `K` is Schubert's two-bridge link `b(p, q)`.

The mirror-insensitive notion named by the double branched covering, for knots only, is
`Knot.IsTwoBridge`.
-/

open scoped Manifold
open Metric

namespace Diagram

/-- The continued fraction `a` has the value `x / y`, the pairs being compared by cross
multiplication, so that `1 / 0` is allowed. -/
def HasValue (a : List ℤ) (x y : ℤ) : Prop := (fraction a).1 * y = (fraction a).2 * x

end Diagram

namespace Knot

variable {n : ℕ}

/-- The link `K` in the 3-sphere is, as an unoriented link, the two-bridge link `b(p, q)`: `p` and
`q` are coprime and, for some continued fraction with the value `p / q`, the numerator closure of
its rational tangle is a diagram of `K`, for some directions of the components.  The pair
`(x, y) = Diagram.fraction a` has the value `p / q` when `x * q = y * p` (`Diagram.HasValue`).

See more: purcell-hyperbolic-knot-theory p.207
See more: purcell-hyperbolic-knot-theory p.209
Convention: `b(p,q)` closes the rational tangle of fraction `p/q` by the numerator arcs (Kauffman–Lambropoulou; the same links as the source's denominator closures), fraction `n` for `n` horizontal half twists with overstrands of positive slope; mirror images are kept apart. -/
def IsTwoBridgeLink (p : ℕ) (q : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  IsCoprime (p : ℤ) q ∧
    ∃ a : List ℤ, Diagram.HasValue a p q ∧
      ∃ o, (Diagram.numerator (Diagram.rationalTangle a)).IsDiagramOfSphere o K

/-- The point of the *pillowcase* with the coordinates `x` and `y`, pushed off the equator `x₂ = 0`
of the 3-sphere: upwards for `ε = 1` and downwards for `ε = -1`.

The pillowcase is the plane modulo the translations by `(2, 0)` and `(0, 2)` and the point
reflection `v ↦ -v`.  It is a sphere with four corners, the images of the points with integer
coordinates.  The corners stay on the equator. -/
noncomputable def pillowcase (ε x y : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (√2)⁻¹ • !₂[Real.cos (Real.pi * x), Real.cos (Real.pi * y),
    ε * √(1 - (Real.cos (Real.pi * x) * Real.cos (Real.pi * y)) ^ 2),
    Real.sin (Real.pi * x) * Real.sin (Real.pi * y)]

/-- The four arcs of *Schubert's normal form* of the two-bridge link `b(p, q)`.  The two bridges lie
above the segments of the pillowcase from `(0, 0)` to `(1, 0)` and from `(0, 1)` to `(1, 1)`, the
two other arcs beneath the segments from `(0, 0)` to `(q, p)` and from `(0, 1)` to `(q, p + 1)`. -/
def schubertArcs (p : ℕ) (q : ℤ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {z | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ c ∈ ({0, 1} : Set ℝ),
    z.1 = pillowcase 1 t c ∨ z.1 = pillowcase (-1) (q * t) (p * t + c)}

/-- The oriented link `K` in the 3-sphere is **Schubert's two-bridge link** `b(p, q)`, for coprime
`p ≥ 0` and `q` with `q` odd: an orientation-preserving homeomorphism `g` of the sphere maps `K`
onto the four arcs of Schubert's normal form, so that `K` runs through both bridges from the images
of `(0, 0)` and `(0, 1)` to those of `(1, 0)` and `(1, 1)`.

This settles the directions beneath the bridges too.  The link has one component if `p` is odd and
two if `p` is even.  For `p = 0`, which is often left out, it consists of two unlinked circles.
Without its directions `b(p, q)` is the link of `Knot.IsTwoBridgeLink p (-q)`; see
`Knot.orientationPreservingEquivalent_of_isSchubertTwoBridge_of_isTwoBridgeLink`.

Original citation: Schubert, Knoten mit zwei Brücken.
See more: Kauffman and Lambropoulou, On the classification of rational knots, arXiv:math/0212011,
Theorem 3; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, 10.1 (after Schubert, 1956)
Original citation: Burde, Zieschang, Knots.
See more: Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, 10.1; Kauffman and Lambropoulou, On the
classification of rational knots, arXiv:math/0212011
See more: le-colored-jones-a-polynomial p.15
See more: purcell-hyperbolic-knot-theory p.207; purcell-hyperbolic-knot-theory p.208; purcell-hyperbolic-knot-theory p.209
See more: stosic-wedrich-rational-links-dt p.6; stosic-wedrich-rational-links-dt p.7
Convention: Lê's `b(p, m)` by its normal form (Proposition 5.1), two bridges and two arcs on a sphere, here of direction `(q, p)` on the pillowcase; also for even `p`, a link, and `p = 0`. Schubert's directions: the bridges run alike, `q` odd modulo `2p`; for odd `p` they are no condition. `b(3, 1)` is the right trefoil, the mirror image of `IsTwoBridgeLink 3 1`. Without directions these are the closed rational tangles of Purcell, Definitions 10.2 and 10.6. This is `b(α, β)` of Burde–Zieschang 12.A: `k`-th passage of sign `(-1) ^ ⌊k q / p⌋`. Stošić–Wedrich direct `L_{p/q}` by its tangle: `L_{14/3}` is `b(14, 17)`. -/
def IsSchubertTwoBridge (p : ℕ) (q : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  IsCoprime (p : ℤ) q ∧ Odd q ∧
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation g ∧ g '' K.carrier = schubertArcs p q ∧
        ∀ c ∈ ({0, 1} : Set ℝ), ∃ (i : Fin n) (θ : ℝ ≃o ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (g (K i (θ t))).1 = pillowcase 1 t c

end Knot
