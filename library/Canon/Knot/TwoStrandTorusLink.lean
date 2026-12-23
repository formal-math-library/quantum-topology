/-
Two-strand torus links of the 3-sphere.
-/
import Canon.Knot.Torus
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The torus links `T(2, m)`

A link of the 3-sphere is a `(2, m)` torus link when, after numbers and directions of its
components are forgotten, it is isotopic to the torus link `T(2, m)` on the unknotted torus
(`Knot.torusLink`), for some integer `m`.

## Main definition

* `Knot.Link.IsTwoStrandTorusLink K`: the link `K` of the 3-sphere is a `(2, m)` torus link for
  some integer `m`.
-/

open scoped Manifold

namespace Knot

namespace Link

/-- The link `K` of the 3-sphere is a two-strand torus link: for some integer `m` it is, as an
unoriented link with unnumbered components, isotopic to the torus link `T(2, m)`, which lies on
the standard unknotted torus and winds twice one way around it and `m` times the other way.  For
odd `m` this is the torus knot `T(2, m)`.  For even `m` it consists of two parallel curves, each
winding once one way and `m / 2` times the other way.

The unknot (`m = 1` and `m = -1`), the trivial link of two components (`m = 0`) and the Hopf link
(`m = 2` and `m = -2`) are included, and so are the mirror images of all these links, as `m` may
be negative.

See more: purcell-hyperbolic-knot-theory p.164
Convention: stated for links, `T(2, m)` having `gcd(2, m)` components, the source's torus knots being the case of odd m; orientations and numbering are forgotten; every integer m is allowed, so the unknot and the two-component trivial link count. -/
def IsTwoStrandTorusLink {n : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ (m : ℤ) (h : n = Int.gcd 2 m),
    K.UnorientedEquivalent ((torusLink 2 m).sublink (finCongr h).toEmbedding)

end Link

end Knot
