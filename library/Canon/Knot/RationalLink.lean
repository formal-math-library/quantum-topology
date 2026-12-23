/-
Rational links: links with a two-bridge position.
-/
import Canon.Knot.Morse
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LocalExtr

/-!
# Rational links

* `Knot.IsRationalLink L`: the link `L` has one or two components and a position with at most two
  maxima of the height.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The link `L` in `ℝ³` is a rational link, also called a two-bridge link: it has one or two
components and is isotopic to a link whose height is a Morse function on it with at most two
maxima in all. These are the closures of the rational tangles; the trivial knot and the trivial
link of two components are among them.

See more: stosic-wedrich-rational-links-dt p.2
See more: stosic-wedrich-rational-links-dt p.6
Convention: rational is read through the page's synonym two-bridge, as bridge number at most two: by Schubert these are the closures `L_{p/q}` of p.6, their mirror images and the trivial knot and two-component link, which are the closures of the trivial tangle that the construction starts from; the height is the third coordinate, maxima are points of the link, and the orientations of the components are arbitrary. -/
def IsRationalLink {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  (n = 1 ∨ n = 2) ∧
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧ L'.IsMorse ∧
      {p | ∃ i t, L' i t = p ∧ IsLocalMax (L'.height i) t}.encard ≤ 2

end Knot
