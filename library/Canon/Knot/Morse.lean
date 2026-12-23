/-
Links of Euclidean 3-space in Morse position with respect to the height.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Morse links

For a parametrized link in `ℝ³` the height is the third coordinate.  The link is a Morse link when
the height restricted to each component has only non-degenerate critical points.  Two critical
points may be at the same height.

## Main definitions

* `Knot.Link.height L i`: the height along the `i`-th component of `L`, a real function of the
  parameter.
* `Knot.Link.IsMorse L`: the link `L` is a Morse link.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {n : ℕ}

/-- The height along the `i`-th component of a parametrized link in `ℝ³`: the third coordinate of
the point of parameter `t`, as a real function of `t`. -/
def height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : ℝ :=
  L i t 2

/-- A parametrized link in `ℝ³` is a Morse link when the height, restricted to the link, has only
non-degenerate critical points: at every parameter of every component where the derivative of the
height along the component vanishes, its second derivative does not.  Critical values are allowed
to coincide.

See more: cdm-vassiliev-book p.228
See more: chmutov-duzhin-kontsevich-integral p.4
See more: scharlemann-thin-position p.4
Convention: the height is the third coordinate of `ℝ³` (the real coordinate `t` of `ℂ × ℝ`); critical values may coincide, so this is the Morse and not the strict Morse condition; links with any number of components are allowed. -/
def IsMorse (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∀ i t, deriv (L.height i) t = 0 → deriv (deriv (L.height i)) t ≠ 0

end Link

end Knot
