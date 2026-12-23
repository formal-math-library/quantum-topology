/-
Oriented skein triples of links of the 3-sphere.
-/
import Canon.Knot.SkeinTriple
import Canon.Manifold.Orientation.Sphere

/-!
# Oriented skein triples of links of the 3-sphere

Three oriented links `L₊`, `L₋`, `L₀` of the 3-sphere form an oriented skein triple when they are
the same oriented link outside a ball, in which `L₊` shows a positive crossing, `L₋` the negative
crossing with the same shadow, and `L₀` the smoothing of the crossing that respects the
orientations.  The 3-sphere is the unit sphere of `ℝ⁴` with its standard orientation.

A link is given here by a parametrization with numbered components, and an oriented link has many
of these.  So the triple is first put in standard position: `L₊` and `L₋` are given
parametrizations for which the three links are a skein triple in an oriented coordinate ball in
the sense of `Knot.IsSkeinTriple`, where the crossing, its mirror image and its smoothing are
standard pictures and `L₋` is parametrized as `L₊` outside the ball.

## Main definitions

* `Knot.Link.IsReparametrization L L'`: the link `L'` is the oriented link `L` with another
  parametrization.
* `Knot.IsOrientedSkeinTriple L₊ L₋ L₀`: the three oriented links of the 3-sphere form an
  oriented skein triple.
-/

open scoped Manifold ContDiff

open Metric

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The parametrized link `L'` is the oriented link `L` with another parametrization: there are
a renumbering `σ` of the components and, for each `i`, a smooth map `θ i : ℝ → ℝ` with positive
derivative and `θ i (t + 2π) = θ i t + 2π`, such that the `i`-th component of `L'` is the
component `σ i` of `L` composed with `θ i`.  Such a map `θ i` is an orientation-preserving
diffeomorphism of the circle `ℝ / 2πℤ`, written on the line. -/
def Link.IsReparametrization (L L' : Link I M n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (θ : Fin n → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (θ i) ∧
    (∀ t, 0 < deriv (θ i) t) ∧ (∀ t, θ i (t + 2 * Real.pi) = θ i t + 2 * Real.pi) ∧
    ∀ t, L' i t = L (σ i) (θ i t)

/-- The oriented links `Lp`, `Lm`, `L0` of the 3-sphere form an oriented skein triple
`(L₊, L₋, L₀)`: the links `Lp` and `Lm` have parametrizations `Lp'` and `Lm'`, each the same
oriented link with its components renumbered and reparametrized in their own directions
(`Knot.Link.IsReparametrization`), such that `Lp'`, `Lm'` and `L0` form a skein triple in
standard position (`Knot.IsSkeinTriple`) for the standard orientation of the 3-sphere.  That is:
there is an oriented coordinate ball of the 3-sphere which `Lp'` meets in the standard positive
crossing, two arcs of which one passes over the other, run through in their own directions;
`Lm'` is `Lp'` outside the ball and the mirror image of the crossing, the negative crossing with
the same shadow, inside; and `L0` meets the ball in the standard smoothing of the crossing, two
arcs that join the same four end points without crossing, it is the same set as `Lp'` outside the
ball, and it has the direction of `Lp'` at every common point outside the ball, so that inside
the ball it is the smoothing that respects the orientations.

See more: przytycki-skein-modules-handbook p.4
Convention: the 3-sphere is the unit sphere of `ℝ⁴` with its standard orientation, that of the boundary of the unit ball, outward normal first; a link is a `Knot.Link`, a parametrization with numbered components, and the three may have any such parametrizations; the ball is a coordinate cube. -/
def IsOrientedSkeinTriple {n m : ℕ} (Lp Lm : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L0 : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) : Prop :=
  ∃ Lp' Lm' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
    Lp.IsReparametrization Lp' ∧ Lm.IsReparametrization Lm' ∧
      IsSkeinTriple (Manifold.sphereOrientation 3) Lp' Lm' L0

end Knot
