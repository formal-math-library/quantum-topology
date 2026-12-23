/-
Isotopies between knots that are given as subsets of a manifold.
-/
import Canon.Knot.Basic

/-!
# Isotopies between knots

A knot in a manifold `M` may be given as a subset of `M`, the image of an embedded circle.  An
isotopy between two such knots is a map of the circle times an interval of times to `M` whose
curve at every time is an embedded circle, and whose curves at the first and at the last time
trace the two knots.

## Main definitions

* `Knot.IsKnotIsotopy I K₁ K₂ F`: the map `F` is an isotopy from the knot `K₁` to the knot `K₂`,
  the times running over the closed interval from `1` to `2`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `F` is an isotopy from the knot `K₁` to the knot `K₂`, two subsets of the manifold
`M`.  The circle is the real line modulo `2π`, so `F x t` is given for a real number `x`, the
point of the circle, and a real number `t`, the time; only the times `t` with `1 ≤ t ≤ 2` enter.
Three things are asked.  The map `(x, t) ↦ F x t` is smooth on the strip of all `(x, t)` with
`1 ≤ t ≤ 2`, a manifold with boundary: at the times `1` and `2` the derivatives are taken within
the strip.  For every time `t` with `1 ≤ t ≤ 2` the curve `x ↦ F x t` is a parametrized knot,
the component of a `Knot.Link` with one component: a smooth embedding of the circle.  The image
of the curve at the time `1` is `K₁`, and the image of the curve at the time `2` is `K₂`.

See more: le-roots-of-unity p.6
See more: le-roots-of-unity p.7
Convention: the circle is the real line modulo `2π`, as for `Knot.Link`, and a map on the product of the circle with the closed interval from `1` to `2` is given by a function of two real variables whose values at times `t < 1` and `t > 2` play no part; `M` is any charted space, of any dimension; that `K₁` and `K₂` are knots is not asked apart, being a consequence. -/
def IsKnotIsotopy (I : ModelWithCorners ℝ E H) (K₁ K₂ : Set M) (F : ℝ → ℝ → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ (fun p : ℝ × ℝ => F p.1 p.2)
      (Set.univ ×ˢ Set.Icc 1 2) ∧
    (∀ t ∈ Set.Icc (1 : ℝ) 2, ∃ L : Link I M 1, L 0 = fun x => F x t) ∧
    Set.range (fun x => F x 1) = K₁ ∧ Set.range (fun x => F x 2) = K₂

end Knot
