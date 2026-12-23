/-
The distance of a hyperbolic structure and metric completions of hyperbolic manifolds.
-/
import Canon.Hyperbolic.DevelopingPair
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UnitInterval

/-!
# The metric completion of a hyperbolic manifold

A hyperbolic manifold `M`, of any dimension, is a metric space: the distance of two points is
the infimum of the lengths of the paths that join them. When the manifold is not complete, this
metric space is not complete, and its metric completion need not be a manifold: the completion
of a hyperbolic surface can be a surface with geodesic boundary.

The metric completion is defined here for a set with a distance function, so that it applies
to the distance of a hyperbolic manifold of any dimension. For a hyperbolic structure on a
3-manifold `X` that is given with a developing pair `P`, the length of a path in `X` is the
length in `H³` of the developed image of a lift of the path to the universal cover, and this
gives the distance of the structure.

## Main definitions

* `Hyperbolic.DevelopingPair.hyperbolicEDist P x y`: the distance of `x` and `y` for the hyperbolic
  structure `P` on a 3-manifold.
* `Hyperbolic.IsMetricCompletion d δ f`: the map `f : M → Z` makes the set `Z` with the distance
  function `δ` the metric completion of `M` with the distance function `d`.
-/

open scoped ENNReal

noncomputable section

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The path distance of a hyperbolic 3-manifold: for the space `X` with the hyperbolic structure
of dimension three that has the developing pair `P`, the distance between the points `x` and `y`
is the infimum of the lengths of the paths in `X` from `x` to `y`. Such a path is given by a lift
`a` to the universal cover `E`, a continuous map from the unit interval to `E` that starts at a
point over `x` and ends at a point over `y`, and its length is the length in `H³` of the
developed path `t ↦ P.dev (a t)`, the total variation of this path for the hyperbolic distance.
The distance takes values in `[0, ∞]`.

See more: standard textbooks
Convention: only for hyperbolic structures of dimension three that are given with a developing pair; the paths are the continuous ones, and the length of a path is the total variation of its developed image in `H³`, which for a piecewise smooth path is its hyperbolic length; the value `∞` is allowed. -/
def DevelopingPair.hyperbolicEDist (P : DevelopingPair e) (x y : X) : ℝ≥0∞ :=
  ⨅ (a : C(unitInterval, E)) (_ : e.symm (Quotient.mk _ (a 0)) = x)
    (_ : e.symm (Quotient.mk _ (a 1)) = y), eVariationOn (fun t => P.dev (a t)) Set.univ

/-- The metric completion of a hyperbolic manifold: the map `f : M → Z` makes the set `Z` with
the distance function `δ` the metric completion of the set `M` with the distance function `d`.
For a hyperbolic manifold `M`, of any dimension, `d` is the distance of its hyperbolic
structure, for which the distance of two points is the infimum of the lengths of the paths that
join them. That is, the function `δ` is the distance of a metric space structure on `Z`,
possibly with infinite distances, for which `Z` is complete; the image of `f` is dense in `Z`;
and `f` preserves distances. The space `Z` need not be a manifold.

See more: thurston-gt3m-notes p.51
Convention: the manifold enters through its distance function `d`, so the notion is stated for any set with a distance function; a completion is any complete metric space with a distance-preserving map of `M` onto a dense subset, not only the space of classes of Cauchy sequences. -/
def IsMetricCompletion {M : Type*} (d : M → M → ℝ≥0∞) {Z : Type*} (δ : Z → Z → ℝ≥0∞)
    (f : M → Z) : Prop :=
  ∃ _ : EMetricSpace Z, (∀ z w, edist z w = δ z w) ∧ CompleteSpace Z ∧ DenseRange f ∧
    ∀ x y, δ (f x) (f y) = d x y

end Hyperbolic
