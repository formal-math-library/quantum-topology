/-
The rational points of a scheme over a topological field, with the analytic topology.
-/
import Canon.AlgebraicGeometry.Analytic.Analytification
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Analytic points

The rational points of a scheme over a topological field `K` carry the analytic topology, the
coarsest in which the regular functions are continuous on open sets.  Over `ℂ` these are the complex
points with the classical topology.

## Main definitions

* `AlgebraicGeometry.analyticPoints X`: the space `X(K)`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The space `X(K)` of the rational points of a scheme `X` over a topological field `K`, with the
analytic topology.  For `K = ℂ` these are the complex points with the classical topology.

Original citation: Poonen (2017), Rational points on varieties, p.62; Poonen (2017), Rational points on varieties, p.63.
See more: Johnson, Tran, Walsberg, Ye, The étale-open topology and the stable fields conjecture,
arXiv:2009.02319, Definition 1.2; Fact 4.7 ; Serre, Géométrie algébrique et géométrie analytique, §1
Convention: the points are the sections `Spec K ⟶ X` of the structure map. A subbasis of the topology is formed by the sets of points at which a regular function on a Zariski open is defined with value in an open set of `K`; for varieties over a Hausdorff `K` this is the glued topology. -/
noncomputable def analyticPoints {K : Type u} [Field K] [TopologicalSpace K]
    (X : Over (Spec (CommRingCat.of K))) : TopCat.{u} :=
  TopCat.of (Scheme.ValuedPoints X.left X.hom K)

end AlgebraicGeometry
