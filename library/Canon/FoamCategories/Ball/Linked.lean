/-
Links in the boundaries of 4-balls and coordinates on those boundaries.
-/
import Canon.Knot.Basic
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Manifold.SpinBoundary

/-!
# Linked balls

A linked ball is an oriented smooth 4-manifold diffeomorphic to the closed 4-ball with an oriented
link in its boundary sphere.  A chart of its boundary is given by a positive parametrisation of
the complement of one point, off the link, by `ℝ³`.

## Main definitions

* `FoamCat.BallLink`: 4-balls with a link in the boundary.
* `FoamCat.IsPositiveFrame o x v`: `v` is a positive basis of the tangent space at `x`.
* `FoamCat.IsBallParametrization o φ`: `φ` is an oriented diffeomorphism from the unit ball.
* `FoamCat.BallLink.IsChart X p ψ`: `ψ` is the inverse of a chart of `∂X` minus `p`.
* `FoamCat.BallLink.IsLinkInChart X ψ K`: `K` is the link of `X` seen in the chart.
* `FoamCat.LinkChart X`: a chart with the link seen in it.
* `FoamCat.BallLink.IsChartPath c c' p ψ`: a smooth path of charts from `c` to `c'`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FoamCat

/-- The four vectors `v` form a positively oriented basis of the tangent space at `x`. -/
def IsPositiveFrame {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W) (x : W)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) x) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (TangentSpace (𝓡∂ 4) x),
    (∀ i, b (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm i) = v i) ∧
      b.orientation = o.toFun x

/-- The map `φ` is an orientation-preserving diffeomorphism from the closed unit ball of `ℝ⁴` onto
the 4-manifold `W`: a smooth bijection of the ball onto all of `W` whose differential takes the
standard basis to a positive basis at every point of the ball.  A map of the whole of `ℝ⁴` is
recorded, whose values off the ball play no part; differentials are taken within the ball. -/
def IsBallParametrization {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W)
    (φ : EuclideanSpace ℝ (Fin 4) → W) : Prop :=
  let B : Set (EuclideanSpace ℝ (Fin 4)) := Metric.closedBall 0 1
  ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ φ B ∧ Set.InjOn φ B ∧ φ '' B = Set.univ ∧
    ∀ x ∈ B, IsPositiveFrame o (φ x) fun i =>
      mfderivWithin (𝓡 4) (𝓡∂ 4) φ B x (EuclideanSpace.single i (1 : ℝ))

/-- A 4-ball with an oriented link in its boundary: an oriented smooth 4-manifold diffeomorphic to
the closed unit ball of `ℝ⁴`, and a link in it that lies in the boundary.

See more: mww-invariants-4-manifolds p.22
See more: hayden-sundberg-khovanov-homology-exotic p.8
See more: hayden-sundberg-khovanov-homology-exotic p.7
Convention: links are oriented and unframed, as Hayden–Sundberg's in the boundary of the 4-ball, gradings being writhe-corrected; the sphere of p.22 is that boundary; parametrisation and numbering of components are kept; the ball's keeps orientation. -/
structure BallLink where
  /-- The points of the ball. -/
  space : Type
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace space]
  /-- It is Hausdorff. -/
  [t2Space : T2Space space]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 4) space]
  /-- It is a smooth manifold with boundary. -/
  [isManifold : IsManifold (𝓡∂ 4) ∞ space]
  /-- Its orientation. -/
  orientation : Manifold.Orientation (𝓡∂ 4) space
  /-- It is a 4-ball. -/
  exists_parametrization' : ∃ φ, IsBallParametrization orientation φ
  /-- The number of components of the link. -/
  numComponents : ℕ
  /-- The link. -/
  link : Knot.Link (𝓡∂ 4) space numComponents
  /-- The link lies in the boundary sphere. -/
  link_subset_boundary' : link.carrier ⊆ (𝓡∂ 4).boundary space

instance (X : BallLink) : TopologicalSpace X.space := X.topologicalSpace

instance (X : BallLink) : T2Space X.space := X.t2Space

instance (X : BallLink) : ChartedSpace (EuclideanHalfSpace 4) X.space := X.chartedSpace

instance (X : BallLink) : IsManifold (𝓡∂ 4) ∞ X.space := X.isManifold

namespace BallLink

/-- The pair of the point `p` and the map `ψ` is a chart of the boundary of the linked ball `X`
off its link: `p` is a boundary point off the link and `ψ` is the inverse of an
orientation-preserving diffeomorphism from `∂X` minus `p` onto `ℝ³`, that is, an injective
immersion of `ℝ³` onto that complement which puts, after an outward vector, positive bases.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.20
Convention: a chart is recorded by its inverse; the boundary is oriented outward normal first. -/
def IsChart (X : BallLink) (p : X.space) (ψ : EuclideanSpace ℝ (Fin 3) → X.space) : Prop :=
  p ∈ (𝓡∂ 4).boundary X.space ∧ p ∉ X.link.carrier ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ψ ∧
    Function.Injective ψ ∧ (∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡∂ 4) ψ x)) ∧
    Set.range ψ = (𝓡∂ 4).boundary X.space \ {p} ∧
    ∀ (x : EuclideanSpace ℝ (Fin 3)) (ν : TangentSpace (𝓡∂ 4) (ψ x)),
      Manifold.IsOutwardPointing (𝓡∂ 4) (ψ x) ν →
        IsPositiveFrame X.orientation (ψ x) (Fin.cons ν fun i =>
          mfderiv (𝓡 3) (𝓡∂ 4) ψ x (EuclideanSpace.single i (1 : ℝ)))

/-- The link `K` of `ℝ³` is the link of `X` seen in the chart: `ψ` is the inverse of a chart of the
boundary of `X` off its link, the complement of some point, and maps `K` to that link, component by
component and parameter by parameter.

See more: mww-invariants-4-manifolds p.20
Convention: the parametrisation is carried along, so that the link in the chart is unique. -/
def IsLinkInChart (X : BallLink) (ψ : EuclideanSpace ℝ (Fin 3) → X.space)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents) : Prop :=
  (∃ p, X.IsChart p ψ) ∧ ∀ i t, ψ (K i t) = X.link i t

end BallLink

/-- A point of the space `M(B)` of all orientation-preserving diffeomorphisms `B ≅ ℝ³`, for the
3-ball `B` that is the boundary of `X` less a point `p` off the link; the pair is recorded with the
link of `ℝ³` that is seen in it, which it determines.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.20
Convention: this is the space `M(B)` of p.20 for `B = ∂X ∖ {p}` of p.22, all `p` off the link together, not its subspace `M(B,L)` of generic blackboard charts: paths run in `M(B)`, and the homology of a link of `ℝ³` is defined at every position; the link seen is determined by the chart. -/
structure LinkChart (X : BallLink) where
  /-- The point left out. -/
  point : X.space
  /-- The inverse of the chart. -/
  toFun : EuclideanSpace ℝ (Fin 3) → X.space
  /-- It is a chart. -/
  isChart' : X.IsChart point toFun
  /-- The link in the chart. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents
  /-- It is that of `X`. -/
  isLinkInChart' : X.IsLinkInChart toFun link

namespace BallLink

/-- A smooth path of charts of the boundary of `X` off the link from the chart `c` to the chart
`c'`, resting near both ends of the unit interval.

See more: mww-invariants-4-manifolds p.20
Convention: a path `φ_t` in `M(B)`, `B` moving as the point left out moves off the link; its ends are any points of `M(B)`, not only of `M(B,L)`, which is more general; time runs over the real line, resting before some positive time and after some time less than one. -/
def IsChartPath {X : BallLink} (c c' : LinkChart X) (p : ℝ → X.space)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ p ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ψ q.1 q.2) ∧
    (∀ t, X.IsChart (p t) (ψ t)) ∧
    (∃ ε > 0, ∀ t < ε, p t = c.point ∧ ψ t = c.toFun) ∧
    ∃ ε > 0, ∀ t > 1 - ε, p t = c'.point ∧ ψ t = c'.toFun

end BallLink

end FoamCat

end
