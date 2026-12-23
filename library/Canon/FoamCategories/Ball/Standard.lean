/-
Standard linked balls and standard cobordisms between them.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Knot.Stereographic

/-!
# Standard linked balls

When a linked ball is identified with the unit ball of `ℝ⁴`, its boundary sphere is `ℝ³` and one
point at infinity, by inverse stereographic projection.  A link cobordism of `ℝ³` is then placed
in the shell between the ball and the concentric ball of half the radius.

## Main definitions

* `FoamCat.LinkChart.IsStandard c φ`: `c` is the chart from infinity of the unit ball.
* `FoamCat.BallCobordism.IsStandard f φ φ' S`: `f` is `S` placed in the shell.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FoamCat

/-- The chart `c` of the linked ball `X` is the standard one under the identification `φ` of `X`
with the unit ball of `ℝ⁴`: the point left out is the image of `(0, 0, 0, 1)` and the chart is the
stereographic projection from it, so that `X` is the standard ball with the link of `c` in its
boundary `ℝ³ ∪ {∞}`.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.3
Convention: p.3's `ℝ³` as `S³` less `∞`, the point `p` of p.22, with `∞ = (0, 0, 0, 1)` and this projection, positive for the boundary orientation, outward normal first; asked of every link off `∞`: genericity and blackboard framing are conditions on diagrams, not on this chart. -/
def LinkChart.IsStandard {X : BallLink} (c : LinkChart X)
    (φ : EuclideanSpace ℝ (Fin 4) → X.space) : Prop :=
  IsBallParametrization X.orientation φ ∧ c.point = φ (EuclideanSpace.single 3 1) ∧
    ∀ x, c.toFun x = φ (Knot.stereoInv x)

/-- The morphism `f` between two balls identified with the unit ball by `φ` and `φ'` is the link
cobordism `S` placed in the shell: its embedding halves the radius, and in the radial coordinates
`(p, t) ↦ ((1 + t) / 2) • p` and the inverse stereographic projection from `(0, 0, 0, 1)` its
surface is `S`.  Both identifications are orientation-preserving parametrisations of the balls.

See more: mww-invariants-4-manifolds p.22
Convention: the inner ball is the concentric one of half the radius; height `0` is the inner sphere. -/
def BallCobordism.IsStandard {X Y : BallLink} (f : BallCobordism X Y)
    (φ : EuclideanSpace ℝ (Fin 4) → X.space) (φ' : EuclideanSpace ℝ (Fin 4) → Y.space)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents}
    (S : Knot.LinkCobordism K K') : Prop :=
  IsBallParametrization X.orientation φ ∧ IsBallParametrization Y.orientation φ' ∧
    (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f.embedding (φ x) = φ' ((1 / 2 : ℝ) • x)) ∧
    f.IsCobordismInCoordinates (fun q => φ' (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))))
      Knot.stereoInv S

end FoamCat

end
