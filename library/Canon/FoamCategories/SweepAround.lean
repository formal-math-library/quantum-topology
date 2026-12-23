/-
The sweep-around loop of links in Euclidean 3-space.
-/
import Canon.Knot.LinkIsotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Sweep-around loops

A link of `ℝ³` lies in a closed round ball except for one unknotted arc outside it.  The
sweep-around loop drags this arc once across the whole bounding sphere, outside the ball, and brings
it back, while everything inside the ball stands still.  In `S³ = ℝ³ ∪ {∞}` this pushes the arc once
through `∞`.

## Main definitions

* `FoamCat.radialPoint c R x`: the radial projection of `x` to the sphere of radius `R` about `c`.
* `FoamCat.IsUnknottedOutside c R A`: the arc `A` is unknotted outside the ball.
* `FoamCat.IsSweepAround c R f`: the loop `f` of links sweeps an arc once around that sphere.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric

noncomputable section

namespace FoamCat

/-- The radial projection of the point `x ≠ c` to the sphere of radius `R` about `c`. -/
def radialPoint (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  c + (R / dist x c) • (x - c)

/-- The arc `A`, which runs outside the round ball with centre `c` and radius `R` between two points
of its boundary, is unknotted there: some diffeomorphism of `ℝ³` that carries the ball onto itself
carries `A` into a plane through `c`. -/
def IsUnknottedOutside (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)),
    φ '' closedBall c R = closedBall c R ∧ v ≠ 0 ∧ ∀ x ∈ A, ⟪φ x - c, v⟫ = 0

/-- The loop `f` at the oriented link `L` of `ℝ³` is a sweep-around loop for the round ball with
centre `c` and radius `R`.

* One arc of `L`, the parameters `a < θ < b` of the `i`-th component, lies outside the closed
  ball and is unknotted there; the other points of `L` lie in the closed ball and never move.
* The arc stays outside the ball and comes back to its place.
* Seen radially from `c`, it is dragged once across the whole sphere: it passes every point of the
  sphere other than its two end points, and each point of some open part of the sphere exactly once.

A link has a sweep-around loop for the ball if and only if all of it but one unknotted arc lies in
the ball (`FoamCat.exists_isSweepAround_iff`).

In the movie of the source the closing arc of a tangle is turned once around the tangle: that is
such a loop (`FoamCat.isSweepAround_of_turn`).

Values of isotopies of links that do not see the point at infinity and that forget the loops of a
plane arc in a ball send every such loop to the identity
(`FloerLinks.SphereLoops.map_eq_id_of_isSweepAround`).

See more: mww-invariants-4-manifolds p.3
Convention: to be dragged once across the whole sphere means to pass each other point, and those of some open part exactly once, so that the sweep has degree one; an arc that leaves the sphere at an angle has to pass points near its ends more often; the way it is dragged, its length and its distance from the sphere are free. -/
def IsSweepAround {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) (f : Knot.Link.Isotopy L L) : Prop :=
  0 < R ∧ f.toFun 1 = L ∧ ∃ (i : Fin n) (a b : ℝ),
    a < b ∧ Set.InjOn (L i) (Set.Icc a b) ∧ IsUnknottedOutside c R (L i '' Set.Icc a b) ∧
    (∀ t θ, θ ∈ Set.Ioo a b → R < dist (f.toFun t i θ) c) ∧
    (∀ j θ, L j θ ∉ L i '' Set.Ioo a b → dist (L j θ) c ≤ R ∧ ∀ t, f.toFun t j θ = L j θ) ∧
    (∀ u ∈ sphere c R, u ≠ L i a → u ≠ L i b →
      ∃ t ∈ Set.Ico (0 : ℝ) 1, ∃ θ ∈ Set.Ioo a b, radialPoint c R (f.toFun t i θ) = u) ∧
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ (U ∩ sphere c R).Nonempty ∧
      ∀ u ∈ U ∩ sphere c R, ∃! p : ℝ × ℝ, p.1 ∈ Set.Ico 0 1 ∧ p.2 ∈ Set.Ioo a b ∧
        radialPoint c R (f.toFun p.1 i p.2) = u

end FoamCat

end
