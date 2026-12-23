/-
Manifolds and graphs cut along a non-separating sphere.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Gluing

/-!
# Graphs on the exterior of a non-separating cut

A manifold cut along a non-separating sphere is the exterior of two balls in one piece, with the
collars glued by the turn.  A graph crossing the sphere has in the exterior the points of the
graph of the piece, which crosses the collars along the radial lines of a row.

## Main definitions

* `DGGPR.SphereSum.IsSelfJoined`: a manifold glued from one piece along two balls.
* `DGGPR.SphereSum.IsSelfGraphCut`: a graph cut along a non-separating sphere.

## Main results

* `DGGPR.SphereSum.IsSelfGraphCut.apply_mem_image_iff`
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff

namespace DGGPR.SphereSum

universe u v

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `X` is the exterior of the unit balls of two charts of `Y`, glued along the collars by the
turn: the exterior covers, and two of its points have one image only in the collars. -/
structure IsSelfJoined (X Y : Canon.ClosedOrientedManifold 3) (φ₁ φ₂ : E3 → Y.carrier)
    (e : Y.carrier → X.carrier) : Prop where
  /-- The charts are local diffeomorphisms. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₁ ∧
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ₂
  /-- The charts are injective. -/
  injective : Injective φ₁ ∧ Injective φ₂
  /-- The charts keep orientation. -/
  positive : IsOrientationPreserving (standardOrientation 3) Y.orientation φ₁ ∧
    IsOrientationPreserving (standardOrientation 3) Y.orientation φ₂
  /-- The balls of radius four are disjoint. -/
  disjoint : Disjoint (φ₁ '' closedBall 0 4) (φ₂ '' closedBall 0 4)
  /-- The exterior of the two balls. -/
  exterior : IsExteriorEmbedding X Y (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) e
  /-- In the collars the charts differ by the turn. -/
  turn : ∀ v ∈ collarShell, e (φ₁ v) = e (φ₂ (Canon.sphereTurn v))
  /-- The exterior covers. -/
  cover : e '' (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1)ᶜ = univ
  /-- Two points of the exterior have one image only in the collars. -/
  eq_iff : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
    ∀ q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1, e p = e q →
      p = q ∨ ∃ v ∈ collarShell, (p = φ₁ v ∧ q = φ₂ (Canon.sphereTurn v)) ∨
        (q = φ₁ v ∧ p = φ₂ (Canon.sphereTurn v))

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The points of the graph `TX` are cut along a non-separating sphere crossed at the places `x`
into those of the graph `T`: the exterior carries the points of `T` onto those of `TX` and only
them, the centres are off `T`, and in the first collar `T` covers the radial lines of the places.
Framings, colours and parametrisations play no part. -/
structure IsSelfGraphCut (X Y : Canon.ClosedOrientedManifold 3) (φ₁ φ₂ : E3 → Y.carrier)
    (e : Y.carrier → X.carrier) (TX : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier)
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier)
    {n : ℕ} (x : Fin n → ℝ) : Prop where
  /-- The manifold is cut. -/
  cut : IsSelfJoined X Y φ₁ φ₂ e
  /-- The exterior carries the points of the graph onto those of the graph. -/
  image_eq : TX.1.image = e '' (T.1.image \ (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1))
  /-- A point of the exterior that goes to the graph is on the graph of the piece. -/
  saturated : ∀ p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1,
    e p ∈ TX.1.image → p ∈ T.1.image
  /-- The centres are off the graph. -/
  center_notMem : φ₁ 0 ∉ T.1.image ∧ φ₂ 0 ∉ T.1.image
  /-- In the collar of the first ball the graph covers the radial lines at the places. -/
  collar : ∀ v ∈ collarShell,
    φ₁ v ∈ T.1.image ↔ ∃ (j : Fin n) (s : ℝ), 0 < s ∧ v = s • !₂[x j, -1, 0]

variable {X Y : Canon.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
  {e : Y.carrier → X.carrier} {TX : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Y.carrier} {n : ℕ} {x : Fin n → ℝ}

/-- Outside the balls the exterior carries the graph of the piece onto the graph. -/
theorem IsSelfGraphCut.apply_mem_image_iff (h : IsSelfGraphCut X Y φ₁ φ₂ e TX T x)
    {y : Y.carrier} (hy : y ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) :
    e y ∈ TX.1.image ↔ y ∈ T.1.image :=
  ⟨h.saturated y hy, fun hm => h.image_eq.ge (mem_image_of_mem e ⟨hm, hy⟩)⟩

end DGGPR.SphereSum

end
