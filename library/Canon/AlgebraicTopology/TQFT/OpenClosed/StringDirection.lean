/-
Incoming and outgoing string boundaries of open-closed surfaces.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.DecoratedSurface
import Canon.Manifold.SpinBoundary

/-!
# Incoming and outgoing string boundaries

The orientation of an open-closed surface induces one on its boundary, by the rule which puts an
outward vector first.  Each string boundary carries an orientation of its own, and it is
*incoming* when the two agree and *outgoing* when they are opposite.

A circle of the cut already bears a mark which records this.  A segment is oriented by the order
of its two ends, so it agrees with the boundary when it can be traced from its first end to its
second end with a velocity that is positive for the boundary orientation at all times.

## Main definitions

* `OpenClosedBorderedSurface.IsIncoming S i`: the piece `i` of `S` is an incoming string
  boundary.
* `OpenClosedBorderedSurface.IsOutgoing S i`: the piece `i` of `S` is an outgoing string
  boundary.
-/

open Set Module
open scoped Manifold ContDiff

universe u w

noncomputable section

namespace OpenClosedBorderedSurface

namespace Piece

variable {W : Type u}

/-- The piece with the opposite orientation: a circle gets the other mark and a segment has its
two ends exchanged. -/
def reverse : Piece W → Piece W
  | (C, .inl ε) => (C, .inl !ε)
  | (I, .inr (x, y)) => (I, .inr (y, x))

variable [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W]

/-- At the time `t` the curve `γ` runs along the boundary in the positive direction: it has a
velocity `v` there, and some outward vector followed by `v` is a positive basis of the tangent
plane. -/
def RunsWithBoundary (o : Manifold.Orientation (𝓡∂ 2) W) (γ : ℝ → W) (t : ℝ) : Prop :=
  MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ∧
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) (γ t)),
      b.orientation = o.toFun (γ t) ∧
        Manifold.IsOutwardPointing (𝓡∂ 2) (γ t) (b (Fin.cast finrank_euclideanSpace_fin.symm 0)) ∧
        b (Fin.cast finrank_euclideanSpace_fin.symm 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)

/-- The orientation of the piece is the one that the oriented surface gives to its boundary: the
mark of a circle says so, and a segment is traced out, from its first end to its second, by a
curve that runs with the boundary at all times. -/
def HasBoundaryOrientation (o : Manifold.Orientation (𝓡∂ 2) W) : Piece W → Prop
  | (_, .inl ε) => ε = true
  | (I, .inr (x, y)) => ∃ γ : ℝ → W, γ '' Icc 0 1 = I ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, RunsWithBoundary o γ t

end Piece

variable {L : Type w} (S : OpenClosedBorderedSurface.{u} L)

/-- The piece `i` of the surface `S` is an **incoming string boundary**: it is a string
boundary, and its orientation coincides with the one which `S` induces on it.

See more: lazaroiu-open-closed-tft-2d p.5
See more: lazaroiu-open-closed-tft-2d p.4
See more: lazaroiu-open-closed-tft-2d p.5
Convention: the induced orientation puts an outward vector first; the orientation of a segment coincides with it when a curve from the first end to the second traces it with positive velocity. -/
def IsIncoming (i : Fin S.n) : Prop :=
  S.label i = none ∧ (S.piece i).HasBoundaryOrientation S.orientation

/-- The piece `i` of the surface `S` is an **outgoing string boundary**: it is a string
boundary, and its orientation is the opposite of the one which `S` induces on it, so that the
reversed piece has the induced orientation.

See more: lazaroiu-open-closed-tft-2d p.5
See more: lazaroiu-open-closed-tft-2d p.4
See more: lazaroiu-open-closed-tft-2d p.5
Convention: the induced orientation puts an outward vector first; the orientation of a segment is opposite to it when a curve from the second end to the first traces it with positive velocity. -/
def IsOutgoing (i : Fin S.n) : Prop :=
  S.label i = none ∧ (S.piece i).reverse.HasBoundaryOrientation S.orientation

end OpenClosedBorderedSurface
