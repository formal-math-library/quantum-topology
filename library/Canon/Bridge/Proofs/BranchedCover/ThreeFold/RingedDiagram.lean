/-
Descending diagrams with small vertical rings at some of their crossings.
-/
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Framed.Basic
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Descending diagrams with rings

A ringed diagram is a shadow of a link in general position, with a base point on each component
where the first coordinate is greatest, and with some of its crossings marked for a ring.  Heights
are admissible for it when a lower component is lower at every crossing and each component
descends from its base point.  A ring at a crossing is a vertical ellipse over a short segment
through the crossing which encircles the two branches.

## Main definitions

* `BranchedCover.RingedDiagram`, `BranchedCover.RingedDiagram.IsAdmissible`,
  `BranchedCover.RingedDiagram.IsEncircling`, `BranchedCover.RingedDiagram.IsSmall`,
  `BranchedCover.RingedDiagram.IsRealisedBy`.

This file contains helper definitions only.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace BranchedCover

/-- A link shadow in general position with base points at the greatest first coordinates and
with marked crossings, each with a direction that is transverse to both branches. -/
structure RingedDiagram where
  /-- The link whose shadow is used. -/
  link : Canon.Link
  isGeneric : link.IsGeneric
  /-- The base point of each component. -/
  base : Fin link.numComponents → ℝ
  lt_base : ∀ k t, (∀ j : ℤ, t ≠ base k + j) → link.curve k t 0 < link.curve k (base k) 0
  not_isDoublePoint_base : ∀ k, ¬link.IsDoublePoint (k, base k)
  /-- The number of marked crossings. -/
  numRings : ℕ
  /-- The two visits of each marked crossing. -/
  visit : Fin numRings → Bool → Fin link.numComponents × ℝ
  visit_mem : ∀ j b, (visit j b).2 ∈ Ico (0 : ℝ) 1
  visit_injective : Injective (uncurry visit)
  shadow_visit : ∀ j, link.shadow (visit j false).1 (visit j false).2 =
    link.shadow (visit j true).1 (visit j true).2
  /-- The direction of each ring in the plane. -/
  dir : Fin numRings → ℝ × ℝ
  planeCross_dir : ∀ j b,
    Canon.Link.planeCross (dir j) (deriv (link.shadow (visit j b).1) (visit j b).2) ≠ 0

namespace RingedDiagram

variable (D : RingedDiagram)

/-- How far a parameter lies after the base point of its component. -/
def turn (p : Fin D.link.numComponents × ℝ) : ℝ :=
  Int.fract (p.2 - D.base p.1)

/-- The order of the visits from below: component after component, each run backwards to its base
point. -/
def IsBelow (p q : Fin D.link.numComponents × ℝ) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ D.turn q < D.turn p

/-- Smooth periodic heights under which, at every crossing, the visit that comes first in the
order from below is the lower one. -/
structure IsAdmissible (f : Fin D.link.numComponents → ℝ → ℝ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ (f k)
  periodic : ∀ k, Periodic (f k) 1
  lt_of_isBelow : ∀ p q : Fin D.link.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 →
    q.2 ∈ Ico (0 : ℝ) 1 → D.link.shadow p.1 p.2 = D.link.shadow q.1 q.2 → D.IsBelow p q →
      f p.1 p.2 < f q.1 q.2

/-- The middles and half heights of rings which encircle the two branches at their crossings. -/
def IsEncircling (f : Fin D.link.numComponents → ℝ → ℝ) (mid half : Fin D.numRings → ℝ) : Prop :=
  ∀ j b, |f (D.visit j b).1 (D.visit j b).2 - mid j| < half j

/-- The point at `s` on the segment through a marked crossing. -/
def segmentPoint (j : Fin D.numRings) (s : ℝ) : ℝ × ℝ :=
  D.link.shadow (D.visit j false).1 (D.visit j false).2 + s • D.dir j

/-- A radius at which the segments through the marked crossings are apart and meet the shadow
at the crossings only. -/
structure IsSmall (ε : ℝ) : Prop where
  pos : 0 < ε
  shadow_eq : ∀ j s, |s| ≤ ε → ∀ k t, D.link.shadow k t = D.segmentPoint j s → s = 0
  segmentPoint_eq : ∀ i j s u, |s| ≤ ε → |u| ≤ ε →
    D.segmentPoint i s = D.segmentPoint j u → i = j

/-- The curve over the shadow of a component at the given height. -/
def lift (f : Fin D.link.numComponents → ℝ → ℝ) (k : Fin D.link.numComponents) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[D.link.curve k t 0, D.link.curve k t 1, f k t]

/-- The vertical ellipse over the segment of radius `ε` through a marked crossing. -/
def ring (ε : ℝ) (mid half : Fin D.numRings → ℝ) (j : Fin D.numRings) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(D.segmentPoint j (ε * Real.cos (2 * Real.pi * t))).1,
    (D.segmentPoint j (ε * Real.cos (2 * Real.pi * t))).2,
    mid j + half j * Real.sin (2 * Real.pi * t)]

/-- The components of a framed link are the lifted components and the rings. -/
def IsRealisedBy (G : Canon.SpatialFramedLink) (f : Fin D.link.numComponents → ℝ → ℝ) (ε : ℝ)
    (mid half : Fin D.numRings → ℝ) : Prop :=
  ∃ e : Fin D.link.numComponents ⊕ Fin D.numRings ≃ Fin G.numComponents,
    (∀ k, G.curve (e (.inl k)) = D.lift f k) ∧
      ∀ j, G.curve (e (.inr j)) = D.ring ε mid half j

end RingedDiagram

end BranchedCover
