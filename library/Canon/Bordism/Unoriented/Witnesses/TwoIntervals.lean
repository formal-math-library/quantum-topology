/-
Two intervals between two pairs of points, straight and crossed, without orientations.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Bordism.Interval

/-!
# Two intervals, straight and crossed, without orientations

Two disjoint intervals form a bordism from two points to two points in two ways: straight, each
interval joining the `i`-th incoming point to the `i`-th outgoing point, and crossed, the first
interval ending at the second outgoing point and the second at the first.  The manifolds and the
incoming collars are the same; the bordisms differ in their outgoing collars only, and they are
not equivalent.  These are the unoriented twins of the witnesses of
`Canon.Bordism.Witnesses.TwoIntervals`.

## Main definitions

* `Unoriented.BordismB.twoPoints`: two points.
* `Unoriented.BordismB.twoIntervals`: the straight pair of intervals, a bordism from `twoPoints`
  to itself.
* `Unoriented.BordismB.crossedIntervals`: the crossed pair of intervals.

## Main results

* `Unoriented.BordismB.not_equiv_twoIntervals_crossedIntervals`: the straight and the crossed
  pair are not equivalent bordisms.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open _root_.BordismB

/-- Two points: the disjoint union of two copies of the one-point manifold `ℝ⁰`. -/
def twoPoints : ClosedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- The straight pair of intervals: the disjoint union of two intervals `[0, 1]`, as a bordism
from two points to two points in which the `i`-th interval joins the `i`-th incoming point to
the `i`-th outgoing point. -/
def twoIntervals : BordismB twoPoints twoPoints :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (0 : ℝ) 1
    inCollar := twoIntervalsInCollar
    outCollar := twoIntervalsOutCollar
    isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
        isLocalDiffeomorph_twoIntervalsInCollar
        isLocalDiffeomorph_twoIntervalsOutCollar
    injective_collar := Manifold.injective_elimCollar
        injective_twoIntervalsInCollar
        injective_twoIntervalsOutCollar
        disjoint_range_twoIntervalsCollars
    boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar boundary_twoIntervals }

/-- The crossed pair of intervals: the same manifold and incoming collar as the straight pair,
but the first interval ends at the second outgoing point and the second interval at the
first. -/
def crossedIntervals : BordismB twoPoints twoPoints :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (0 : ℝ) 1
    inCollar := twoIntervalsInCollar
    outCollar := crossedIntervalsOutCollar
    isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
        isLocalDiffeomorph_twoIntervalsInCollar
        isLocalDiffeomorph_crossedIntervalsOutCollar
    injective_collar := Manifold.injective_elimCollar
        injective_twoIntervalsInCollar
        injective_crossedIntervalsOutCollar
        disjoint_range_crossedIntervalsCollars
    boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar boundary_crossedIntervals }

/-- The straight and the crossed pair of intervals are not equivalent bordisms: an equivalence
would be a continuous map respecting the incoming and the outgoing end points, and would send
the two end points of the first interval into different intervals.  No orientation is needed to
tell them apart. -/
theorem not_equiv_twoIntervals_crossedIntervals : ¬ twoIntervals.Equiv crossedIntervals := by
  rintro ⟨ψ, ⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩
  refine not_continuous_straight_crossed (fun z => ψ z) ψ.continuous (fun x => h1 _ ?_)
    (fun y => h2 _ ?_)
  · simpa [Manifold.halfLineMk] using hε
  · simpa [Manifold.halfLineMk] using hδ

end BordismB

end

end Unoriented
