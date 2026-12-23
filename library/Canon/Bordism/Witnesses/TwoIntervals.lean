/-
Two intervals between two pairs of points, straight and crossed: bordisms that are not equivalent.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.Interval

/-!
# Two intervals, straight and crossed

Two disjoint intervals form a bordism from two positive points to two positive points in two
ways: straight, each interval joining the `i`-th incoming point to the `i`-th outgoing point, and
crossed, the first interval ending at the second outgoing point and the second at the first.
The underlying oriented manifolds and the incoming collars are the same; the bordisms differ in
their outgoing collars only, and they are not equivalent.

## Main definitions

* `BordismB.twoPoints`: two positive points.
* `BordismB.twoIntervals`: the straight pair of intervals, a bordism from `twoPoints` to itself.
* `BordismB.crossedIntervals`: the crossed pair of intervals.

## Main results

* `BordismB.not_equiv_twoIntervals_crossedIntervals`: the straight and the crossed pair are not
  equivalent bordisms.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- Two positive points: the disjoint union of two copies of the one-point manifold `ℝ⁰`, each
with its standard orientation. -/
def twoPoints : ClosedOrientedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)
  orientation := (Manifold.Orientation.euclidean 0).sum (Manifold.Orientation.euclidean 0)

/-- The straight pair of intervals: the disjoint union of two intervals `[0, 1]`, as a bordism
from two positive points to two positive points in which the `i`-th interval joins the `i`-th
incoming point to the `i`-th outgoing point. -/
def twoIntervals : BordismB twoPoints twoPoints :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (0 : ℝ) 1
    orientation := (Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1)
    inCollar := twoIntervalsInCollar
    outCollar := twoIntervalsOutCollar
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_twoIntervalsInCollar
    injective_inCollar := injective_twoIntervalsInCollar
    preserves_inCollar := preserves_twoIntervalsInCollar
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_twoIntervalsOutCollar
    injective_outCollar := injective_twoIntervalsOutCollar
    reverses_outCollar := reverses_twoIntervalsOutCollar
    disjoint_range := disjoint_range_twoIntervalsCollars
    boundary_eq := boundary_twoIntervals }

/-- The crossed pair of intervals: the same oriented manifold and incoming collar as the straight
pair, but the first interval ends at the second outgoing point and the second interval at the
first. -/
def crossedIntervals : BordismB twoPoints twoPoints :=
  letI : ChartedSpace (EuclideanHalfSpace (0 + 1)) (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) (Set.Icc (0 : ℝ) 1))
  letI : IsManifold (𝓡∂ (0 + 1)) ∞ (Set.Icc (0 : ℝ) 1) :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ (Set.Icc (0 : ℝ) 1))
  { carrier := Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (0 : ℝ) 1
    orientation := (Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1)
    inCollar := twoIntervalsInCollar
    outCollar := crossedIntervalsOutCollar
    isLocalDiffeomorph_inCollar := isLocalDiffeomorph_twoIntervalsInCollar
    injective_inCollar := injective_twoIntervalsInCollar
    preserves_inCollar := preserves_twoIntervalsInCollar
    isLocalDiffeomorph_outCollar := isLocalDiffeomorph_crossedIntervalsOutCollar
    injective_outCollar := injective_crossedIntervalsOutCollar
    reverses_outCollar := reverses_crossedIntervalsOutCollar
    disjoint_range := disjoint_range_crossedIntervalsCollars
    boundary_eq := boundary_crossedIntervals }

/-- The straight and the crossed pair of intervals are not equivalent bordisms: an equivalence
would be a continuous map respecting the incoming and the outgoing end points, and would send
the two end points of the first interval into different intervals. -/
theorem not_equiv_twoIntervals_crossedIntervals : ¬ twoIntervals.Equiv crossedIntervals := by
  rintro ⟨ψ, -, ⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩
  refine not_continuous_straight_crossed (fun z => ψ z) ψ.continuous (fun x => h1 _ ?_)
    (fun y => h2 _ ?_)
  · simpa [Manifold.halfLineMk] using hε
  · simpa [Manifold.halfLineMk] using hδ

end BordismB
