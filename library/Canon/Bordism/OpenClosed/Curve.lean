/-
Compact oriented one-manifolds with boundary.
-/
import Canon.Manifold.OrientedManifold
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sum
import Canon.Surface.Torus
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Compact oriented one-manifolds

The objects of the open-closed cobordism category are compact oriented one-manifolds, possibly
with boundary. Up to diffeomorphism they are the finite disjoint unions of circles and intervals.

## Main definitions

* `CompactOrientedCurve`: a compact oriented smooth one-manifold with boundary.
* `CompactOrientedCurve.empty`, `CompactOrientedCurve.sum`: the empty one, and disjoint unions.
* `CompactOrientedCurve.circle`, `CompactOrientedCurve.interval`: the two connected ones.
* `CompactOrientedCurve.circleVal`, `CompactOrientedCurve.intervalVal`: their points as numbers.
* `CompactOrientedCurve.ofSeq`: the disjoint union of circles (entry `0`) and intervals
  (entry `1`) listed by a finite sequence.

## Implementation notes

All one-manifolds are charted over the half line, so that disjoint unions of circles and intervals
are manifolds over one model; the circle is moved there by `Manifold.OverHalfSpace`.
-/

open scoped Manifold ContDiff

noncomputable section

/-- A compact oriented smooth one-manifold, possibly with boundary: an oriented manifold over
the half line whose space is compact.

See more: moore-segal-dbranes-ktheory-2d-tft p.6, lauda-pfeiffer-open-closed-strings p.15 -/
structure CompactOrientedCurve extends Manifold.OrientedManifold.{0} (𝓡∂ 1) where
  [compactSpace : CompactSpace carrier]

namespace CompactOrientedCurve

instance (X : CompactOrientedCurve) : CompactSpace X.carrier := X.compactSpace

/-- The empty one-manifold, the unit for disjoint unions. -/
def empty : CompactOrientedCurve :=
  letI : ChartedSpace (EuclideanHalfSpace 1) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty }

instance : IsEmpty empty.carrier := inferInstanceAs (IsEmpty Empty)

/-- The disjoint union of two compact oriented one-manifolds, with the two orientations. -/
def sum (X Y : CompactOrientedCurve) : CompactOrientedCurve where
  carrier := X.carrier ⊕ Y.carrier
  orientation := X.orientation.sum Y.orientation

/-- The circle, with the counterclockwise orientation, as a one-manifold over the half line
without boundary points. -/
def circle : CompactOrientedCurve :=
  { carrier := Manifold.OverHalfSpace 1 Circle
    orientation := Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation }

/-- The closed interval `[0, 1]`, oriented from `0` to `1`. -/
def interval : CompactOrientedCurve where
  carrier := Set.Icc (0 : ℝ) 1
  orientation := Manifold.Orientation.icc 0 1

/-- A point of the circle as a point of the unit circle of the complex plane. -/
def circleVal (x : circle.carrier) : ℂ :=
  (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm x : Circle) : ℂ)

/-- A point of the interval as a real number between `0` and `1`. -/
def intervalVal (x : interval.carrier) : ℝ :=
  Subtype.val (p := fun t : ℝ => t ∈ Set.Icc (0 : ℝ) 1) x

/-- The connected one-manifold of a letter: the circle for `0` and the interval for `1`. -/
def ofFin : Fin 2 → CompactOrientedCurve
  | 0 => circle
  | 1 => interval

/-- The standard one-manifold of a finite sequence with entries in `{0, 1}`: the ordered disjoint
union of a circle for every entry `0` and an interval for every entry `1`.

See more: lauda-pfeiffer-open-closed-strings p.15
Convention: the summands are abstract copies of the circle and of the closed unit interval; no embedding in the plane is kept. -/
def ofSeq : List (Fin 2) → CompactOrientedCurve
  | [] => empty
  | a :: l => (ofFin a).sum (ofSeq l)

end CompactOrientedCurve
