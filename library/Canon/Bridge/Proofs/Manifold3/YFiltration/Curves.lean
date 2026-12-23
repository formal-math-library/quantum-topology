import Canon.Bridge.Proofs.Manifold3.YFiltration.FlatModel
import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The maps and curves that compare the two models of a Y-graph

The flat Y-clasper lives in `ℝ × ℂ` less three parallel lines, the standard handlebody is space less
three skew lines. The comparison is a change of coordinates after three half turns, each of which
reverses one of the parallel lines; this mirrors the clasps of the leaves. The six mirrored cores
then move straight to the six standard curves.

## Main definitions

* `Clasper.spaceMap`: the change of coordinates.
* `Clasper.flipAngle`: the angle of the half turns.
* `Clasper.mirroredCore`: the cores of the flat Y-clasper with mirrored clasps.
* `Clasper.targetCurve`: parametrisations of the six standard curves.
-/

open Real
open scoped ContDiff

noncomputable section

namespace Clasper

/-- The number by which the plane at the height `h` is multiplied when the three parallel lines
become skew. -/
def lineFactor (h : ℝ) : ℂ := 7 / 3 + ((5 / 7 * h + 1 : ℝ) : ℂ) * slotDir 1

/-- The change of coordinates from `ℝ × ℂ` to space. -/
def spaceMap (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => (5 / 7 * p.1 + 10 / 3) / 3 +
    2 / 3 * (5 / 26 * p.2 * lineFactor p.1 * (starRingEnd ℂ) (slotDir i)).re

/-- The angle of the half turn at the distance `x` along the direction of a slot: `0` up to
`61/20`, `-π` from `103/20` on. -/
def flipAngle (x : ℝ) : ℝ := -π * smoothTransition ((x - 61 / 20) / (21 / 10))

/-- The cores of the flat Y-clasper with the clasps of the leaves mirrored; the height of a leaf
is simplified and its angle runs backwards. -/
def mirroredCore : Bool × Fin 3 → ℝ → ℝ × ℂ
  | (false, k), t => slotRot k (-(sin (3 * t) / 4), 1 + 2 * Complex.exp ((t : ℂ) * Complex.I))
  | (true, k), t =>
    slotRot k (-(13 / 10 * sin t), 21 / 5 - 2 * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))

/-- Parametrisations of the six standard curves. -/
def targetCurve : Bool × Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)
  | (false, k), t => WithLp.toLp 2 fun i =>
    if i = k then 2 * (15 / 17 * cos t - 8 / 17 * sin t)
    else if i = k + 1 then 8 / 17 * cos t + 15 / 17 * sin t else 0
  | (true, k), t => WithLp.toLp 2 fun i =>
    if i = k then 2 - cos t / 2 else if i = k + 2 then -(sin t / 2) else 0

end Clasper

end
