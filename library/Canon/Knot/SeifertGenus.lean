/-
The Seifert genus of a knot in the 3-sphere.
-/
import Canon.Knot.Seifert
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The Seifert genus of a knot in the 3-sphere

A knot in the 3-sphere bounds compact connected orientable surfaces, its Seifert surfaces, and
the least genus that occurs among them is an invariant of the knot: its Seifert genus.  The
unknot is the only knot of Seifert genus zero, and the trefoil has Seifert genus one.

## Main definition

* `Knot.seifertGenus K`: the Seifert genus of the knot `K` of the 3-sphere.

The 3-sphere is the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` of `ℝ⁴`.  On this
ambient space `Knot.seifertGenus` has the same values as `Knot.genus`, which is stated for knots
in an arbitrary 3-manifold.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The **Seifert genus** `g(K)` of a knot `K` in the 3-sphere, the unit sphere of `ℝ⁴`: the
smallest number `g` for which `K` has a Seifert surface of genus `g`.  A Seifert surface of `K`
is a subset `F` of the sphere which is a compact connected orientable surface, smoothly embedded,
with boundary the image of `K` (`Knot.IsSeifertSurface`), and `F` has genus `g` when it is
homeomorphic to the closed orientable surface of genus `g` with one open disc removed
(`Surface.IsOfType F g 1 0`): gluing the disc back along the boundary circle gives the closed
surface whose genus is counted.

See more: standard textbooks
Convention: the surfaces are orientable and carry no orientation, which does not change the genera that occur; the value would be `0` for a knot without any Seifert surface, and every knot of the 3-sphere has one. -/
noncomputable def seifertGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℕ :=
  sInf {g | ∃ F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0}

end Knot
