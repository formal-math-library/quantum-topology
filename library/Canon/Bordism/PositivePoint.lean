/-
The positive point, a closed oriented manifold of dimension zero.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean

/-!
# The positive point

A closed oriented manifold of dimension zero is a finite set of points, each with a sign.  Up to
oriented diffeomorphism there are exactly two with one point.  The one whose point has the
positive sign is the *positive point* `pt₊`: an oriented extended field theory of dimension two
is determined by its value there.

## Main definitions

* `BordismB.point`: the positive point, the space `ℝ⁰` with its standard orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The *positive point* `pt₊`: the closed oriented manifold of dimension zero with exactly one
point, whose sign is positive.  The sign of a point of a manifold of dimension zero is its
orientation, one of the two orientations of the tangent space `ℝ⁰`; the positive one is the
standard orientation, that of the empty basis.

See more: schommer-pries-thesis-2d-extended-tqft p.247
Convention: the representative chosen for the point with the positive sign is the space `ℝ⁰` with its standard orientation, `Manifold.Orientation.euclidean 0`. -/
def point : ClosedOrientedManifold 0 where
  carrier := EuclideanSpace ℝ (Fin 0)
  orientation := Manifold.Orientation.euclidean 0

end BordismB
