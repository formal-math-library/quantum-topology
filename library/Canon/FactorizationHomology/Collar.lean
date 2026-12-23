/-
Embeddings of the plane that are proper at one end: collars of marked intervals.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.PlaneMap

/-!
# Embeddings of the plane that are proper at one end

A surface with a marked interval in its boundary is given in this library by the surface
without its boundary together with an embedding of the plane, a collar of the interval, which
is proper at the end of the plane where the interval lies.

## Main definitions

* `FactorizationHomology.Surface.IsProperAtEnd c`: the images under the oriented embedding `c`
  of the plane of the half-planes `t ≤ x` are closed, so that `c` is proper at the end
  `x = +∞` of the plane.
-/

universe u

open CategoryTheory

namespace FactorizationHomology

namespace Surface

/-- The oriented embedding `c` of the plane in the oriented surface `S` is *proper at the end
`x = +∞`*: for every real number `t`, the image of the closed half-plane `{(x, y) | t ≤ x}` is
closed in `S`; so `c` restricts to a closed embedding of each of these half-planes.

Such an embedding is used as a collar: it marks an interval in the boundary of a surface whose
boundary is not part of `S`.  The interval is the end `x = +∞` of the plane, with `y` as its
coordinate, and the image of `c` is a neighbourhood of the interval, in which `x` measures the
depth.  The images of the half-planes `t ≤ x` being closed says that nothing of `S` lies
beyond the interval, nor beyond its two ends: a sequence of points `c (xₙ, yₙ)` with `xₙ`
bounded below that converges in `S` converges to a point `c (x, y)`. -/
def IsProperAtEnd {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S) : Prop :=
  ∀ t : ℝ, IsClosed (Hom.toContinuousMap c '' {p | t ≤ ModelDisk.toPlane p 0})

end Surface

end FactorizationHomology
