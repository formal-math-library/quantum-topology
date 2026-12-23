/-
The cable of a knot in the 3-sphere along a tube of the knot.
-/
import Canon.Knot.Cable

/-!
# The cable of a knot along a tube

A tube `T` of a knot `K` in the 3-sphere is an embedding of the solid torus `S¹ × ℂ` around `K`.
Let the 3-sphere carry an orientation `o`.  When `T` preserves orientation and is zero-framed, it
carries the longitude `t ↦ (t, 1)` of the model solid torus to the longitude of `K`, and the curve
`t ↦ (q t, e^{ipt})` of slope `p/q` on the torus `S¹ × S¹` to a knot on the boundary torus of the
tube: the `(p, q)`-cable of `K` along `T`, for the orientation `o`.

## Main definitions

* `Knot.Tube.IsCableCurve T o p q C`: the knot `C` is the `(p, q)`-cable of the knot along its
  tube `T`, in the 3-sphere oriented by `o`.

For the standard orientation of the 3-sphere, the relation `Knot.IsCable p q K C` holds when `C`
is isotopic to the `(p, q)`-cable of `K` along some tube.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The knot `C` is the `(p, q)`-cable of the knot `K` along the tube `T` of `K`, in the 3-sphere
with the orientation `o`.  The tube is zero-framed, so that its parallel `t ↦ T 0 (t, 1)` is the
longitude of `K`; it preserves orientation, from the standard orientation of the solid torus
`S¹ × ℂ` to the orientation `o` of the 3-sphere, so that its meridian `θ ↦ T 0 (0, e^{iθ})` turns
around `K` in the sense that is right-handed for `o`; and at every time `t` the knot `C` is at the
point `T 0 (q t, e^{ipt})` of the boundary torus of the tube.  So `C` runs `q` times along `K` and
turns `p` times around it: in the first homology of the boundary torus it is `p` times the
meridian plus `q` times the longitude.

A tube has such a cable only for coprime `p` and `q`: for other pairs the curve on the torus is
not a simple closed curve.  It has one for at most one of the two orientations of the 3-sphere,
and the `(p, q)`-cable for the opposite orientation is a `(-p, q)`-cable for `o`.

See more: kalfagianni-tran-knot-cabling p.4
See more: kalfagianni-tran-knot-cabling p.4
Convention: the model solid torus is `S¹ × ℂ` with `S¹ = ℝ / 2π`, its smaller concentric solid torus the one of the closed unit disc, and the curve of slope `p/q` on the boundary of the latter is `t ↦ (q t, e^{ipt})`, with this parametrization; the slope `p/q` is `p` meridians plus `q` longitudes; all coprime pairs are allowed, including those with `|q| ≤ 1`. -/
def IsCableCurve (T : Tube K)
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (p q : ℤ)
    (C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  T.IsZeroFramed ∧ T.PreservesOrientation o ∧ T.IsTorusCurve p q C

end Tube

end Knot
