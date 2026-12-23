/-
Tubes around the torus knots in the thickened annulus.
-/
import Canon.Homfly.AnnulusStack
import Canon.Braid.Closure

/-!
# Torus knots in the thickened annulus

The torus knot `T(m, n)` lies on the boundary of a tube around the core of the thickened annulus
and is framed by this torus.  Its satellites are formed along the maps described here.

## Main definitions

* `Homfly.Annulus.torusPoint θ φ`: the points of the torus.
* `Homfly.Annulus.IsTorusKnotTube m n E`: the map `E` is a tube around `T(m, n)` with its torus
  framing.
-/

noncomputable section

namespace Homfly.Annulus

open Braid.ClosedBraid

/-- The point with the angles `θ`, along the core, and `φ`, around it, on the torus of radius
`1 / 4` about the core circle `|w| = 3 / 2` at height `0`: at distance `3 / 2 + sin φ / 4` from the
axis and at height `cos φ / 4`.  With growing `φ` it turns right-handedly about the core. -/
def torusPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (3 / 2 + Real.sin φ / 4, Real.cos φ / 4) θ

/-- The map `E` is a tube around the torus knot `T(m, n)` in the thickened annulus, framed by its
torus: an orientation-preserving embedding of the thickened annulus into itself that takes the
core circle, run counterclockwise, to the curve that winds `m` times along the core and `n` times
around it on the torus, point by point, and the vertical direction along it to the side of the
torus into which the angle around the core grows.  Forming the satellite of `T(m, n)` with a
pattern is `Homfly.ClosedSkein.pushMap` along such a map.

See more: morton-manchon-geometrical-relations-plethysms p.15
Convention: the torus has radius 1/4 about the core |w| = 3/2; for n > 0 the knot winds right-handedly, so the closed braid has positive crossings; the vertical vector goes to a positive multiple of the meridional tangent plus a multiple of the velocity; said for coprime m ≥ 1 and n, the cable of a knot. -/
def IsTorusKnotTube (m : ℕ) (n : ℤ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  IsEmbeddingFamily (fun _ => region) region (fun _ : Fin 1 => E) ∧
    ∀ t : ℝ, E (cyl (3 / 2, 0) t) = torusPoint (m * t) (n * t) ∧
      ∃ e b : ℝ, 0 < e ∧
        fderiv ℝ E (cyl (3 / 2, 0) t) vertical =
          e • deriv (torusPoint (m * t)) (n * t) +
            b • deriv (fun u : ℝ => torusPoint (m * u) (n * u)) t

end Homfly.Annulus
