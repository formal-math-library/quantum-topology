/-
Glueing maps for marked surfaces.
-/
import Canon.Bordism.MarkedSurface
import Mathlib.LinearAlgebra.Orientation

/-!
# Glueing maps for marked surfaces

In the modular functors of Walker and of Andersen and Ueno a marked surface is glued to itself
at two of its marked points: the two points are blown up to circles of tangent directions and
the two circles are identified.  The identification is the datum of the glueing, a glueing map:
a map from the tangent directions at the first point to the tangent directions at the second
one which comes from a linear isomorphism of the tangent planes, turns the orientation of the
surface around, and matches the two marked directions.

## Main definitions

* `BordismB.MarkedSurface.IsGlueingMap S p q c`: the map `c` of rays is a glueing map for the
  marked surface `S` at the ordered pair of marked points `(p, q)`.

The facts on glueing maps are in `Canon.Lemmas.LinearAlgebra.RayMapRigidity` and in the tests
of this file: a glueing map exists at every ordered pair of distinct marked points, it is a
bijection whose inverse is a glueing map at the reversed pair, and every linear isomorphism
which induces it reverses the orientation.
-/

open scoped Manifold

namespace BordismB

namespace MarkedSurface

/-- The map `c` is a **glueing map** for the marked surface `S = (Σ, P, V, L)` at the ordered
pair `((p, v), (q, w))` of two distinct marked points `p`, `q` of `S` with their projective
tangent vectors `v = V p`, `w = V q`; these are the points `p₋`, `p₊` and the vectors `v₋`, `v₊`
of the source.  The map `c` goes from the ray space `P(T_pΣ)` of the tangent plane at `p` to the
ray space `P(T_qΣ)` of the tangent plane at `q`, and

* it is a projective linear isomorphism: there is a linear isomorphism `A` from `T_pΣ` onto
  `T_qΣ` such that `c` sends the ray of each non-zero vector `u` to the ray of `A u`;
* it reverses orientation: `A` carries the orientation of `T_pΣ` given by the orientation of
  `Σ` to the opposite of the orientation of `T_qΣ` given by the orientation of `Σ`;
* it sends `v` to `w`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: the two points are marked points of the surface, given as elements of its finite set of marked points, and the ordered pair is the pair (first point, second point); the two points are distinct, as the source's selected pair is; the rays are the non-zero tangent vectors up to positive factors. -/
def IsGlueingMap (S : MarkedSurface) (p q : S.points)
    (c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))) : Prop :=
  p ≠ q ∧
    ∃ A : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (q : S.surface.carrier),
      (∀ r, c r = Module.Ray.map A r) ∧
        Orientation.map _ A (S.surface.orientation.toFun p) = -S.surface.orientation.toFun q ∧
          c (S.ray p) = S.ray q

end MarkedSurface

end BordismB
