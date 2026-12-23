/-
The surgery theorem of Gordon and Luecke: statement.
-/
import Canon.Manifold3.DehnSurgeryAlong
import Canon.Knot.Peripheral
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot

/-!
# Non-trivial Dehn surgery on a non-trivial knot never gives the 3-sphere

Let `K` be a tame knot in the 3-sphere and let `ν` be a tube of `K`: an embedding of the solid
torus `S¹ × D²` with core `K`, a closed tubular neighbourhood of `K`.  Its boundary torus carries
the meridian `μ` and the longitude `λ` of the solid torus.  If the Dehn surgery on `K` along a
slope `p μ + q λ` with `q ≠ 0`, that is along a slope other than the meridian, is homeomorphic to
the 3-sphere, then some homeomorphism of the 3-sphere maps `K` onto the unknot.

The 3-sphere is the unit sphere of Euclidean 4-space, a knot is a subset of it, and the unknot is
the great circle `Knot.sphereUnknot`.  A slope on the boundary torus is given by its coordinates,
coprime integers `p` and `q`, in the meridian and the longitude of the tube; the coordinate `q`
does not depend on the longitude chosen, and it vanishes exactly for the meridian.
-/

open Metric

namespace Knot

/-- The surgery theorem.  Let `K` be a tame knot in the 3-sphere, given with a tube `ν`, a closed
tubular neighbourhood of `K`, and let `p`, `q` be integers with `q ≠ 0`, so that the slope
`p μ + q λ` on the boundary torus of the tube (`μ` the meridian, `λ` the longitude of the solid
torus) is not the meridian.  If a space `W` obtained from the 3-sphere by Dehn surgery along the
tube with this slope is homeomorphic to the 3-sphere, then `K` is coarsely equivalent to the
unknot: some homeomorphism of the 3-sphere onto itself maps `K` onto the unknot.

Catalogue: qt-thm-gordon-luecke-surgery-theorem
First proved or stated (we believe): Gordon–Luecke (1989), Knots are determined by their complements. -/
theorem coarseEquivalent_unknot_of_isDehnSurgeryAlong_homeomorph_sphere
    (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hν : IsTube K ν) (p q : ℤ) (hq : q ≠ 0) (W : Type*) [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgeryAlong ν p q W)
    (hS : Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    CoarseEquivalent K sphereUnknot :=
  sorry

end Knot
