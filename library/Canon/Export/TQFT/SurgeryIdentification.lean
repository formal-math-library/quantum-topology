/-
The identification of a manifold with the result of surgery along a tube of a link in the sphere.
-/
import Canon.WRT.LinkTrace

/-!
# Gluing identifications of surgeries

`Kirby.IsSurgery` says that a manifold is a result of surgery on a framed link; it forgets the
tube and the map by which the exterior of the tube lies in the manifold.  The notion here keeps
both, so that links of the exterior can be read in the surgered manifold.

## Main definitions

* `Export.IsSurgeryIdentification T o g`: the map `g` identifies the exterior of the tube `T`
  with its part of the oriented manifold obtained by surgery along `T`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/-- The map `g` is a **gluing identification** of the oriented manifold `(M, o)` with the sphere
surgered along the tube `T` of a link: a homeomorphism of `M` with the boundary of the 4-ball
with a 2-handle attached along every solid torus of `T` takes `g x`, for `x` outside the open
tube, to the point `x` of that boundary, and `g` is smooth and orientation preserving outside
the closed tube.  A manifold is a result of surgery on a framed link, in the sense of
`Kirby.IsSurgery`, when it has such an identification for a tube with those framings.

See more: lyubashenko-invariants-mcg p.51
Convention: a relation, for manifolds modelled on the Euclidean space; the values of `g` in the open tube play no role, and no condition on the framing of `T` is part of it. -/
def IsSurgeryIdentification {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube K)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop :=
  WRT.IsSurgeryAlong T o g

end Export

end
