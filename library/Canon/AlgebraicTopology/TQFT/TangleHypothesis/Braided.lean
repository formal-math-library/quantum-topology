import Canon.Geometry.Manifold.Corners
import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.VectorBundle.Framing

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Tangle

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]

variable (n k M) in
/-- An `n`-tangle in `n + k` dimensions: a compact smooth `n`-manifold `M` with corners, smoothly
embedded in the cube `[0, 1]^(n + k)` and meeting its boundary only in the faces of the last `n`
directions, transversally: a corner of codimension `j` lies on exactly `j` of these faces, and the
differential there is onto the `j` directions across them.

The source, which speaks roughly, asks that the corners of codimension `j` lie where the last `j`
coordinates are `0` or `1`. Here they may lie on any `j` of the faces of the last `n` directions, as
the sides of the square do for the identity of an identity; for `n ≤ 1` this is the same. The source
does not print that the tangle lies off the other faces and crosses these ones; that is what allows
two tangles with the same end to be stacked, and smoothed near the common end.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §7, p. 23. -/
structure CubeTangle [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M] where
  /-- The embedding of `M`. -/
  toFun : M → EuclideanSpace ℝ (Fin (n + k))
  compactSpace : CompactSpace M
  contMDiff : ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
    ∞ toFun
  isEmbedding : IsEmbedding toFun
  mfderiv_injective (p : M) : Function.Injective
    (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) toFun p)
  mem_cube (p : M) (i : Fin (n + k)) : toFun p i ∈ Icc 0 1
  /-- `M` lies off the faces of the first `k` directions. -/
  neat (p : M) (i : Fin (n + k)) (hi : i.val < k) : toFun p i ≠ 0 ∧ toFun p i ≠ 1
  /-- The corners of codimension `j` are the points on `j` faces. -/
  corner (p : M) : (Finset.univ.filter fun i : Fin (n + k) =>
    k ≤ i.val ∧ (toFun p i = 0 ∨ toFun p i = 1)).card =
      (chartAt (EuclideanQuadrant n) p).cornerIndex p
  /-- `M` is transverse to the faces: at every point the tangent space maps onto the space of the
  directions across the faces through that point. -/
  transverse (p : M) : Function.Surjective
    fun (v : TangentSpace (modelWithCornersEuclideanQuadrant n) p)
      (i : {i : Fin (n + k) // k ≤ i.val ∧ (toFun p i = 0 ∨ toFun p i = 1)}) =>
        EuclideanSpace.proj (𝕜 := ℝ) i.1 (mfderiv (modelWithCornersEuclideanQuadrant n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) toFun p v)

end Tangle

end Manifold
