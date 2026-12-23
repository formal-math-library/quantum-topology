import Canon.Cluster.Feed
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# The mutation of the symplectic double in coordinates

Fock and Goncharov attach to a feed `i = (I, ε, d)` the feed torus `D_i` of the symplectic
double, a split torus with coordinates `(B_j, X_j)`, `j ∈ I`, and to a mutation of feeds in a
direction `k` a birational map `μ_k : D_i → D_i'` to the torus of the mutated feed, given by
the pullbacks of the coordinates of the second torus.

## Main definition

* `Cluster.Feed.mutateDouble f k p`: the coordinates of the image under `μ_k` of the point of
  `D_i` with coordinates `p = (B, X)`.
-/

namespace Cluster.Feed

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The mutation `μ_k : D_i → D_i'` of the symplectic double in a direction `k`, in
coordinates.  For a feed `f = (I, ε, d)` and the point of the feed torus `D_i` with coordinates
`p = (B, X)` in a field, the value is the pair `(B', X')` of the coordinates of the image of
the point in the feed torus `D_i'` of the feed mutated in the direction `k`, whose index set is
identified with `I`:

* `B' i = B i` for `i ≠ k`, and `B' k = (B_k⁻ + X k * B_k⁺) / (B k * (1 + X k))` with the
  monomials `B_k⁺ = ∏_{j : ε k j > 0} B j ^ ε k j` and `B_k⁻ = ∏_{j : ε k j < 0} B j ^ (-ε k j)`;
* `X' k = (X k)⁻¹`, and `X' i = X i * (1 + X k ^ (-sgn (ε i k))) ^ (-ε i k)` for `i ≠ k`.

The coordinates of the image of a point are the values at the point of the pullbacks
`μ_k^* B'_i` and `μ_k^* X'_i` of the coordinates of `D_i'`.

See more: fock-goncharov-quantum-dilogarithm p.15
See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.15
Convention: the birational map is given at a point of the torus with coordinates in a field, by the coordinates of the image of the point; a division by zero has the value `0`, which occurs only off the torus or off the domain of the map. -/
def mutateDouble (f : Feed I) (k : I) (p : (I → K) × (I → K)) : (I → K) × (I → K) :=
  (fun i =>
      if i = k then
        (∏ j, p.1 j ^ (-f.ε k j).toNat + p.2 k * ∏ j, p.1 j ^ (f.ε k j).toNat) /
          (p.1 k * (1 + p.2 k))
      else p.1 i,
    fun i =>
      if i = k then (p.2 k)⁻¹ else p.2 i * (1 + p.2 k ^ (-(f.ε i k).sign)) ^ (-f.ε i k))

end Cluster.Feed
