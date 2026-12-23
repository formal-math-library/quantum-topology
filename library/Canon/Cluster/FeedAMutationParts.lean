import Canon.Cluster.Feed
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# The two parts of the mutation of a feed `A`-torus

Fock and Goncharov decompose the mutation `μ_k` of the feed `A`-torus of a feed `(I, ε, d)` in a
direction `k` as `μ_k = μ'_k ∘ μ♯_k`: a birational automorphism `μ♯_k` of the torus followed by
the mutation isomorphism `μ'_k` to the feed `A`-torus of the mutated feed, a monomial map.
Both are written with the two monomials `A_k⁺ = ∏_j A_j ^ [ε_kj]₊` and
`A_k⁻ = ∏_j A_j ^ [-ε_kj]₊` in the coordinates `A_j` of the torus.

## Main definitions

* `Cluster.Feed.aMutationParts f k a`: the values `A_k⁺` and `A_k⁻` of the two monomials at the
  point with coordinates `a`, and the coordinates of the images of this point under `μ♯_k` and
  under `μ'_k`.
-/

namespace Cluster.Feed

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The monomials `A_k⁺`, `A_k⁻` and the maps `μ♯_k`, `μ'_k` of the feed `A`-torus of a feed
`f = (I, ε, d)` for a direction `k`, at the point of the torus with coordinates `a = (a j)` in a
field.  The value is `((A_k⁺, A_k⁻), μ♯_k a, μ'_k a)`, where

* `A_k⁺ = ∏_j a j ^ [ε k j]₊` and `A_k⁻ = ∏_j a j ^ [-ε k j]₊`, with `[n]₊ = n` for `n ≥ 0` and
  `[n]₊ = 0` for `n < 0`;
* `μ♯_k a` has the coordinates `a j` for `j ≠ k` and `a k * (1 + A_k⁺ / A_k⁻)⁻¹` at `k`: the
  image of the point under the birational automorphism `μ♯_k` of the torus;
* `μ'_k a` has the coordinates `a j` for `j ≠ k` and `A_k⁻ / a k` at `k`: the image of the point
  under the mutation isomorphism `μ'_k` to the feed `A`-torus of the feed mutated in the
  direction `k`, whose index set is identified with `I`.

The coordinates of the image of a point are the values at the point of the pullbacks of the
coordinates.

See more: fock-goncharov-quantum-dilogarithm p.20
See more: fock-goncharov-quantum-dilogarithm p.19
See more: fock-goncharov-quantum-dilogarithm p.20
Convention: the monomials and the two maps are given at a point of the torus with coordinates in a field, each map by the coordinates of the image of the point; a division by zero has the value `0`, which occurs only off the torus or off the domain of the birational map. -/
def aMutationParts (f : Feed I) (k : I) (a : I → K) : (K × K) × (I → K) × (I → K) :=
  ((∏ j, a j ^ (f.ε k j).toNat, ∏ j, a j ^ (-f.ε k j).toNat),
    Function.update a k
      (a k * (1 + (∏ j, a j ^ (f.ε k j).toNat) / ∏ j, a j ^ (-f.ε k j).toNat)⁻¹),
    Function.update a k ((∏ j, a j ^ (-f.ε k j).toNat) / a k))

end Cluster.Feed
