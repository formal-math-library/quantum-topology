import Canon.Cluster.CoordinateSeed.Mutation
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Floor

/-!
# Mutations and isomorphisms of seeds as maps of the seed tori

A seed `i = (I, I₀, ε, d)` of Fock and Goncharov has a seed `X`-torus and a seed `A`-torus, two
split tori with one coordinate for each vertex: the cluster coordinates `X_i` and `A_i`.  The
mutation `μ_k` of the seed in the direction of a vertex `k` that is not frozen gives a positive
rational map of each torus to the corresponding torus of the mutated seed, again written `μ_k`,
and an isomorphism `σ` of seeds gives an isomorphism of each torus, again written `σ`.  A
positive rational map of split tori is given by formulas without subtraction for the pullbacks
of the coordinates, so it has a value at the points of the torus in every semifield; here the
maps are given in this way, as maps of the families of coordinates of a point.

## Main definitions

* `Cluster.CoordinateSeed.IsSeedTorusMap s t φ ψ`: the maps `φ` of seed `X`-tori and `ψ` of seed
  `A`-tori, from the tori of the seed `s` to those of the seed `t`, are the two maps of a
  mutation of `s` with result `t` or of an isomorphism of seeds from `s` to `t`.
* `Cluster.CoordinateSeed.IsSeedTorusMap.xMutation s k`,
  `Cluster.CoordinateSeed.IsSeedTorusMap.aMutation s k`: the formulas of the mutation `μ_k` on the
  points of the seed `X`-torus and of the seed `A`-torus.
-/

namespace Cluster

namespace CoordinateSeed

universe u v

variable {I : Type*} {K : Type*} [Semifield K]

/-- The formula of the mutation `μ_k` on the points of the seed `X`-torus of a seed
`i = (I, I₀, ε, d)`: the point with the cluster coordinates `x` goes to the point with the
coordinates `X_k' = X_k⁻¹` and, for `i ≠ k`, `X_i' = X_i * (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)`.
The exponent is the integer part of `ε_ik`, which is `ε_ik` when `k` is not frozen. -/
def IsSeedTorusMap.xMutation [Finite I] [DecidableEq I] (s : CoordinateSeed I) (k : I)
    (x : I → K) : I → K :=
  fun i => if i = k then (x k)⁻¹
    else x i * (1 + x k ^ (-Int.sign ⌊s.ε i k⌋)) ^ (-⌊s.ε i k⌋)

/-- The formula of the mutation `μ_k` on the points of the seed `A`-torus of a seed
`i = (I, I₀, ε, d)`: the point with the cluster coordinates `a` goes to the point with the
coordinates `A_i' = A_i` for `i ≠ k` and `A_k'` given by the exchange relation
`A_k * A_k' = ∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj)`.  The exponents are
the integer parts of the `ε_kj`, which are the `ε_kj` when `k` is not frozen. -/
def IsSeedTorusMap.aMutation [Fintype I] [DecidableEq I] (s : CoordinateSeed I) (k : I)
    (a : I → K) : I → K :=
  Function.update a k
    ((∏ j, a j ^ ⌊s.ε k j⌋.toNat + ∏ j, a j ^ (-⌊s.ε k j⌋).toNat) / a k)

/-- Seed mutations and seed isomorphisms as positive birational isomorphisms of seed tori: for
seeds `s = (I, I₀, ε, d)` and `t = (J, J₀, ε', d')`, a map `φ` from the points of the seed
`X`-torus of `s` to those of the seed `X`-torus of `t`, and a map `ψ` from the points of the seed
`A`-torus of `s` to those of the seed `A`-torus of `t`, the pair `(φ, ψ)` is the pair of maps
written `μ_k` of a mutation, or the pair of maps written `σ` of a seed isomorphism.  A point of
a seed torus with values in the semifield `K` is the family of its cluster coordinates.

* Mutation: `k` is a vertex of `s` that is not frozen and `t` is the mutated seed `μ_k(s)`; the
  map `φ = μ_k` of `X`-tori has `μ_k^* X_k' = X_k⁻¹` and
  `μ_k^* X_i' = X_i * (1 + X_k ^ (-sgn ε_ik)) ^ (-ε_ik)` for `i ≠ k`, and the map `ψ = μ_k` of
  `A`-tori has `μ_k^* A_i' = A_i` for `i ≠ k` and
  `A_k * μ_k^* A_k' = ∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj)`, where an
  empty product is `1`.
* Isomorphism: `σ` is a bijection from the vertices of `s` to those of `t` that carries the
  frozen subset, the exchange function and the multipliers of `s` to those of `t`; the maps
  `φ = σ` and `ψ = σ` have `σ^* X'_{σ(i)} = X_i` and `σ^* A'_{σ(i)} = A_i`.

See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-cluster-ensembles p.8
Convention: a rational map of split tori is given on points with values in any semifield `K` with zero, by its formulas for the coordinates, with `0⁻¹ = 0` where a denominator vanishes; a seed is in coordinate form `(I, I₀, ε, d)`, with `ε_ij = (e_i, e_j) d_j` for a seed given by a lattice with a basis. -/
inductive IsSeedTorusMap {I : Type u} [Fintype I] [DecidableEq I] (s : CoordinateSeed I) :
    {J : Type u} → [Finite J] → CoordinateSeed J →
      ((I → K) → J → K) → ((I → K) → J → K) → Prop
  /-- The maps of the mutation in the direction of a vertex `k` that is not frozen. -/
  | mutation (k : I) (hk : k ∉ s.frozen) :
      IsSeedTorusMap s (s.mutate k hk) (IsSeedTorusMap.xMutation s k)
        (IsSeedTorusMap.aMutation s k)
  /-- The maps of an isomorphism `σ` of seeds. -/
  | iso {J : Type u} [Finite J] (t : CoordinateSeed J) (σ : I ≃ J)
      (hfrozen : ∀ i, σ i ∈ t.frozen ↔ i ∈ s.frozen)
      (hε : ∀ i j, t.ε (σ i) (σ j) = s.ε i j) (hd : ∀ i, t.d (σ i) = s.d i) :
      IsSeedTorusMap s t (fun x j => x (σ.symm j)) (fun a j => a (σ.symm j))

end CoordinateSeed

end Cluster
