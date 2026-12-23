/-
Ranks of residue pairings attached to a graph.
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Ranks of residue pairings of a graph

For exponents `γ k` and numbers `β k` at the vertices of a graph the variables `x (k, a)`,
`a < β k`, stand for the Chern roots of the tautological bundles on a product of Grassmannians.
The residue at zero of a polynomial with the weight `∏ x (k, a) ^ (-γ k)`, times a product over
the edges, gives a pairing of polynomials symmetric in each block of variables. Its rank plays
the role of the cohomology of a quiver Grassmannian.

## Main definitions

* `Cluster.ResidueRank.residue`: the coefficient functional.
* `Cluster.ResidueRank.rank`: the rank of its pairing of block-symmetric polynomials.
* `Cluster.ResidueRank.linkWeight`, `Cluster.ResidueRank.geometricWeight`: the two edge weights.
* `Cluster.ResidueRank.graphRank`: the rank for the link weight.
* `Cluster.ResidueRank.reflect`: the piecewise linear reflection at a set of vertices.
* `Cluster.ResidueRank.geometricExponent`: the exponents that go with the geometric weight.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable (K : Type*) [CommRing K] {ι : Type*} [Fintype ι]

/-- The variables: `β k` of them at the vertex `k`. -/
abbrev Var (β : ι → ℕ) : Type _ :=
  Σ k, Fin (β k)

/-- The product of the differences of distinct variables at the same vertex. -/
def blockDiscriminant (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ k, ∏ a : Fin (β k), ∏ b ∈ Finset.univ.erase a, (X ⟨k, a⟩ - X ⟨k, b⟩)

/-- The polynomials symmetric in the variables at each vertex. -/
def blockSymmetric (β : ι → ℕ) : Subalgebra K (MvPolynomial (Var β) K) where
  carrier := {p | ∀ e : ∀ k, Equiv.Perm (Fin (β k)), rename (Equiv.sigmaCongrRight e) p = p}
  mul_mem' {p q} hp hq e := by rw [map_mul, hp e, hq e]
  add_mem' {p q} hp hq e := by rw [map_add, hp e, hq e]
  algebraMap_mem' r e := by simp

/-- The residue at zero with the weight `w` and the powers `x (k, a) ^ (-γ k)`: the coefficient of
`∏ x (k, a) ^ (γ k - 1)`, which is zero when one of these exponents is negative. -/
def residue (γ : ι → ℤ) (β : ι → ℕ) (w : MvPolynomial (Var β) K) :
    MvPolynomial (Var β) K →ₗ[K] K :=
  if ∀ v : Var β, 0 < γ v.1 then
    lcoeff K (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat) ∘ₗ
      LinearMap.mulLeft K (blockDiscriminant K β * w)
  else 0

/-- The pairing `(p, q) ↦ residue (p q)` of block-symmetric polynomials. -/
def pairing (γ : ι → ℤ) (β : ι → ℕ) (w : MvPolynomial (Var β) K) :
    blockSymmetric K β →ₗ[K] Module.Dual K (blockSymmetric K β) :=
  ((LinearMap.mul K (MvPolynomial (Var β) K)).compr₂ (residue K γ β w)).compl₁₂
    (blockSymmetric K β).val.toLinearMap (blockSymmetric K β).val.toLinearMap

/-- The rank of the residue pairing of block-symmetric polynomials. -/
def rank (γ : ι → ℤ) (β : ι → ℕ) (w : MvPolynomial (Var β) K) : ℕ :=
  Module.finrank K (LinearMap.range (pairing K γ β w))

/-- The product of the differences of the variables at the two ends of the edges. -/
def linkWeight (E : Finset (ι × ι)) (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ e ∈ E, ∏ a : Fin (β e.1), ∏ b : Fin (β e.2), (X ⟨e.1, a⟩ - X ⟨e.2, b⟩)

/-- The product over the edges of the geometric sums `∑ x ^ n y ^ (d - 1 - n)`, `n < d`, with `x`,
`y` at the source and the target and `d` the positive part of the exponent of the source. -/
def geometricWeight (γ : ι → ℤ) (E : Finset (ι × ι)) (β : ι → ℕ) : MvPolynomial (Var β) K :=
  ∏ e ∈ E, ∏ a : Fin (β e.1), ∏ b : Fin (β e.2), ∑ n ∈ Finset.range (γ e.1).toNat,
    X ⟨e.1, a⟩ ^ n * X ⟨e.2, b⟩ ^ ((γ e.1).toNat - 1 - n)

/-- The rank of the pairing with the link weight. -/
def graphRank (E : Finset (ι × ι)) (γ : ι → ℤ) (β : ι → ℕ) : ℕ :=
  rank K γ β (linkWeight K E β)

/-- The reflection at the targets `T`: at `k ∈ T` the sum of the positive parts at the sources of
the edges into `k`, less `γ k`. -/
def reflect [DecidableEq ι] (E : Finset (ι × ι)) (T : Finset ι) (γ : ι → ℤ) : ι → ℤ :=
  fun k => if k ∈ T then (∑ e ∈ E with e.2 = k, max (γ e.1) 0) - γ k else γ k

/-- The exponents that go with the geometric weight: at `k ∈ T` the sum over the edges into `k` of
the positive part at the source times its number of variables, less `γ k`. -/
def geometricExponent [DecidableEq ι] (E : Finset (ι × ι)) (T : Finset ι) (γ : ι → ℤ)
    (β : ι → ℕ) : ι → ℤ :=
  fun k => if k ∈ T then (∑ e ∈ E with e.2 = k, (β e.1 : ℤ) * max (γ e.1) 0) - γ k else γ k

end Cluster.ResidueRank

end
