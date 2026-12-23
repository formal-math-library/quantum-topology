import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Canon.Cluster.ExchangeMatrix

/-!
# Quantum seeds, quantum cluster algebras and quantum upper cluster algebras

Quantum seeds of skew-symmetric type in a skew field, after Berenstein–Zelevinsky and in the
notation of Muller: a triple of an exchange matrix, a compatibility matrix and a toric frame.
The ground ring is any commutative ring `k` with a chosen unit `v`, which plays the part of
`q ^ (1 / 2)`; Muller's case is `k = ℤ[q ^ (± 1 / 2)]`.
-/

namespace Cluster

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- A quantum seed of skew-symmetric type in the skew field `F`, over a commutative ring `k` with
a chosen unit `v` in the part of `q ^ (1 / 2)`. The indices are the elements of `ι`, the
exchangeable ones those of `ex`. The data are the exchange matrix `B` (rows `ι`, columns `ex`),
the compatibility matrix `Λ` and the toric frame `M`.

See more: muller-skein-cluster-marked-surfaces p.28
See more: karuo-korinman-semi-weight p.33
Convention: Muller's sign, `Λ * B = D * (inclusion)` with `D` positive, and `M α * M β = v ^ Λ(α, β) • M (α + β)` for `v = q ^ (1 / 2)`. -/
@[ext]
structure QuantumSeed (v : kˣ) (F : Type*) [DivisionRing F] [Algebra k F]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ex : Finset ι) where
  /-- The exchange matrix. -/
  B : Matrix ι ex ℤ
  /-- The compatibility matrix. -/
  Λ : Matrix ι ι ℤ
  /-- The toric frame, sending a lattice vector to its monomial. -/
  M : (ι → ℤ) → F
  /-- The principal part of `B`, its rows in `ex`, is skew-symmetric. -/
  principal_skew : ∀ i j : ex, B i j = -B j i
  /-- The compatibility matrix is skew-symmetric. -/
  Λ_skew : ∀ i j, Λ i j = -Λ j i
  /-- The compatibility condition. -/
  compatible : ∃ D : ι → ℤ, (∀ i, 0 < D i) ∧
    Λ * B = Matrix.diagonal D * Matrix.of fun (i : ι) (j : ex) => if i = j then (1 : ℤ) else 0
  /-- The monomials multiply by the rule of the quantum torus of `Λ`. -/
  M_mul : ∀ α β, M α * M β = (v ^ (α ⬝ᵥ Λ *ᵥ β)) • M (α + β)
  /-- The monomials are linearly independent over `k`. -/
  M_linearIndependent : LinearIndependent k M
  /-- Every element of `F` is a left fraction of elements of the span of the monomials. -/
  M_fractions : ∀ x : F, ∃ a ∈ Submodule.span k (Set.range M),
    ∃ b ∈ Submodule.span k (Set.range M), a ≠ 0 ∧ x = a⁻¹ * b

namespace QuantumSeed

/-- The monomials of a seed are not zero. -/
theorem M_ne_zero (S : QuantumSeed v F ex) (α : ι → ℤ) : S.M α ≠ 0 :=
  haveI : Nontrivial k := (algebraMap k F).domain_nontrivial
  S.M_linearIndependent.ne_zero α

/-- The span of the monomials of a seed contains `1`. -/
theorem one_mem_span (S : QuantumSeed v F ex) : (1 : F) ∈ Submodule.span k (Set.range S.M) := by
  have h := S.M_mul 0 0
  have h0 : S.M 0 = 1 := by
    have h' : S.M 0 * S.M 0 = S.M 0 := by simpa using h
    exact mul_left_cancel₀ (S.M_ne_zero 0) (h'.trans (mul_one _).symm)
  exact h0 ▸ Submodule.subset_span ⟨0, rfl⟩

/-- The span of the monomials of a seed is closed under multiplication. -/
theorem mul_mem_span (S : QuantumSeed v F ex) (x y : F)
    (hx : x ∈ Submodule.span k (Set.range S.M)) (hy : y ∈ Submodule.span k (Set.range S.M)) :
    x * y ∈ Submodule.span k (Set.range S.M) := by
  have key : Submodule.span k (Set.range S.M) * Submodule.span k (Set.range S.M) ≤
      Submodule.span k (Set.range S.M) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    change S.M α * S.M β ∈ _
    rw [S.M_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact key (Submodule.mul_mem_mul hx hy)

/-- The based quantum torus of a seed: the `k`-span of its monomials, a subalgebra of `F`. -/
def torus (S : QuantumSeed v F ex) : Subalgebra k F :=
  (Submodule.span k (Set.range S.M)).toSubalgebra S.one_mem_span S.mul_mem_span

/-- The matrix `E` of Berenstein and Zelevinsky for the mutation of the exchange matrix `B` at
the exchangeable index `i`: the identity matrix except in the column of `i`, which holds `-1` on
the diagonal and `max (B j i) 0` in every other row `j`. -/
def mutationE (B : Matrix ι ex ℤ) (i : ex) : Matrix ι ι ℤ :=
  Matrix.of fun j l =>
    if l = i then (if j = i then -1 else max (B j i) 0) else if j = l then 1 else 0

/-- The seed `S'` is the mutation of the seed `S` at the exchangeable index `i`: the exchange
matrix is mutated at `i`, the compatibility matrix becomes `Eᵀ * Λ * E` for the matrix `E` of
Berenstein and Zelevinsky, the monomials of vectors vanishing at `i` are unchanged, and the new
variable at `i` is given by the quantum exchange relation.

See more: muller-skein-cluster-marked-surfaces p.28
See more: karuo-korinman-semi-weight p.33
See more: berenstein-zelevinsky-quantum-cluster p.6
Convention: the rule `Λ' = Eᵀ * Λ * E` of Berenstein and Zelevinsky is part of the relation; it follows from the other three clauses when `v` is not a root of unity, and without it the mutation is not unique when `v` is one. -/
def IsMutation (i : ex) (S S' : QuantumSeed v F ex) : Prop :=
  S'.B = matrixMutation (fun j : ex => (j : ι)) S.B i ∧
  S'.Λ = (mutationE S.B i)ᵀ * S.Λ * mutationE S.B i ∧
  (∀ α : ι → ℤ, α i = 0 → S'.M α = S.M α) ∧
  S'.M (Pi.single (i : ι) 1) =
    S.M (fun j => max (S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j) +
      S.M (fun j => max (-S.B j i) 0 - (Pi.single (i : ι) 1 : ι → ℤ) j)

/-- The seed `S'` is the seed `S` with its indices reordered by a permutation `σ` that maps the
exchangeable indices to themselves: the exchange matrix, the compatibility matrix and the toric
frame of `S'` are those of `S` in the new order. -/
def IsReordering (σ : Equiv.Perm ι) (S S' : QuantumSeed v F ex) : Prop :=
  (∀ j, σ j ∈ ex ↔ j ∈ ex) ∧
  (∀ (j : ι) (l l' : ex), (l' : ι) = σ l → S'.B (σ j) l' = S.B j l) ∧
  (∀ i j, S'.Λ (σ i) (σ j) = S.Λ i j) ∧
  ∀ α : ι → ℤ, S'.M α = S.M (α ∘ σ)

/-- Two quantum seeds are mutation equivalent when a finite chain of mutations and reorderings
of the indices relates them.

When `v` is not a root of unity, as in Muller's paper, the relation is the one given by the source's
conditions on a mutation, as `Cluster.QuantumSeedSanity.mutationEquiv_iff_frameEquiv` shows. When
`v` is a root of unity, those conditions leave the compatibility matrix of the mutated seed open,
and for `v` of even order some signs of its toric frame too. Both are then the ones of `IsMutation`;
with other signs the Laurent phenomenon fails at `v = -1`.

See more: muller-skein-cluster-marked-surfaces p.29
Convention: the mutation is the one of Berenstein and Zelevinsky, which the source quotes for existence and uniqueness; when `v` is a root of unity, fewer seeds are equivalent than by the source's conditions alone, which leave `Λ` open there and, for even order, signs of `M` too. In full: for `v` of even order fewer seeds are equivalent than by the source's conditions alone, which leave signs open there. A reordering reorders `B` and `M`, and `Λ` with them; in the source `M` determines `Λ`. -/
def MutationEquiv (S S' : QuantumSeed v F ex) : Prop :=
  Relation.EqvGen (fun S₁ S₂ : QuantumSeed v F ex =>
    (∃ i : ex, IsMutation i S₁ S₂) ∨ ∃ σ : Equiv.Perm ι, IsReordering σ S₁ S₂) S S'

/-- The quantum cluster algebra of a seed: the `k`-subalgebra of `F` generated by the monomials
`M' α` of all mutation equivalent seeds, for `α` with non-negative entries at the exchangeable
indices.

See more: muller-skein-cluster-marked-surfaces p.29
See more: karuo-korinman-semi-weight p.34 -/
def clusterAlgebra (S : QuantumSeed v F ex) : Subalgebra k F :=
  Algebra.adjoin k {x | ∃ S' : QuantumSeed v F ex, MutationEquiv S S' ∧
    ∃ α : ι → ℤ, (∀ i ∈ ex, 0 ≤ α i) ∧ x = S'.M α}

/-- The quantum upper cluster algebra of a seed: the intersection of the based quantum tori of
all mutation equivalent seeds.

See more: muller-skein-cluster-marked-surfaces p.29
See more: karuo-korinman-semi-weight p.34 -/
def upperClusterAlgebra (S : QuantumSeed v F ex) : Subalgebra k F :=
  ⨅ S' : {S' : QuantumSeed v F ex // MutationEquiv S S'}, S'.1.torus

end QuantumSeed

end Cluster
