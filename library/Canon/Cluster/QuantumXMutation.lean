/-
The quantum mutation of cluster X-coordinates (Fock and Goncharov).
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Skein.QuantumTorus.FractionField
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Quantum mutation of cluster X-coordinates

A seed of a cluster ensemble is a lattice `Λ` with a skew-symmetric form, a basis `e i` of `Λ`
and positive integers `d i`, the multipliers; its exchange matrix is
`ε i j = (e i, e j) * d j`.  The quantum torus of the seed is the quantum torus of the lattice
with its form; the images `X i` of the basis vectors in its skew field of fractions are the
cluster coordinates, and `X i * X j = q ^ (2 * (e i, e j)) • (X j * X i)`.  The mutation of the
seed in a direction `k` comes with an isomorphism from the skew field of fractions of the
quantum torus of the mutated seed onto that of the given one, the quantum mutation.  Fock and
Goncharov define it through the quantum dilogarithm of parameter `q_k = q ^ (1 / d k)` and
compute it on the cluster coordinates; the resulting formula is taken here as the defining
property.

## Main definitions

* `Cluster.IsSeedCoordinates q d ε X`: the family `X` consists of the cluster coordinates of a
  seed with exchange matrix `ε` and multipliers `d`, in the skew field of fractions of its
  quantum torus.
* `Cluster.IsQuantumXMutation N t d ε k qk X X' μ`: the isomorphism `μ` is the quantum mutation
  in the direction `k`, from the skew field of the cluster coordinates `X'` of the mutated seed
  onto that of the cluster coordinates `X` of the seed, for the parameter `q = t ^ N`.

The form of a seed takes rational values.  A seed is therefore given here by a positive integer
`N` that makes `N` times the form integral and by the unit `t`, the `N`-th root of `q`: the
quantum torus of the integer form `ω = N (·, ·)` with the parameter `t` is that of the form
`(·, ·)` with the parameter `q`, as `t ^ ω u v = q ^ (u, v)`.  For an integral form `N = 1`.
-/

namespace Cluster

open Skein.QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- The family `X`, in the skew field of fractions of the quantum torus of the lattice `Λ` with
the form `ω`, consists of the cluster coordinates of a seed with this lattice and form, with
exchange matrix `ε` and multipliers `d`: the index set is finite and there is a basis `b` of the
lattice with `ω (b i) (b j) * d j = ε i j` such that `X i` is the image of the generator
`e (b i)` of the quantum torus. -/
def IsSeedCoordinates (q : Rˣ) (d : ι → ℕ) (ε : Matrix ι ι ℤ) (X : ι → FractionField R q ω) :
    Prop :=
  Finite ι ∧ ∃ b : Module.Basis ι ℤ Λ, (∀ i j, ω (b i) (b j) * d j = ε i j) ∧
    ∀ i, X i = toFractionField q ω (e q ω (b i))

/-- The isomorphism `μ` of skew fields is the *quantum mutation* of cluster X-coordinates in the
direction `k`, for a seed with exchange matrix `ε` and multipliers `d`.  The seed is a lattice
`Λ` with a skew-symmetric rational form `(·, ·)` and a basis `b`, with
`ε i j = (b i, b j) * d j`; it is given by a positive integer `N` such that `ω = N (·, ·)` is
integral, so `ω (b i) (b j) * d j = N * ε i j`, and by the unit `t`, which is `q ^ (1 / N)`.  The
setting is that of seeds without frozen vectors, so `ε` is an integer matrix; vectors on which one
does not mutate are allowed as long as their entries are integers, and the multipliers need not
be coprime.  Its quantum torus is that of `ω` with the parameter `t`, and `X i` are its cluster
coordinates, the images of the basis vectors in the skew field of fractions; they satisfy
`X i * X j = q ^ (2 (b i, b j)) • (X j * X i)`.  Likewise the mutated seed, whose exchange matrix
is the mutation of `ε` in the direction `k`, is given by its lattice `Λ'` with the form
`ω' = N (·, ·)'`, and `X' i` are its cluster coordinates.  The unit `qk` is the parameter
`q_k = q ^ (1 / d k)`, a root of `q` compatible with `t`: whenever `a / d k = b / N`, both
`qk ^ a` and `t ^ b` stand for this power of `q` and are equal; in particular `qk ^ d k = t ^ N`,
and `qk = t ^ (N / d k)` if `d k` divides `N`.  The isomorphism, from the skew field of
fractions of the quantum torus of the mutated seed onto that of the seed, sends `X' k` to
`(X k)⁻¹` and, for every `i ≠ k`, it sends `X' i` to
`X i * ((1 + q_k X k) (1 + q_k ^ 3 X k) ⋯ (1 + q_k ^ (2 |ε i k| - 1) X k))` if `ε i k ≤ 0`, and
to `X i * ((1 + q_k (X k)⁻¹) (1 + q_k ^ 3 (X k)⁻¹) ⋯ (1 + q_k ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹` if
`ε i k ≥ 0`.  For `q = 1` and `q_k = 1` these are the mutation formulas of cluster
X-coordinates.

See more: fock-goncharov-cluster-ensembles p.35 ; fock-goncharov-cluster-ensembles p.34 ; fock-goncharov-quantum-dilogarithm p.12
Convention: setting: seeds without frozen vectors (dilogarithm paper p.12), so ε is integral everywhere; gcd(d) = 1 is not asked; the ℚ-valued form is ω/N and q = t^N for a unit t of a commutative domain; qk is q^(1/d_k), compatible with t; given on cluster coordinates (Lemma 3.5). -/
def IsQuantumXMutation [DecidableEq ι] (N : ℕ) (t : Rˣ) (d : ι → ℕ) (ε : Matrix ι ι ℤ) (k : ι)
    (qk : Rˣ) (X : ι → FractionField R t ω) (X' : ι → FractionField R t ω')
    (μ : FractionField R t ω' ≃ₐ[R] FractionField R t ω) : Prop :=
  0 < N ∧ (∀ i, 0 < d i) ∧ (∀ a b : ℕ, a * N = b * d k → qk ^ a = t ^ b) ∧
    (∀ i j, ε i j * d i = -(ε j i * d j)) ∧
  IsSeedCoordinates t d (N • ε) X ∧ IsSeedCoordinates t d (N • matrixMutation id ε k) X' ∧
  μ (X' k) = (X k)⁻¹ ∧ ∀ i : ι, i ≠ k →
    (ε i k ≤ 0 → μ (X' i) = X i *
      ((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (qk : R) ^ (2 * a + 1) • X k).prod) ∧
    (0 ≤ ε i k → μ (X' i) = X i *
      (((List.range (ε i k).natAbs).map fun a : ℕ =>
        1 + (qk : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹)

end Cluster
