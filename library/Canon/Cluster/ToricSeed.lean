import Canon.Cluster.ToricFrame
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Mul

/-!
# Quantum seeds as pairs of a toric frame and an exchange matrix

The quantum seeds of Berenstein and Zelevinsky in the skew field of fractions of the based
quantum torus of a lattice with a skew-symmetric form over `ℤ[q ^ (± 1 / 2)]`: a toric frame
together with a rectangular integer matrix that is compatible with the form of the frame, the
pair being taken up to a relabelling of the indices.

## Main definitions

* `Cluster.ToricSeed.qHalf`: the formal variable `q ^ (1 / 2)`, a unit of the ground ring.
* `Cluster.ToricSeed.Labelling ω ι`: the pairs of a toric frame and an exchange matrix with
  the indices `ι`, compatible with each other, with their parts `M`, `ex` and `B`.
* `Cluster.ToricSeed.Labelling.IsRelabelling σ S S'`: the pair `S'` is the pair `S` with its
  indices permuted by `σ`.
* `Cluster.ToricSeed ω ι`: the quantum seeds, that is, the pairs up to relabelling.
* `Cluster.ToricSeed.Labelling.frameMatrix`, `Cluster.ToricSeed.Labelling.d`: the matrix of the
  form of the toric frame of a pair and the positive integers of its compatibility.
-/

namespace Cluster

open Skein Matrix

/-- The variable of the ring `ℤ[q ^ (± 1 / 2)]` of Laurent polynomials in one variable over the
integers, as a unit of that ring; it stands for `q ^ (1 / 2)`.

See more: berenstein-zelevinsky-quantum-cluster p.8 -/
noncomputable def ToricSeed.qHalf : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  inv_val := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]

/-- The integer matrix `Λ'` is the matrix of the form `Λ_M` of the map `M`: it is
skew-symmetric and `M c * M d = q ^ Λ'(c, d) • (M d * M c)` for all integer vectors `c` and
`d`, where `Λ'(c, d)` is the value of the bilinear form with matrix `Λ'` and `q` is the square
of `q ^ (1 / 2)`. -/
def ToricSeed.IsFrameMatrix
    (M : (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω)
    (Λ' : Matrix ι ι ℤ) : Prop :=
  (∀ i j, Λ' i j = -Λ' j i) ∧
    ∀ c d, M c * M d = ToricSeed.qHalf ^ (2 * (c ⬝ᵥ Λ' *ᵥ d)) • (M d * M c)

variable [DecidableEq ι]

/-- The pairs `(M, B)` of a toric frame `M` with the indices `ι` in the skew field of fractions
of the quantum torus of the lattice `L` with the form `ω` over `ℤ[q ^ (± 1 / 2)]`, and of an
integer matrix `B` with rows labelled by `ι` and columns labelled by a subset `ex` of `ι`, such
that `ω` is skew-symmetric and the form of `M` is compatible with `B`: for the matrix `Λ_M` of
the form of `M`, the product `Bᵀ * Λ_M` has a positive entry in column `j` of each row `j` and
zero entries elsewhere. A pair is stored as the map `M` together with the subset `ex` and the
matrix `B`. -/
def ToricSeed.Labelling (ω : L →+ L →+ ℤ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  { p : ((ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω) ×
      (Σ ex : Finset ι, Matrix ι ex ℤ) //
    (∀ a b, ω a b = -ω b a) ∧ IsToricFrame ToricSeed.qHalf ω p.1 ∧
      ∃ Λ' : Matrix ι ι ℤ, ToricSeed.IsFrameMatrix p.1 Λ' ∧
        ∃ d : p.2.1 → ℤ, (∀ j, 0 < d j) ∧
          ∀ (j : p.2.1) (i : ι), (p.2.2ᵀ * Λ') j i = if i = j then d j else 0 }

/-- The toric frame of a pair. -/
def ToricSeed.Labelling.M (S : ToricSeed.Labelling ω ι) :
    (ι → ℤ) → QuantumTorus.FractionField (LaurentPolynomial ℤ) ToricSeed.qHalf ω :=
  S.1.1

/-- The exchangeable indices of a pair, which label the columns of its exchange matrix. -/
def ToricSeed.Labelling.ex (S : ToricSeed.Labelling ω ι) : Finset ι :=
  S.1.2.1

/-- The exchange matrix of a pair. -/
def ToricSeed.Labelling.B (S : ToricSeed.Labelling ω ι) : Matrix ι S.ex ℤ :=
  S.1.2.2

/-- The pair `S'` is the pair `S` relabelled by the permutation `σ` of the indices: the basis
vector of the index `i` gets the index `σ i`, in the toric frame, in the set of exchangeable
indices and in the rows and the columns of the exchange matrix. -/
def ToricSeed.Labelling.IsRelabelling (σ : Equiv.Perm ι) (S S' : ToricSeed.Labelling ω ι) :
    Prop :=
  (∀ c : ι → ℤ, S'.M c = S.M fun i => c (σ i)) ∧ (∀ j, σ j ∈ S'.ex ↔ j ∈ S.ex) ∧
    ∀ (i : ι) (j : S.ex) (j' : S'.ex), (j' : ι) = σ j → S'.B (σ i) j' = S.B i j

/-- The quantum seeds with the indices `ι` in the skew field of fractions `F` of the quantum
torus of a lattice `L` with a skew-symmetric form `ω` over `ℤ[q ^ (± 1 / 2)]`. A quantum seed
is given by a pair `(M, B)`: a toric frame `M` in `F`, and an integer matrix `B` with rows
labelled by `ι` and columns labelled by a subset `ex` of `ι`, such that the matrix `Λ_M` of the
form of `M`, for which `M c * M d = q ^ Λ_M(c, d) • (M d * M c)`, makes a compatible pair with
`B`: the product `Bᵀ * Λ_M` has a positive entry in column `j` of each row `j` and zero entries
elsewhere. Two such pairs give the same quantum seed when a permutation of the indices, applied
to the basis vectors, to the subset `ex` and to the rows and columns of `B`, carries one to the
other.

See more: berenstein-zelevinsky-quantum-cluster p.10
See more: berenstein-zelevinsky-quantum-cluster p.11
See more: berenstein-zelevinsky-quantum-cluster p.9
See more: berenstein-zelevinsky-quantum-cluster p.10
Convention: the ground ring `ℤ[q ^ (± 1 / 2)]` is the ring of Laurent polynomials over the integers, its variable standing for `q ^ (1 / 2)`; the indices form any finite type `ι` in place of the numbers from `1` to `m`; stated for every lattice `L`, where a seed exists only when `ω` is skew-symmetric and `L` is free of rank the number of indices. -/
def ToricSeed (ω : L →+ L →+ ℤ) (ι : Type*) [Fintype ι] [DecidableEq ι] : Type _ :=
  Quot fun S S' : ToricSeed.Labelling ω ι => ∃ σ, S.IsRelabelling σ S'

/-- The quantum seed given by a pair of a toric frame and an exchange matrix. -/
def ToricSeed.Labelling.toSeed (S : ToricSeed.Labelling ω ι) : ToricSeed ω ι :=
  Quot.mk _ S

/-- The matrix `Λ_M` of the form of the toric frame of a pair. -/
noncomputable def ToricSeed.Labelling.frameMatrix (S : ToricSeed.Labelling ω ι) : Matrix ι ι ℤ :=
  S.2.2.2.choose

/-- The positive integers `d j` of the compatibility of a pair: the entry in row `j` and
column `j` of `Bᵀ * Λ_M`, for the exchangeable indices `j`. -/
noncomputable def ToricSeed.Labelling.d (S : ToricSeed.Labelling ω ι) (j : S.ex) : ℤ :=
  (S.Bᵀ * S.frameMatrix) j j

end Cluster
