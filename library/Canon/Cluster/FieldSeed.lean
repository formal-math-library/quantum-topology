import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Seeds in a field of rational functions

The seeds of Berenstein and Zelevinsky's account of cluster algebras of geometric type: a free
generating family of a field of rational functions over `ℚ` together with a rectangular integer
matrix whose principal part is skew-symmetrizable, the whole taken up to a relabelling of the
indices.

## Main definitions

* `Cluster.SkewSymmetrizableSeed.IsLabelling`: the condition on a family `x`, a set `ex` of
  labels and a matrix `B` to make a seed.
* `Cluster.SkewSymmetrizableSeed.IsRelabelling`: one such triple is the other with its labels
  permuted.
* `Cluster.SkewSymmetrizableSeed`: the seeds, that is, the triples up to relabelling.
-/

namespace Cluster

namespace SkewSymmetrizableSeed

variable {F : Type*} {m : ℕ}

/-- The triple `(x', ex', B')` is the triple `(x, ex, B)` relabelled by the permutation `σ`: the
element of label `i` gets the label `σ i`, in the family, in the set of exchangeable labels, and
in the rows and the columns of the matrix. -/
def IsRelabelling (σ : Equiv.Perm (Fin m)) (x : Fin m → F) (ex : Finset (Fin m))
    (B : Matrix (Fin m) ex ℤ) (x' : Fin m → F) (ex' : Finset (Fin m))
    (B' : Matrix (Fin m) ex' ℤ) : Prop :=
  (∀ i, x' (σ i) = x i) ∧ (∀ j, σ j ∈ ex' ↔ j ∈ ex) ∧
    ∀ (i : Fin m) (j : ex) (j' : ex'), (j' : Fin m) = σ j → B' (σ i) j' = B i j

variable [Field F] [Algebra ℚ F]

/-- The condition on a family `x` of `m` elements of `F`, a set `ex` of labels and an integer
matrix `B` with rows labelled by `Fin m` and columns by `ex`, to make a seed with `n` exchangeable
labels: `x` is a transcendence basis of `F` over `ℚ` and generates `F` as a field, `ex` has `n`
elements, and for some diagonal matrix `D` with positive integer diagonal entries the product of
`D` with the rows of `B` labelled by `ex` is skew-symmetric. -/
def IsLabelling (n : ℕ) (x : Fin m → F) (ex : Finset (Fin m)) (B : Matrix (Fin m) ex ℤ) : Prop :=
  IsTranscendenceBasis ℚ x ∧ IntermediateField.adjoin ℚ (Set.range x) = ⊤ ∧ ex.card = n ∧
    ∃ d : ex → ℤ, (∀ i, 0 < d i) ∧
      (Matrix.diagonal d * B.submatrix (fun i : ex => (i : Fin m)) id).transpose =
        -(Matrix.diagonal d * B.submatrix (fun i : ex => (i : Fin m)) id)

end SkewSymmetrizableSeed

variable (F : Type*) [Field F] [Algebra ℚ F]

/-- The seeds in the field `F` with `m` labels, `n` of them exchangeable. A seed is given by a
family `x` of `m` elements of `F` that is a transcendence basis of `F` over `ℚ` and generates
`F` as a field, and an integer matrix `B` with rows labelled by `1, …, m`, here `Fin m`, and
columns labelled by a set `ex` of `n` of these labels, such that the square matrix made of the
rows of `B` with a label in `ex` is skew-symmetrizable: its product on the left with some diagonal
matrix with positive integer diagonal entries is skew-symmetric. Two such pairs give the same
seed when a permutation of the labels, applied to the family and to the row and column labels of
the matrix, carries one to the other.

See more: berenstein-zelevinsky-quantum-cluster p.3
See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: the symmetrizer has integer entries; stated for every field extension `F` of `ℚ` and all natural numbers `m` and `n`, zero included, where a seed exists only when `F` is isomorphic to the field of rational functions over `ℚ` in `m` indeterminates and `n ≤ m`. -/
def SkewSymmetrizableSeed (m n : ℕ) : Type _ :=
  Quot fun p q : {p : (Fin m → F) × (Σ ex : Finset (Fin m), Matrix (Fin m) ex ℤ) //
      SkewSymmetrizableSeed.IsLabelling n p.1 p.2.1 p.2.2} =>
    ∃ σ, SkewSymmetrizableSeed.IsRelabelling σ p.1.1 p.1.2.1 p.1.2.2 q.1.1 q.1.2.1 q.1.2.2

variable {F} in
/-- The seed given by a family `x`, a set `ex` of labels and a matrix `B` that make a seed. -/
def SkewSymmetrizableSeed.mk {m n : ℕ} (x : Fin m → F) (ex : Finset (Fin m))
    (B : Matrix (Fin m) ex ℤ) (h : SkewSymmetrizableSeed.IsLabelling n x ex B) :
    SkewSymmetrizableSeed F m n :=
  Quot.mk _ ⟨(x, ⟨ex, B⟩), h⟩

end Cluster
