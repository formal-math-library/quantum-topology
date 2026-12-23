import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.FieldSeed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation

/-!
# Mutation equivalence of seeds in a field of rational functions

The mutations of the seeds of Berenstein and Zelevinsky's account of cluster algebras of geometric
type, and the relation that they generate on the seeds of a field.

## Main definitions

* `Cluster.SkewSymmetrizableSeed.IsMutationAt`: one labelled triple is the mutation of another
  in the direction of an exchangeable label.
* `Cluster.SkewSymmetrizableSeed.IsMutation`: one seed is a mutation of another.
* `Cluster.SkewSymmetrizableSeed.MutationEquivalent`: a finite chain of mutations leads from one
  seed to the other.
-/

namespace Cluster

namespace SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ}

/-- The triple `(x', ex, B')` is the mutation in the direction of the exchangeable label `k` of
the triple `(x, ex, B)`: the two families agree at every label other than `k`, the element
`x' k` is fixed by the exchange relation, in which `x k * x' k` is the sum of two monomials in
the family `x`, the first with the positive entries of the column `k` of `B` as exponents and the
second with the absolute values of its negative entries, and `B'` is the matrix mutation of `B`
at `k`. -/
def IsMutationAt {ex : Finset (Fin m)} (k : ex) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ)
    (x' : Fin m → F) (B' : Matrix (Fin m) ex ℤ) : Prop :=
  (∀ i, i ≠ (k : Fin m) → x' i = x i) ∧
    x k * x' k = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat ∧
    B' = matrixMutation (fun j : ex => (j : Fin m)) B k

variable [Algebra ℚ F] {n : ℕ}

/-- The seed `S'` is a mutation of the seed `S`: some family, set of exchangeable labels and
matrix that give `S` have, in the direction of one of these labels, a mutation that gives `S'`. -/
def IsMutation (S S' : SkewSymmetrizableSeed F m n) : Prop :=
  ∃ (x x' : Fin m → F) (ex : Finset (Fin m)) (B B' : Matrix (Fin m) ex ℤ)
    (h : IsLabelling n x ex B) (h' : IsLabelling n x' ex B') (k : ex),
    IsMutationAt k x B x' B' ∧ S = mk x ex B h ∧ S' = mk x' ex B' h'

/-- The seeds `S` and `S'` of the field `F` are *mutation equivalent*: there is a finite sequence
of seeds from `S` to `S'` in which each seed is a mutation of the one before it, in the direction
of one of its exchangeable labels. The sequence may consist of `S` alone, when `S' = S`. Seeds
are taken up to relabelling, so the labels need not be kept along the sequence.

See more: berenstein-zelevinsky-quantum-cluster p.4
See more: berenstein-zelevinsky-quantum-cluster p.5
See more: berenstein-zelevinsky-quantum-cluster p.3
Convention: stated for every field extension `F` of `ℚ` and all natural numbers `m` and `n`, zero included; seeds exist only when `F` is isomorphic to the field of rational functions over `ℚ` in `m` indeterminates and `n ≤ m`. -/
def MutationEquivalent (S S' : SkewSymmetrizableSeed F m n) : Prop :=
  Relation.ReflTransGen IsMutation S S'

end SkewSymmetrizableSeed

end Cluster
