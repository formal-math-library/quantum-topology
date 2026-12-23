import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Automorphisms of a feed

A feed in the sense of Fock and Goncharov is a triple `(I, ε, d)` of a finite set `I`, an integer
matrix `ε` indexed by `I` and positive integers `d i` such that the matrix `ε i j / d j` is
skew-symmetric.  An automorphism of the feed is a permutation of `I` that preserves the matrix
and the integers.

## Main definitions

* `Cluster.IsFeedAutomorphism ε d σ`: the permutation `σ` preserves `ε` and `d`.
-/

namespace Cluster

/-- A permutation `σ` of the index set `I` is an automorphism of the feed `(I, ε, d)` when it
preserves the matrix `ε` and the integers `d`: `ε (σ i) (σ j) = ε i j` and `d (σ i) = d i` for
all `i` and `j`.

Convention: the source's feed has `I` finite, the `d i` positive and the matrix `ε i j / d j` skew-symmetric; the two conditions on `σ` do not use these hypotheses, which are dropped.

See more: fock-goncharov-quantum-dilogarithm p.12; fock-goncharov-quantum-dilogarithm p.12 -/
def IsFeedAutomorphism {I : Type*} (ε : Matrix I I ℤ) (d : I → ℤ) (σ : Equiv.Perm I) : Prop :=
  (∀ i j, ε (σ i) (σ j) = ε i j) ∧ ∀ i, d (σ i) = d i

end Cluster
