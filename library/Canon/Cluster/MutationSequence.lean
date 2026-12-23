/-
Quantum seeds related by a finite sequence of mutations.
-/
import Canon.Cluster.QuantumSeed

/-!
# Mutation equivalence of quantum seeds by sequences of mutations

A quantum seed in a skew field `F` can be mutated at each exchangeable index, and the mutation
is again a quantum seed in `F`.

## Main definitions

* `Cluster.QuantumSeed.MutationSequenceEquiv S S'`: a finite sequence of mutations at
  exchangeable indices carries the seed `S` to the seed `S'`.

`Cluster.QuantumSeed.MutationEquiv` is the coarser relation that also allows the indices to be
reordered; `Sanity.lean` compares the two, and proves that the relation defined here is an
equivalence relation.
-/

namespace Cluster

namespace QuantumSeed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The quantum seeds `S` and `S'` in the skew field `F` are *mutation equivalent*: there is a
finite sequence of seeds from `S` to `S'` in which each seed is the mutation of the one before
it at some exchangeable index. The sequence may consist of `S` alone, when `S' = S`.

See more: berenstein-zelevinsky-quantum-cluster p.12
See more: muller-skein-cluster-marked-surfaces p.29
Convention: the seeds keep the numbering of their indices along the sequence; the relation `Cluster.QuantumSeed.MutationEquiv` allows a reordering of the indices as well. -/
def MutationSequenceEquiv (S S' : QuantumSeed v F ex) : Prop :=
  Relation.ReflTransGen (fun S₁ S₂ : QuantumSeed v F ex => ∃ i : ex, IsMutation i S₁ S₂) S S'

end QuantumSeed

end Cluster
