import Canon.Cluster.ToricSeedAlgebra.Statements
import Canon.Lemmas.Cluster.ToricSeedUpperBoundMutation

/-!
# Proof of the quantum Laurent phenomenon

The quantum Laurent phenomenon of Berenstein and Zelevinsky, deduced from the invariance of the
upper bound under mutation.

## Main results

* `Cluster.ToricSeed.quantum_laurent_phenomenon_proved`: the quantum Laurent phenomenon.
-/

namespace Cluster

open Skein

namespace ToricSeed

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The quantum Laurent phenomenon of Berenstein and Zelevinsky.

Route: the source derives it (Corollary 5.2) from the invariance of the upper bound under
mutation (Theorem 5.1), `Cluster.ToricSeed.Labelling.upperBound_mutate`, and from its Propositions
4.9 and 4.10, by which clusters lie in the upper bound: here
`Cluster.ToricSeed.Labelling.M_mem_adjoin_mutate` and `Cluster.ToricSeed.Labelling.mutate_mutate`.
Theorem 5.1 rests on Proposition 5.7, `Cluster.QuantumSeed.mem_pairAlgebra`, and on Lemma 5.8,
`Cluster.QuantumSeed.exch_mutate_mem_torus_mutate`. The analogues of Lemmas 5.5 and 5.6 in the
proof of Proposition 5.7 are `Cluster.QuantumSeed.mem_sup_of_mem_torus_of_mem_torus_mutate` and
`Cluster.QuantumSeed.exists_eq_mul_exch_pow`. Departures: the columns of the exchange matrix are
treated as quantum seeds with one exchangeable index and a common toric frame; Lemma 5.4 is not
needed, as the upper bound stays an intersection of quantum tori; a grading takes the place of
relatively prime elements of the centre (Propositions 3.3 and 11.2) in
`Cluster.QuantumSeed.mem_pairAlgebra_of_mul_eq_mul`. -/
theorem quantum_laurent_phenomenon_proved (s t : ToricSeed ω ι) (ht : MutationEquiv s t) :
    clusterAlgebra s ≤ upperBound t ∧ clusterAlgebra s ≤ basedTorus t ∧
      ∀ u : ToricSeed ω ι, MutationEquiv s u → ∀ x ∈ cluster u, x ∈ basedTorus t := by
  have hle : upperBound s ≤ basedTorus t := by
    rw [← ht.upperBound_eq]
    induction t using Quot.ind with
    | mk S => exact upperBound_le_frameTorus S
  exact ⟨(clusterAlgebra_le_upperBound s).trans ht.upperBound_eq.ge,
    (clusterAlgebra_le_upperBound s).trans hle,
    fun u hu x hx => hle (hu.upperBound_eq ▸ mem_upperBound_of_mem_cluster hx)⟩

end ToricSeed

end Cluster
