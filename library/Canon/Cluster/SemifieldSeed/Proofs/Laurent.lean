import Canon.Cluster.SemifieldSeed.Statements
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.LaurentPhenomenon.Semifield

/-!
# The Laurent phenomenon for cluster algebras with coefficients in a semifield
-/

namespace Cluster

open ClusterAlgebra

universe u v

open SemifieldSeed in
/-- **The Laurent phenomenon.** Every cluster variable is a Laurent polynomial, with coefficients in
`ℤP`, in the cluster of every seed.

Route: the source deduces the theorem from its Theorem 3.2 on caterpillar trees. The induction of
its proof, on the length of the mutation sequence, is `Cluster.LaurentPhenomenon.Path.mem_range`,
for binomial exchange relations only; Lemma 3.3 is
`Cluster.LaurentPhenomenon.Seed.exists_coprime_of_three_steps`. Departure: where that lemma takes
indeterminate coefficients and greatest common divisors in a unique factorisation domain, here one
frozen variable is adjoined for every label (`Cluster.SemifieldSeed.mem_laurentRing_of_reachable`)
and coprimality is read on top components for a grading
(`AddMonoidAlgebra.dvd_of_dvd_mul_of_homog_of_topUnit`). -/
theorem clusterVariables_subset_laurentRing_proved {P : Type u} [CoefficientSemifield P]
    {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ S : SemifieldSeed P F (Fin n)) (hS : S₀.Reachable S) :
    S₀.clusterVariables ⊆ (S.laurentRing : Set F) := by
  rintro z hz
  simp only [clusterVariables, Set.mem_iUnion, Set.mem_range] at hz
  obtain ⟨T, hT, i, rfl⟩ := hz
  exact mem_laurentRing_of_reachable (hS.symm.trans hT) i

end Cluster
