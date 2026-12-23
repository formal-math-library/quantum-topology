import Canon.Cluster.ToricSeedAlgebra
import Canon.Lemmas.Cluster.ToricSeedClass

/-!
# The quantum cluster algebra belongs to the class

A mutation of a quantum seed of Berenstein and Zelevinsky replaces one element of the cluster by
the sum of two monomials and keeps the coefficients.  Hence the quantum cluster algebra depends
only on the mutation equivalence class.

## Main results

* `Cluster.ToricSeed.Labelling.cluster_mutate`: the cluster of a mutated quantum seed.
* `Cluster.ToricSeed.MutationEquiv.clusterAlgebra_eq`: mutation equivalent quantum seeds have the
  same quantum cluster algebra.
-/

namespace Cluster.ToricSeed

open Skein

variable {L : Type*} [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- A mutation in the direction `k` replaces the element `X_k` of the cluster by the sum of the
two monomials of the quantum exchange relation. -/
theorem Labelling.cluster_mutate (S : Labelling ω ι) (k : S.ex) :
    cluster (S.mutate k).toSeed =
      insert (S.M (fun i => max 0 (S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i) +
        S.M fun i => max 0 (-S.B i k) - (Pi.single (k : ι) 1 : ι → ℤ) i)
        (cluster S.toSeed \ {S.var k}) := by
  have h : insert (k : ι) (S.ex \ {(k : ι)} : Set ι) = S.ex := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Finset.mem_coe.2 k.2)]
  change (S.mutate k).var '' (S.ex : Set ι) = insert _ (S.var '' (S.ex : Set ι) \ {S.var k})
  rw [← S.mutate_M_single, ← Set.image_singleton, ← Set.image_sdiff S.var_injective]
  conv_lhs => rw [← h, Set.image_insert_eq]
  exact congrArg _ (Set.image_congr fun j hj => S.var_mutate_of_ne k j hj.2)

private theorem IsMutation.exists_mutate {s s' : ToricSeed ω ι} (h : IsMutation s s') :
    ∃ (S : Labelling ω ι) (k : S.ex), S.toSeed = s ∧ (S.mutate k).toSeed = s' := by
  obtain ⟨S, S', k, hS, hS', hk⟩ := h
  exact ⟨S, k, hS, by rw [← Labelling.eq_mutate_of_val_eq hk, hS']⟩

/-- Mutation equivalence is symmetric. -/
theorem MutationEquiv.symm {s s' : ToricSeed ω ι} (h : MutationEquiv s s') :
    MutationEquiv s' s :=
  have : Std.Symm (IsMutation (ω := ω) (ι := ι)) := ⟨fun _ _ h => by
    obtain ⟨S, k, rfl, rfl⟩ := h.exists_mutate
    exact ⟨S.mutate k, S, k, rfl, rfl, congrArg Subtype.val (S.mutate_mutate k).symm⟩⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

/-- Mutation equivalent quantum seeds have the same coefficients. -/
theorem MutationEquiv.coefficients_eq {s s' : ToricSeed ω ι} (h : MutationEquiv s s') :
    coefficients s = coefficients s' :=
  (coefficients_eq_of_reflTransGen (fun _ _ h => h.exists_mutate) h).symm

/-- **The quantum cluster algebra belongs to the class**: mutation equivalent quantum seeds have the
same one. -/
theorem MutationEquiv.clusterAlgebra_eq {s s' : ToricSeed ω ι} (h : MutationEquiv s s') :
    clusterAlgebra s = clusterAlgebra s' := by
  have e (t : ToricSeed ω ι) : MutationEquiv s t ↔ MutationEquiv s' t :=
    ⟨h.symm.trans, h.trans⟩
  simp only [clusterAlgebra, e, h.coefficients_eq]

end Cluster.ToricSeed
