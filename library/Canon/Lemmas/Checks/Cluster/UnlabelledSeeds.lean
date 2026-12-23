/-
The cluster variables of a set of seeds without labels.
-/
import Canon.Lemmas.Checks.Cluster.IndexedSeeds

/-!
# Cluster variables of a set of unlabelled seeds

Fomin and Zelevinsky (*Cluster algebras II*, Section 1.2) define the cluster variables for a set of
seeds without labels that has all mutations of its members and in which any two members are joined
by a sequence of mutations.  These are the cluster variables
`Cluster.SemifieldSeed.clusterVariables` of any labelled seed whose seed without labels is in the
set, and every labelled seed has such a set.

## Main results

* `Checks.ClusterSeeds.isMutationClass_iff`: the set of seeds of a labelled seed.
* `Checks.ClusterSeeds.iUnion_x_eq_clusterVariables`: the two sets of cluster variables agree.
-/

open Cluster ClusterAlgebra SemifieldSeed

namespace Checks.ClusterSeeds

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sets of seeds that define a cluster algebra: they have all mutations of their members, and
any two members are joined by a sequence of mutations. -/
structure IsMutationClass (A : Set (IndexedSeed P F)) : Prop where
  exists_isMutation : ∀ S ∈ A, ∀ z, ∃ T ∈ A, IsMutation S z T
  reflTransGen : ∀ S ∈ A, ∀ T ∈ A,
    Relation.ReflTransGen (fun U V : IndexedSeed P F => ∃ z, IsMutation U z V) S T

/-- The set that defines a cluster algebra and has the seed of the labelled seed `S` consists of
the seeds of the labelled seeds reachable from `S`. -/
theorem isMutationClass_iff {A : Set (IndexedSeed P F)} (S : SemifieldSeed P F ι)
    (hS : ofLabelled S ∈ A) :
    IsMutationClass A ↔ A = {T | ∃ S', S.Reachable S' ∧ ofLabelled S' = T} := by
  constructor
  · refine fun hA => Set.Subset.antisymm (fun T hT => (eqvGen_isMutation_iff S T).1
      (Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ (hA.reflTransGen _ hS _ hT))) ?_
    rintro _ ⟨S', h, rfl⟩
    induction h with
    | refl => exact hS
    | tail _ h ih =>
      obtain ⟨k, rfl⟩ := h
      obtain ⟨T, hT, hm⟩ := hA.exists_isMutation _ ih (place _ k)
      rwa [← (isMutation_ofLabelled_iff _ k).1 hm]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rintro _ ⟨S', h, rfl⟩ z
      obtain ⟨k, rfl⟩ := (place S').surjective z
      exact ⟨_, ⟨S'.mutate k, h.tail ⟨k, rfl⟩, rfl⟩, (isMutation_ofLabelled_iff S' k).2 rfl⟩
    · rintro _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩
      refine (h₁.symm.trans h₂).lift ofLabelled ?_
      rintro U _ ⟨k, rfl⟩
      exact ⟨_, (isMutation_ofLabelled_iff U k).2 rfl⟩

/-- **The cluster variables** of a set of seeds that defines a cluster algebra are those of any
labelled seed whose seed is in the set. -/
theorem iUnion_x_eq_clusterVariables {A : Set (IndexedSeed P F)} (hA : IsMutationClass A)
    (S : SemifieldSeed P F ι) (hS : ofLabelled S ∈ A) :
    ⋃ T ∈ A, (T.x : Set F) = S.clusterVariables := by
  rw [(isMutationClass_iff S hS).1 hA]
  ext z
  have hx (S' : SemifieldSeed P F ι) : z ∈ (ofLabelled S').x ↔ z ∈ Set.range S'.x := by
    simp [ofLabelled, cluster]
  simp only [clusterVariables, Set.mem_iUnion₂, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨S', h, rfl⟩, hz⟩
    exact ⟨S', h, (hx S').1 hz⟩
  · rintro ⟨S', h, hz⟩
    exact ⟨_, ⟨S', h, rfl⟩, (hx S').2 hz⟩

end Checks.ClusterSeeds
