/-
The seeds reachable from an initial one are the sets of seeds of Fomin and Zelevinsky.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.Basic

/-!
# The seeds of a cluster algebra

Fomin and Zelevinsky start from a set of seeds that is closed under all mutations and in which
mutations lead from each seed to each other one. The sets of this kind are the sets of the seeds
reachable from one of their members.

## Main results

* `Checks.SeedSet.closed_and_connected_iff`: the two conditions single out the reachable seeds.
-/

open Cluster ClusterAlgebra

namespace Checks.SeedSet

variable {P F ι : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  [Fintype ι] [DecidableEq ι]

/-- A seed is reachable exactly when mutations in a finite list of directions lead to it. -/
theorem reachable_iff_exists_foldl {S T : SemifieldSeed P F ι} :
    S.Reachable T ↔ ∃ l : List ι, l.foldl SemifieldSeed.mutate S = T := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hk ih =>
      obtain ⟨l, rfl⟩ := ih
      obtain ⟨k, rfl⟩ := hk
      exact ⟨l ++ [k], by simp⟩
  · rintro ⟨l, rfl⟩
    induction l generalizing S with
    | nil => exact .refl S
    | cons k l ih => exact (S.reachable_mutate k).trans ih

/-- **The set of seeds of a cluster algebra**: a set of seeds that contains `S` is closed under all
mutations, with a sequence of mutations from each member to each other one, exactly when it is the
set of the seeds reachable from `S`. -/
theorem closed_and_connected_iff {𝒮 : Set (SemifieldSeed P F ι)} {S : SemifieldSeed P F ι}
    (hS : S ∈ 𝒮) :
    ((∀ T ∈ 𝒮, ∀ k, T.mutate k ∈ 𝒮) ∧
        ∀ T ∈ 𝒮, ∀ T' ∈ 𝒮, ∃ l : List ι, l.foldl SemifieldSeed.mutate T = T') ↔
      𝒮 = {T | S.Reachable T} := by
  constructor
  · rintro ⟨h1, h2⟩
    refine Set.Subset.antisymm (fun T hT => reachable_iff_exists_foldl.2 (h2 S hS T hT)) ?_
    intro T hT
    induction hT with
    | refl => exact hS
    | tail _ hk ih =>
      obtain ⟨k, rfl⟩ := hk
      exact h1 _ ih k
  · rintro rfl
    exact ⟨fun T hT k => hT.tail ⟨k, rfl⟩, fun T hT T' hT' =>
      reachable_iff_exists_foldl.1 ((SemifieldSeed.Reachable.symm hT).trans hT')⟩

end Checks.SeedSet
