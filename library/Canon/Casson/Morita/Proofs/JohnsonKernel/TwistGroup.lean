/-
The twist group holds every twist, and with the twists of blocks the pushes.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGeneration
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits

/-!
# The twist group

The twist group contains the twists of all handles and joins and all exchanges. So a homomorphism
that kills the twists of blocks maps the push behind the first handle into the image of the group
fixing `a 0`.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.twists_mem_twistGroup`: the twists.
* `FiniteTypeFoundations.JohnsonKernel.map_tail_handlePush_mem`: the push behind the first handle.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

/-- Every twist is in the twist group. -/
theorem twists_mem_twistGroup : ∀ (m : ℕ),
    (∀ i : Fin (m + 1), alpha i ∈ twistGroup (m + 1) ∧ beta i ∈ twistGroup (m + 1)) ∧
      ∀ k : Fin m, gamma k ∈ twistGroup (m + 1) ∧ exchange k ∈ twistGroup (m + 1)
  | 0 => ⟨fun i => by rw [Fin.fin_one_eq_zero i]; exact alpha_beta_mem_twistGroup 0,
      fun k => k.elim0⟩
  | m + 1 => by
    obtain ⟨hA, hG⟩ := twists_mem_twistGroup m
    refine ⟨fun i => ?_, fun k => ?_⟩
    · induction i using Fin.cases with
      | zero => exact alpha_beta_mem_twistGroup (m + 1)
      | succ i =>
        rw [← (tail_alpha_beta i).1, ← (tail_alpha_beta i).2]
        exact ⟨tail_mem_twistGroup (hA i).1, tail_mem_twistGroup (hA i).2⟩
    · induction k using Fin.cases with
      | zero => exact gamma_exchange_mem_twistGroup m
      | succ k =>
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos k.pos).symm⟩
        rw [← tail_gamma k, ← tail_exchange_blockTwist.1 k]
        exact ⟨tail_mem_twistGroup (hG k).1, tail_mem_twistGroup (hG k).2⟩

/-- **The push behind the first handle.** -/
theorem map_tail_handlePush_mem {n : ℕ} {G : Type*} [Group G]
    (π : wordStabilizer (n + 2) →* G) (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) :
    π (tail (n + 1) (handlePush n)) ∈ (fixingGroup n).map π := by
  obtain ⟨hA, hG⟩ := twists_mem_twistGroup n
  let K : Subgroup (wordStabilizer (n + 1)) :=
    ((fixingGroup n).map π).comap (π.comp (tail (n + 1)))
  have hmem : ∀ φ ∈ twistGroup (n + 1), φ ∈ K := fun φ hφ =>
    Subgroup.mem_map_of_mem π (tail_mem_fixingGroup hφ)
  exact handlePush_mem_of_twists n K (fun i => ⟨hmem _ (hA i).1, hmem _ (hA i).2⟩)
    (fun k => ⟨hmem _ (hG k).1, hmem _ (hG k).2⟩) fun p h hp => by
      show π (tail (n + 1) (blockTwist p h hp)) ∈ (fixingGroup n).map π
      rw [tail_exchange_blockTwist.2, hπ]
      exact one_mem _

end FiniteTypeFoundations.JohnsonKernel

end
