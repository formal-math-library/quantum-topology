/-
The stabiliser of the handles behind the first normalises the group of the pushes.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.TwistGeneration
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.FixingGroup

/-!
# The normaliser of the pushes

Where the twists of blocks die, the elements acting on the handles behind the first normalise the
image of the group of the pushes along the first handle.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_tail_mem_normalizer`
-/

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (blockTwist)

variable {n : ℕ}

/-- **The tail normalises the pushes.**  Where the twists of blocks die, the image of an element
acting on the handles behind the first normalises the image of the group of the pushes. -/
theorem map_tail_mem_normalizer {G : Type*} [Group G] (π : wordStabilizer (n + 3) →* G)
    (hπ : ∀ p h hp, π (blockTwist p h hp) = 1) (θ : wordStabilizer (n + 2)) :
    π (tail (n + 2) θ) ∈ Subgroup.normalizer ((pushGroup (n + 1)).map π : Set G) := by
  set H := Subgroup.normalizer ((pushGroup (n + 1)).map π : Set G)
  have hle : ∀ x, x ∈ Subgroup.normalizer (pushGroup (n + 1) : Set (wordStabilizer (n + 3))) →
      π x ∈ H := fun x hx => Subgroup.le_normalizer_map π ⟨x, hx, rfl⟩
  obtain ⟨hA, hG⟩ := succ_mem_normalizer (n := n + 1)
  refine (eq_top_of_twists (H.comap (π.comp (tail (n + 2)))) (fun i => ?_) (fun k => ?_)
    fun p h hp => ?_).ge (Subgroup.mem_top θ) <;>
      simp only [Subgroup.mem_comap, MonoidHom.comp_apply]
  · rw [(tail_alpha_beta i).1, (tail_alpha_beta i).2]
    exact ⟨hle _ (hA i).1, hle _ (hA i).2⟩
  · rw [tail_gamma, tail_exchange_blockTwist.1]
    exact ⟨hle _ (hG k).1, hle _ (hG k).2⟩
  · rw [tail_exchange_blockTwist.2, hπ]
    exact one_mem _

end FiniteTypeFoundations.JohnsonKernel
