/-
A complete hyperbolic structure with an end that is no cusp.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CuspDeformation
import Canon.Lemmas.DehnSurgeryCompleteness.Flip
import Canon.Lemmas.DehnSurgeryCompleteness.Pullback

/-!
# The flared end

Let the group of a complete hyperbolic structure `S` on `X` consist of horizontal translations. The
flip `(z, t) ↦ (z, 1 / t)` of the upper half-space commutes with them, so it is the developing map
of a second hyperbolic structure on `X`, which is complete as well. For this structure the end at
which `S` has a cusp flares out: it is developed onto the points below some height.

## Main definition

* `Hyperbolic.DevelopingPair.cuspFlip`

## Main statements

* `Hyperbolic.DevelopingPair.isComplete_cuspFlip`
* `Hyperbolic.DevelopingPair.not_isCuspEnd_cuspFlip`
-/

open Set

noncomputable section

namespace Hyperbolic.DevelopingPair

open ComparisonTheorems.CompleteEnd

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The hyperbolic structure developed by the flip `(z, t) ↦ (z, 1 / t)`, with the holonomy of the
complete structure `S`, whose group consists of horizontal translations. -/
def cuspFlip : DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance heightFlip S.Γ.subtype
    heightFlip.isLocalHomeomorph fun γ p => by
      obtain ⟨c, hc⟩ := hΓ γ γ.2
      exact (congrArg heightFlip (hc p)).trans (hc (heightFlip p)).symm

/-- The flipped structure is complete. -/
theorem isComplete_cuspFlip : (cuspFlip hΓ).IsComplete :=
  isComplete_of_dev_eq (F := heightFlip) rfl

/-- The developing map of the flipped structure sends every neighbourhood of the end onto a set that
contains all points below some height. -/
theorem exists_forall_lt_mem_image_dev_cuspFlip {m : S.Γ} {c : ℂ} (hc : c ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    {g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ} {N : Set UpperHalfSpace} (h2 : horoball g₂ ⊆ N)
    (h1 : N ⊆ horoball g₁) (hN : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N) :
    ∃ ε > 0, ∀ p : UpperHalfSpace, p.t < ε →
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • p ∈ (cuspFlip hΓ).dev '' N := by
  obtain ⟨T, hT⟩ := exists_setOf_lt_t_subset hc hm h2 h1 hN
  refine ⟨(max T 1)⁻¹, by positivity, fun p hp => ⟨heightFlip.symm p, hT ?_, ?_⟩⟩
  · exact (le_max_left T 1).trans_lt ((lt_inv_comm₀ (by positivity) p.t_pos).2 hp)
  · rw [one_smul]
    exact heightFlip.apply_symm_apply p

/-- The end of the flipped structure is no cusp. -/
theorem not_isCuspEnd_cuspFlip {m : S.Γ} (l : S.Γ) {c : ℂ} (hc : c ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    ¬ (cuspFlip hΓ).IsCuspEnd m l := by
  rintro ⟨g₁, g₂, g, N, h2, h1, hN, -, -, himg⟩
  obtain ⟨ε, hε, h⟩ := exists_forall_lt_mem_image_dev_cuspFlip hΓ hc hm h2 h1 hN
  exact not_forall_lt_smul_mem_horoball 1 g hε fun p hp => himg.subset (h p hp)

end Hyperbolic.DevelopingPair

end
