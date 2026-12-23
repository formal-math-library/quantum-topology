/-
The tubes of a surgery in two stages.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleAxes
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SurgeryWeight

/-!
# The tubes of a surgery in two stages

When the tubes of the second of two surgeries are images of tubes off those of the first, weights
on both sides of the first surgery are one on its thin tubes and zero on thin tubes of the second.

## Main results

* `BordismPresentation.Signature.IsHandleModel.map_notMem_cores_iff`: cores of the second stage.
* `BordismPresentation.Signature.IsHandleModel.newTube_notMem_cores`: they miss the new tubes.
* `BordismPresentation.Signature.IsHandleModel.exists_stage_weights`: the weights.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (IsFramedSurgeryGluing coreCircle)

noncomputable section

namespace BordismPresentation.Signature.IsHandleModel

open BordismB

variable {ρ : ℝ → ℝ} {N₀ N₁ N₂ : ClosedOrientedManifold 3} {ι₁ ι₂ : Type*}
  {τ₁ : ι₁ → Circle × ℂ → N₀.carrier} {σ₁ : ι₁ → Circle × ℂ → N₁.carrier}
  {ψ₁ : N₀.carrier → N₁.carrier} {H₁ : EndCobordism N₀ N₁}
  {left₁ : ℝ × N₀.carrier → H₁.carrier} {handle₁ : ι₁ → ℂ × ℂ → H₁.carrier}
  {τ₂ : ι₂ → Circle × ℂ → N₁.carrier}
  {τ₁₂ : ι₂ → Circle × ℂ → N₀.carrier} {σ : ι₁ ⊕ ι₂ → Circle × ℂ → N₂.carrier}
  {ψ : N₀.carrier → N₂.carrier}
  (h₁ : IsHandleModel ρ τ₁ σ₁ ψ₁ H₁ left₁ handle₁)
  (g : IsFramedSurgeryGluing N₀.orientation.toOther N₂.orientation.toOther (Sum.elim τ₁ τ₁₂) σ ψ)

include h₁ g

/-- Off the first cores a point lies on a core of the second stage after the first surgery exactly
when it lies on a core of the whole. -/
theorem map_notMem_cores_iff (hτ : ∀ j, τ₂ j = ψ₁ ∘ τ₁₂ j) {p : N₀.carrier}
    (hp : p ∉ ⋃ a, coreCircle (τ₁ a)) :
    (ψ₁ p ∉ ⋃ j, coreCircle (τ₂ j)) ↔ p ∉ ⋃ c, coreCircle (Sum.elim τ₁ τ₁₂ c) := by
  refine not_congr ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
    rw [hτ] at hz
    exact mem_iUnion.2 ⟨.inr j, z, h₁.gluing.injOn
      (IsFramedSurgeryGluing.range_subset_compl g j (mem_range_self _)) hp hz⟩
  · obtain ⟨a | j, hc⟩ := mem_iUnion.1 hm
    · exact absurd (mem_iUnion.2 ⟨a, hc⟩) hp
    · obtain ⟨z, rfl⟩ := hc
      exact mem_iUnion.2 ⟨j, z, by rw [hτ]; rfl⟩

/-- The new tubes of the first stage miss the cores of the second. -/
theorem newTube_notMem_cores (hτ : ∀ j, τ₂ j = ψ₁ ∘ τ₁₂ j) (a : ι₁) (q : Circle × ℂ) :
    σ₁ a q ∉ ⋃ j, coreCircle (τ₂ j) := fun hm => by
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 hm
  rw [hτ] at hz
  have hj := IsFramedSurgeryGluing.range_subset_compl g j (mem_range_self (z, (0 : ℂ)))
  by_cases hq : q.2 = 0
  · obtain ⟨z', b⟩ := q
    obtain rfl : b = 0 := hq
    exact h₁.gluing.map_notMem_core hj a ⟨z', hz.symm⟩
  · rw [h₁.gluing.newTube_eq a hq] at hz
    exact g.notMem_core (.inl a) (.inr j) (Canon.exchangeCircles_snd_ne_zero hq)
      ⟨z, h₁.gluing.injOn hj (h₁.tube_notMem a (Canon.exchangeCircles_snd_ne_zero hq)) hz⟩

/-- **Weights of two stages**: one on thin tubes of the first stage and zero on thin tubes of the
second, on both sides of the first surgery. -/
theorem exists_stage_weights :
    ∃ (w : N₀.carrier → ℝ) (w' : N₁.carrier → ℝ) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w ∧ ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w' ∧
      (∀ p, w p ∈ Icc (0 : ℝ) 1) ∧ (∀ y, w' y ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, p ∉ (⋃ a, coreCircle (τ₁ a)) → w' (ψ₁ p) = w p) ∧
      (∀ a (q : Circle × ℂ), ‖q.2‖ < δ → w (τ₁ a q) = 1) ∧
      (∀ a (q : Circle × ℂ), ‖q.2‖ < δ → w' (σ₁ a q) = 1) ∧
      ∀ j (q : Circle × ℂ), ‖q.2‖ < δ → w (τ₁₂ j q) = 0 := by
  have := g.link.finite
  have : Finite ι₂ := .of_injective (Sum.inr (α := ι₁)) Sum.inr_injective
  have hc : ∀ j, Continuous (τ₁₂ j) := fun j => (g.link.tube (.inr j)).isOpenEmbedding.continuous
  obtain ⟨w, w', δ₁, hδ₁, hw, hw', hwI, hw'I, hww', hw1, hw'1, hwD⟩ :=
    exists_surgery_weight h₁.gluing (D := ⋃ j, coreCircle (τ₁₂ j))
      (isCompact_iUnion fun j => isCompact_range
        ((hc j).comp (continuous_id.prodMk continuous_const))).isClosed
      (disjoint_left.2 fun p hp hp' => by
        obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
        exact IsFramedSurgeryGluing.range_subset_compl g j (mem_range_self _) hp')
  obtain ⟨V, hV, hDV, hVw⟩ := eventually_nhdsSet_iff_exists.1 hwD
  obtain ⟨δ₂, hδ₂, hτV⟩ := exists_tube_radius hc hV fun j => (subset_iUnion _ j).trans hDV
  refine ⟨w, w', min δ₁ δ₂, lt_min hδ₁ hδ₂, hw, hw', hwI, hw'I, hww',
    fun a q hq => hw1 a q (hq.trans_le (min_le_left _ _)),
    fun a q hq => hw'1 a q (hq.trans_le (min_le_left _ _)),
    fun j q hq => hVw _ (hτV j q (hq.trans_le (min_le_right _ _)))⟩

end BordismPresentation.Signature.IsHandleModel
