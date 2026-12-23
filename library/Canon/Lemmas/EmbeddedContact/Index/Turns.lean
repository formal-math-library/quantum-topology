/-
Two frames along a closed orbit turn a whole number of times about each other.
-/
import Canon.Lemmas.EmbeddedContact.Index.FrameCoord
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Turns of frames along closed orbits

## Main results

* `EmbeddedContact.hasTurns_zero`: a frame does not turn about itself.
* `EmbeddedContact.exists_hasTurns`: two frames along a closed orbit turn a whole number of times
  about each other.
-/

open Complex Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x}

/-- Frames which agree along a closed orbit do not turn about each other. -/
theorem hasTurns_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {C : Set M}
    (hC : C ∈ reebOrbits α) (hψ : IsFrameOn α ψ C) (h : EqOn ψ' ψ C) : HasTurns α J ψ ψ' C 0 := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  refine ⟨γ, T, fun _ => 0, hγ, rfl, continuous_const, fun t => ?_, by simp⟩
  have h1 := hψ (γ t) (mem_range_self t)
  have h2 : frameCoord α J ψ (γ t) (ψ' (γ t)) = 1 := by
    rw [h (mem_range_self t)]
    exact (mul_eq_left₀ (frameCoord_ne_zero hα hJ h1 h1.1 h1.2)).1
      (frameCoord_mul hα hJ h1 h1 h1.1).symm
  simp [h2]

/-- **Whole turns.** -/
theorem exists_hasTurns (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {C : Set M} (hC : C ∈ reebOrbits α) (hψ : IsFrameOn α ψ C) (hψ' : IsFrameOn α ψ' C)
    (hψc : ContinuousOn (fun y => (⟨y, ψ y⟩ : TangentBundle (𝓡 3) M)) C)
    (hψc' : ContinuousOn (fun y => (⟨y, ψ' y⟩ : TangentBundle (𝓡 3) M)) C) :
    ∃ d, HasTurns α J ψ ψ' C d := by
  obtain ⟨γ, T, hγ, rfl⟩ := hC
  have hγc : Continuous γ := hγ.2.1.1.continuous
  have hq : Continuous fun t => frameCoord α J ψ (γ t) (ψ' (γ t)) :=
    continuous_iff_continuousAt.2 fun t => continuousWithinAt_univ _ _ |>.1
      (continuousWithinAt_frameCoord (f := γ) hα hJ
        (hψc.comp_continuous hγc mem_range_self).continuousWithinAt
        (hψc'.comp_continuous hγc mem_range_self).continuousWithinAt (hψ _ (mem_range_self t)))
  have hq0 (t : ℝ) : frameCoord α J ψ (γ t) (ψ' (γ t)) ≠ 0 :=
    frameCoord_ne_zero hα hJ (hψ _ (mem_range_self t)) (hψ' _ (mem_range_self t)).1
      (hψ' _ (mem_range_self t)).2
  have : ContractibleSpace (univ : Set ℝ) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp (U := (univ : Set ℝ))
    (SimplyConnectedSpace.ofContractible _) isOpen_univ hq.continuousOn
      (by rintro ⟨t, -, ht⟩; exact hq0 t ht)
  have he' (t : ℝ) : exp (L t) = frameCoord α J ψ (γ t) (ψ' (γ t)) := he (mem_univ t)
  have h1 : exp (L T) = exp (L 0) := by
    have h2 : γ T = γ 0 := by simpa using hγ.2.2.1 0
    rw [he', he', h2]
  obtain ⟨d, hd⟩ := exp_eq_exp_iff_exists_int.1 h1
  refine ⟨d, γ, T, fun t => (L t).im / (2 * Real.pi), hγ, rfl,
    (continuous_im.comp (continuousOn_univ.1 hL)).div_const _, fun t => ?_, ?_⟩
  · rw [← he', norm_exp, ofReal_exp, ← exp_add]
    have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast
    rw [mul_div_cancel₀ _ h2, re_add_im]
  · have h2 : (L T).im = (L 0).im + d * (2 * Real.pi) := by simp [hd]
    rw [← sub_div, h2, add_sub_cancel_left, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

end EmbeddedContact
