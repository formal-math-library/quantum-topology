/-
Thick curves on an open set from thick curves on small balls.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Thick curves on small balls

A closed two-form is a thick curve on an open set if it is one near all balls of a fixed radius and
its integrals over the flat discs in the open set are integers.

## Main results

* `EmbeddedContact.exists_contDiff_disc`: flat discs in an open set extend to the plane.
* `EmbeddedContact.isThickCurve_of_forall_ball`: thick curves on small balls.
-/

open Complex MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- A flat disc in an open set extends to a smooth map of the plane to the open set. -/
theorem exists_contDiff_disc {W : Set (ℂ × ℂ)} (hW : IsOpen W) {p : ℂ × ℂ}
    {L : ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ z, ‖z‖ ≤ 1 → p + L z ∈ W) : ∃ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D ∧
      (∀ z, D z ∈ W) ∧ ∀ z, ‖z‖ ≤ 1 → D =ᶠ[𝓝 z] fun z => p + L z := by
  have hc : Continuous fun z => p + L z := by fun_prop
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hW.preimage hc) fun z hz => hL z (by simpa using hz)
  rw [thickening_closedBall hδ zero_le_one] at hδW
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 3, 1 + δ / 2, by positivity, by linarith⟩
  refine ⟨fun z => p + L (χ z • z),
    contDiff_const.add (L.contDiff.comp (χ.contDiff.smul contDiff_id)), fun z => ?_, fun z hz => ?_⟩
  · refine hδW (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases lt_or_ge ‖z‖ (1 + δ / 2) with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans_lt (by linarith)
    · rw [χ.zero_of_le_dist (by simpa using h)]
      linarith
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith) :
      z ∈ ball (0 : ℂ) (1 + δ / 3))] with w hw
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]

/-- **Thick curves on small balls** are a thick curve on their union, if the integrals over discs
are integers. -/
theorem isThickCurve_of_forall_ball {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K δ ε : ℝ}
    {W Z : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hK : 0 ≤ K * ε) (hδ : K * ε < δ)
    (h : ∀ p ∈ W, ∃ U, ball p δ ⊆ U ∧ IsThickCurve J K ε U Z τ)
    (hi : ∀ (p : ℂ × ℂ) (L : ℂ →L[ℝ] ℂ × ℂ), (∀ z, ‖z‖ ≤ 1 → p + L z ∈ W) →
      (∀ z, ‖z‖ = 1 → p + L z ∉ Z) → ∃ m : ℤ, ∫ z in ball 0 1, τ (p + L z) ![L 1, L I] = m) :
    IsThickCurve J K ε W Z τ := by
  have h' (p : ℂ × ℂ) (hp : p ∈ W) : ∃ U, ball p δ ⊆ U ∧ p ∈ U ∧ IsThickCurve J K ε U Z τ := by
    obtain ⟨U, hU, hT⟩ := h p hp
    exact ⟨U, hU, hU (mem_ball_self (hK.trans_lt hδ)), hT⟩
  choose! U hU hpU hT using h'
  exact {
    contDiffOn := fun p hp => (((hT p hp).contDiffOn p (hpU p hp)).contDiffAt
      (Filter.mem_of_superset (ball_mem_nhds p (hK.trans_lt hδ)) (hU p hp))).contDiffWithinAt
    extDeriv_eq_zero := fun p hp => (hT p hp).extDeriv_eq_zero p (hpU p hp)
    eq_zero := fun p hp => (hT p hp).eq_zero p (hpU p hp)
    norm_le := fun p hp => (hT p hp).norm_le p (hpU p hp)
    neg_le := fun p hp => (hT p hp).neg_le p (hpU p hp)
    abs_sub_le := fun p hp => (hT p hp).abs_sub_le p (hpU p hp)
    le_integral := fun p hp hpW =>
      have hpW' := hpW (mem_closedBall_self hK)
      (hT p hpW').le_integral p hp ((closedBall_subset_ball hδ).trans (hU p hpW'))
    exists_integral_eq := hi }

end EmbeddedContact
