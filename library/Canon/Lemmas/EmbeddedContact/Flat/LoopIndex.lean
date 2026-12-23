/-
The Conley–Zehnder index along a path of nondegenerate linear flows.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.EmbeddedContact.Flat.Framed

/-!
# The index along a path of linear flows

The least and the greatest turns of a linear flow in the plane are integers only if there are fixed
vectors.  They depend continuously on the flow, so the Conley–Zehnder index does not change along a
path of nondegenerate flows.

## Main result

* `EmbeddedContact.conleyZehnderIndex_eq_of_isNondegenerateLoop`
-/

open Complex EmbeddedContact.Ends Manifold3 Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

/-- **The index** does not change along a path of nondegenerate linear flows. -/
theorem conleyZehnderIndex_eq_of_isNondegenerateLoop {T : ℝ} (hT : 0 < T)
    {B : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ContDiff ℝ ∞ B)
    (h : ∀ τ, Flat.IsNondegenerateLoop T fun t => B (τ, t)) {Φ : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (h0 : ∀ τ, Φ τ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ τ t, HasDerivAt (Φ τ) (I • (B (τ, t)).comp (Φ τ t)) t) {k : ℕ} (hk : 0 < k) (τ τ' : ℝ) :
    conleyZehnderIndex (Φ τ) (k * T) = conleyZehnderIndex (Φ τ') (k * T) := by
  classical
  wlog hτ : τ ≤ τ' generalizing τ τ'
  · exact (this τ' τ (not_le.1 hτ).le).symm
  set R := k * T
  have hR : 0 < R := mul_pos (mod_cast hk) hT
  -- the unit of time is changed to the period
  let S (τ t : ℝ) : ℂ →L[ℝ] ℂ := R • B (τ, R * t)
  let Ψ (τ t : ℝ) : ℂ →L[ℝ] ℂ := Φ τ (R * t)
  have hS (τ : ℝ) : IsSymmetricLoop (S τ) := by
    refine ⟨((h τ).contDiff.comp (contDiff_const.mul contDiff_id)).const_smul R, fun t => ?_,
      fun t v w => ?_⟩
    · have h1 := (h τ).periodic.nat_mul k (R * t)
      simp only [S, mul_add, mul_one]
      exact congrArg (R • ·) h1
    · change ⟪R • B (τ, R * t) v, w⟫ = ⟪v, R • B (τ, R * t) w⟫
      rw [real_inner_smul_left, real_inner_smul_right, (h τ).inner_right]
  have h0' (τ : ℝ) : Ψ τ 0 = ContinuousLinearMap.id ℝ ℂ := by simp [Ψ, h0]
  have hΨ (τ t : ℝ) : HasDerivAt (Ψ τ) (I • (S τ t).comp (Ψ τ t)) t := by
    refine ((hΦ τ (R * t)).scomp t ((hasDerivAt_id t).const_mul R)).congr_deriv ?_
    rw [mul_one, smul_comm]
    rfl
  have hΦΨ (τ t : ℝ) : Φ τ t = Ψ τ (t / R) := by simp [Ψ, mul_div_cancel₀ _ hR.ne']
  have h1 (τ : ℝ) : conleyZehnderIndex (Φ τ) R = ⌊minTurns (Ψ τ)⌋ + ⌈maxTurns (Ψ τ)⌉ :=
    (conleyZehnderIndex_comp_mul (continuous_iff_continuousAt.2 fun t => (hΦ τ t).continuousAt)
      (fun t => hΦΨ τ t ▸ injective_flow (hS τ) (h0' τ) (hΨ τ) _) hR).symm
  have h2 (τ : ℝ) (v : ℂ) (hv : Ψ τ 1 v = v) : v = 0 := by
    have h3 := (h τ).eq_zero k hk (fun t => Φ τ t v) (fun t => ?_) fun t => ?_
    · simpa [h0] using congrFun h3 0
    · exact ((hΦ τ t).clm_apply (hasDerivAt_const t v)).congr_deriv (by simp)
    · have h4 := flow_add_intCast (hS τ) (h0' τ) (hΨ τ) (t / R) 1 v
      rw [Int.cast_one, hv, ← hΦΨ] at h4
      rw [← h4, hΦΨ, add_div, div_self hR.ne']
  have h3 (τ : ℝ) : (∀ m : ℤ, minTurns (Ψ τ) ≠ m) ∧ ∀ m : ℤ, maxTurns (Ψ τ) ≠ m := by
    have h4 := finrank_fixed (hS τ) (h0' τ) (hΨ τ)
    have h5 : LinearMap.eqLocus (Ψ τ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id = ⊥ :=
      (Submodule.eq_bot_iff _).2 (h2 τ)
    rw [h5, finrank_bot] at h4
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [if_pos ⟨m, hm⟩] at h4
      lia
    · rw [if_pos (c := ∃ k : ℤ, maxTurns (Ψ τ) = k) ⟨m, hm⟩] at h4
      lia
  have hc : Continuous fun q : ℝ × ℝ => S q.1 q.2 :=
    (hB.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, R * q.2))).const_smul R
  have h4 := AxisCrossings.floor_eq_of_forall_ne_intCast hτ
    (continuous_minTurns hS hc h0' hΨ).continuousOn fun s _ => (h3 s).1
  have h5 := AxisCrossings.floor_eq_of_forall_ne_intCast (f := fun s => -maxTurns (Ψ s)) hτ
    (continuous_maxTurns hS hc h0' hΨ).neg.continuousOn fun s _ m hm =>
      (h3 s).2 (-m) (by rw [Int.cast_neg, ← hm, neg_neg])
  rw [Int.floor_neg, Int.floor_neg, neg_inj] at h5
  rw [h1, h1, h4, h5]

end EmbeddedContact
