/-
Linear flows in the plane with a Hamiltonian of period one.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Winding

/-!
# Linear flows in the plane

The linear flow `Φ` in the plane with `Φ' = i S Φ`, for a loop `S` of symmetric endomorphisms,
preserves the area, and a shift of the time by a period composes it with the return map.

## Main results

* `EmbeddedContact.Ends.flow_add_intCast`: the flow after a shift of the time.
* `EmbeddedContact.Ends.det_flow`: the determinant is `1`.
-/

open Complex Manifold3

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- A shift of the time by an integer composes the flow with a power of the return map. -/
theorem flow_add_intCast (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (t : ℝ) (k : ℤ) (z : ℂ) :
    Φ (t + k) z = Φ t (Φ k z) := by
  have h := eq_zero_of_apply_eq_zero (x := fun t => Φ (t + k) z - Φ t (Φ k z)) (μ := 0) hS
    (fun s => (((hasDerivAt_flow_apply hΦ z (s + k)).comp_add_const s k).sub
      (hasDerivAt_flow_apply hΦ (Φ k z) s)).congr_deriv ?_) (t := 0) (by simp [h0])
  · exact sub_eq_zero.1 (congrFun h t)
  · have := hS.periodic.int_mul k s
    rw [mul_one] at this
    rw [this]
    simp [mul_sub]

/-- The flow preserves the area. -/
theorem det_flow (hS : IsSymmetricLoop S) (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (t : ℝ) :
    LinearMap.det (Φ t : ℂ →ₗ[ℝ] ℂ) = 1 := by
  have h : (fun t => cross (Φ t 1) (Φ t I)) = fun _ => cross (Φ 0 1) (Φ 0 I) := by
    refine funext fun t => is_const_of_deriv_eq_zero (f := fun t => cross (Φ t 1) (Φ t I))
      (fun s => (hasDerivAt_cross hS (hasDerivAt_flow_apply hΦ I s)
        (hasDerivAt_flow_apply hΦ 1 s)).differentiableAt) (fun s => ?_) t 0
    rw [(hasDerivAt_cross hS (hasDerivAt_flow_apply hΦ I s) (hasDerivAt_flow_apply hΦ 1 s)).deriv]
    simp
  have h' := congrFun h t
  have h1 : cross 1 I = 1 := by simp [cross]
  simp only [h0, ContinuousLinearMap.id_apply, h1] at h'
  rw [← h', ← mul_one (LinearMap.det _), ← h1]
  exact (cross_map (Φ t : ℂ →ₗ[ℝ] ℂ) 1 I).symm

end EmbeddedContact.Ends
