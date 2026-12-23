/-
Bounds for almost complex structures near the standard one and for thick curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Basic

/-!
# Bounds of nearly standard structures and thick curves

## Main results

* `EmbeddedContact.IsNearlyStandard.continuousOn`: nearly standard structures are continuous.
* `EmbeddedContact.IsNearlyStandard.norm_apply_le`: they stretch vectors by at most `9 / 8`.
* `EmbeddedContact.IsThickCurve.of_le`, `EmbeddedContact.IsNearlyStandard.of_le`: larger constants.
-/

open Complex MeasureTheory Metric Set

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K K' : ℝ} {U : Set (ℂ × ℂ)}

/-- An almost complex structure near the standard one is continuous. -/
theorem IsNearlyStandard.continuousOn (h : IsNearlyStandard J K U) : ContinuousOn J U := by
  refine (LipschitzOnWith.of_dist_le_mul (K := K.toNNReal) fun p hp q hq => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]
  refine (h.norm_sub_le p q hp hq).trans ?_
  gcongr
  exact Real.le_coe_toNNReal K

/-- The structure stretches vectors by at most `9 / 8`. -/
theorem IsNearlyStandard.norm_apply_le (h : IsNearlyStandard J K U) {p : ℂ × ℂ} (hp : p ∈ U)
    (x : ℂ × ℂ) : ‖J p x‖ ≤ 9 / 8 * ‖x‖ := by
  have h₁ := norm_add_le (J p x - I • x) (I • x)
  rw [sub_add_cancel, norm_smul, norm_I] at h₁
  linarith [h.norm_sub_smul_le p hp x]

/-- A thick curve with a larger constant. -/
theorem IsThickCurve.of_le {ε : ℝ} {Z : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsThickCurve J K ε U Z τ) (hε : 0 < ε) (hK : K ≤ K') : IsThickCurve J K' ε U Z τ where
  contDiffOn := h.contDiffOn
  extDeriv_eq_zero := h.extDeriv_eq_zero
  eq_zero := h.eq_zero
  norm_le p hp := (h.norm_le p hp).trans (by gcongr)
  neg_le p hp x := (neg_le_neg (by gcongr)).trans (h.neg_le p hp x)
  abs_sub_le p hp x y := (h.abs_sub_le p hp x y).trans (by gcongr)
  le_integral p hp hpU := by
    have h1 : closedBall p (K * ε) ⊆ closedBall p (K' * ε) :=
      closedBall_subset_closedBall (by gcongr)
    have h2 := h.le_integral p hp (h1.trans hpU)
    have h3 : 0 ≤ ∫ q in ball p (K * ε), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
    have h4 : ∫ q in ball p (K * ε), ‖τ q‖ ≤ ∫ q in ball p (K' * ε), ‖τ q‖ :=
      setIntegral_mono_set (((h.contDiffOn.continuousOn.mono hpU).norm.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
          (.of_forall fun _ => norm_nonneg _) (ball_subset_ball (by gcongr)).eventuallyLE
    have h5 : 0 ≤ K := by
      by_contra h5
      nlinarith [sq_pos_of_pos hε]
    exact h2.trans (by gcongr; exact h5.trans hK)
  exists_integral_eq := h.exists_integral_eq

/-- A nearly standard structure with a larger constant. -/
theorem IsNearlyStandard.of_le (h : IsNearlyStandard J K U) (hK : K ≤ K') :
    IsNearlyStandard J K' U where
  apply_apply := h.apply_apply
  norm_sub_smul_le := h.norm_sub_smul_le
  norm_sub_le p q hp hq := (h.norm_sub_le p q hp hq).trans (by gcongr)

end EmbeddedContact
