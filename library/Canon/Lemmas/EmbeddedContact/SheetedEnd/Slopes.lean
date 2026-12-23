/-
The equation for the slopes of holomorphic curves near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Bounds
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic

/-!
# The linear equation of the slopes

Where the planes across the cylinder over a closed orbit are complex lines, the slopes of complex
graphs satisfy the linear equation of the orbit, up to terms of the second order.

## Main results

* `EmbeddedContact.Ends.IsFibredTube.exists_norm_slope_le`: the equation.
-/

open Complex EmbeddedContact.Flat
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **Taylor's formula** for the structure near the orbit, uniformly in the angle. -/
theorem IsTubeStructure.exists_norm_sub_normalTerm_le (hK : IsTubeStructure K) : ∃ C, 0 ≤ C ∧
    ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ 1 → ‖K (θ, z) - K (θ, 0)‖ ≤ C * ‖z‖ ∧
      ‖(K (θ, z) (0, 1, 0)).2.2 - normalTerm K θ z‖ ≤ C * ‖z‖ ^ 2 := by
  have hd := contDiff_fibreDeriv hK.contDiff
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_le one_pos hd.continuous (fibreDeriv_periodic hK.periodic)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_le one_pos (contDiff_fibreDeriv hd).continuous
    (fibreDeriv_periodic (fibreDeriv_periodic hK.periodic))
  have h₃ (θ : ℝ) : Differentiable ℝ fun w => K (θ, w) - K (θ, 0) :=
    ((hK.contDiff.comp (contDiff_prodMk_right θ)).differentiable (by simp)).sub_const _
  refine ⟨max C₁ C₂, by positivity, fun θ z hz => ⟨?_, ?_⟩⟩
  · refine (pow_one ‖z‖ ▸ norm_le_of_norm_fderiv_le (n := 0) (h₃ θ) (sub_self _) hC₁.le
      (fun w hw => ?_) hz).trans (by gcongr; exact le_max_left _ _)
    rw [fderiv_sub_const, pow_zero, mul_one]
    exact h₁ θ w hw
  · have h₄ : fibreDeriv K (θ, 0) z = fderiv ℝ K (θ, 0) (0, z) :=
      DFunLike.congr_fun ((hK.contDiff.differentiable (by simp) (θ, 0)).hasFDerivAt.comp (0 : ℂ)
        (hasFDerivAt_prodMk_right θ (0 : ℂ))).fderiv z
    have h₅ : (K (θ, z) (0, 1, 0)).2.2 - normalTerm K θ z =
        ((K (θ, z) - K (θ, 0) - fibreDeriv K (θ, 0) z) (0, 1, 0)).2.2 := by
      have : K (θ, 0) (0, 1, 0) = -(1, 0, 0) := by rw [← hK.apply_height, hK.apply_apply]
      simp [h₄, normalTerm, this]
    have h₆ : ‖K (θ, z) - K (θ, 0) - fibreDeriv K (θ, 0) z‖ ≤ C₂ * ‖z‖ ^ 2 := by
      refine norm_le_of_norm_fderiv_le (n := 1)
        (f := fun w => K (θ, w) - K (θ, 0) - fibreDeriv K (θ, 0) w)
        ((h₃ θ).sub (ContinuousLinearMap.differentiable _)) (by simp) hC₂.le (fun w hw => ?_) hz
      rw [fderiv_fun_sub (h₃ θ w) (ContinuousLinearMap.differentiableAt _),
        ContinuousLinearMap.fderiv, fderiv_sub_const]
      refine norm_le_of_norm_fderiv_le (n := 0)
        (f := fun w => fibreDeriv K (θ, w) - fibreDeriv K (θ, 0))
        (((hd.comp (contDiff_prodMk_right θ)).differentiable (by simp)).sub_const _) (sub_self _)
        hC₂.le (fun w hw => ?_) hw
      rw [fderiv_sub_const, pow_zero, mul_one]
      exact h₂ θ w hw
    rw [h₅]
    calc _ ≤ ‖(K (θ, z) - K (θ, 0) - fibreDeriv K (θ, 0) z) (0, 1, 0)‖ :=
          (norm_snd_le _).trans (norm_snd_le _)
      _ ≤ C₂ * ‖z‖ ^ 2 * ‖((0, 1, 0) : ℝ × ℝ × ℂ)‖ := ContinuousLinearMap.le_of_opNorm_le _ h₆ _
      _ ≤ max C₁ C₂ * ‖z‖ ^ 2 := by
          simp only [Prod.norm_def, norm_zero, norm_one, zero_le_one, sup_of_le_left,
            sup_of_le_right, mul_one]
          gcongr
          exact le_max_right _ _

/-- **The linear equation** of the complex slopes near the cylinder over the orbit. -/
theorem IsFibredTube.exists_norm_slope_le (hK : IsFibredTube K) : ∃ C, ∀ (θ : ℝ) (z : ℂ)
    (L : ℝ × ℝ →L[ℝ] ℂ), ‖z‖ ≤ 1 → IsComplexSlope K (θ, z) L →
      ‖L (1, 0) + I * L (0, 1) + normalTerm K θ z‖ ≤ C * ‖z‖ * (‖z‖ + ‖L‖) := by
  obtain ⟨C, hC, h⟩ := hK.exists_norm_sub_normalTerm_le
  refine ⟨2 * C + 2 * C ^ 2, fun θ z L hz hL => ?_⟩
  obtain ⟨h1, h2⟩ := h θ z hz
  obtain ⟨w, hw⟩ := hL (1, 0)
  obtain ⟨⟨a, b, β⟩, hp⟩ : ∃ u, K (θ, z) (1, 0, 0) = u := ⟨_, rfl⟩
  set c := (K (θ, z) (0, 1, 0)).2.2 with hc
  have hv (v : ℝ × ℝ × ℂ) : ‖K (θ, z) v - K (θ, 0) v‖ ≤ C * ‖z‖ * ‖v‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ h1 v
  have h3 : ‖a‖ ≤ C * ‖z‖ ∧ ‖b - 1‖ ≤ C * ‖z‖ ∧ ‖β‖ ≤ C * ‖z‖ := by
    have := hv (1, 0, 0)
    rw [hp, hK.apply_height] at this
    simpa [Prod.norm_def] using this
  have h4 : ‖c‖ ≤ C * ‖z‖ := by
    have := hv (0, 1, 0)
    rw [← hK.apply_height, hK.apply_apply, hK.apply_height] at this
    simpa [Prod.norm_def] using ((norm_snd_le _).trans (norm_snd_le _)).trans this
  have h5 (v : ℝ × ℝ × ℂ) : K (θ, z) v =
      v.1 • (a, b, β) + v.2.1 • K (θ, z) (0, 1, 0) + (0, 0, I * v.2.2) := by
    have : v = v.1 • (1, 0, 0) + v.2.1 • (0, 1, 0) + (0, 0, v.2.2) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_add, map_smul, map_smul, hp, hK.apply_fibre]
  have h6 : a * L (1, 0) + b * L (0, 1) = β + I * L (1, 0) := by
    rw [h5] at hw
    obtain ⟨h6, h7, h8⟩ : a = w.1 ∧ b = w.2 ∧ β + I * L (1, 0) = L w := by simpa using hw
    have : w = a • ((1, 0) : ℝ × ℝ) + b • (0, 1) := by ext <;> simp [h6, h7]
    rw [h8, this, map_add, map_smul, map_smul, real_smul, real_smul]
  have h7 : a * β + b * c + I * β = 0 := by
    have := congr_arg (·.2.2) (h5 (a, b, β))
    rw [← hp, hK.apply_apply] at this
    simpa [hp] using this.symm
  have h8 : L (1, 0) + I * L (0, 1) + normalTerm K θ z = -(I * a * L (1, 0)) -
      I * (b - 1) * L (0, 1) - a * β - (b - 1) * c - (c - normalTerm K θ z) := by
    linear_combination I * h6 + h7 + L (1, 0) * I_sq
  have h9 : ‖L (1, 0)‖ ≤ ‖L‖ := L.unit_le_opNorm _ (by simp [Prod.norm_def])
  have h10 : ‖L (0, 1)‖ ≤ ‖L‖ := L.unit_le_opNorm _ (by simp [Prod.norm_def])
  have h11 : ‖(a : ℂ)‖ ≤ C * ‖z‖ := by simpa using h3.1
  have h12 : ‖(b : ℂ) - 1‖ ≤ C * ‖z‖ := by simpa [← ofReal_one, ← ofReal_sub] using h3.2.1
  rw [h8]
  calc _ ≤ ‖(a : ℂ)‖ * ‖L (1, 0)‖ + ‖(b : ℂ) - 1‖ * ‖L (0, 1)‖ + ‖(a : ℂ)‖ * ‖β‖ +
        ‖(b : ℂ) - 1‖ * ‖c‖ + ‖c - normalTerm K θ z‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_))
          ?_)) le_rfl) <;> simp
    _ ≤ C * ‖z‖ * ‖L‖ + C * ‖z‖ * ‖L‖ + C * ‖z‖ * (C * ‖z‖) + C * ‖z‖ * (C * ‖z‖) +
        C * ‖z‖ ^ 2 := by
        gcongr
        exact h3.2.2
    _ ≤ _ := by
        have h13 := mul_nonneg (mul_nonneg (mul_nonneg hC hC) (norm_nonneg z)) (norm_nonneg L)
        have h14 := mul_nonneg hC (sq_nonneg ‖z‖)
        linarith

end EmbeddedContact.Ends
