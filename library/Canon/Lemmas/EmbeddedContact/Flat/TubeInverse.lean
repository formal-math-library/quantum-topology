/-
Families of functions on narrow tubes after a change of coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds

/-!
# Changes of coordinates on narrow tubes

A map `p ↦ p + v p` of `ℝ × ℂ` with `v = 0` on the axis and `‖Dv‖ ≤ 1 / 2` has an inverse.  We bound
the derivatives of the inverse, and of functions on narrow tubes composed with it.

## Main results

* `EmbeddedContact.Flat.norm_fderiv_inverse_le`: the derivatives of the inverse.
* `EmbeddedContact.Flat.IsTubeFamily.comp_inverse`: families of functions in the new coordinates.
-/

open Set Topology
open scoped ContDiff

namespace EmbeddedContact.Flat

variable {v ψ : ℝ × ℂ → ℝ × ℂ}

/-- A map that vanishes on the axis, with a small derivative. -/
theorem norm_apply_le_half (hv : ContDiff ℝ ∞ v) (hv1 : ∀ p, ‖fderiv ℝ v p‖ ≤ 1 / 2)
    (hv0 : ∀ t, v (t, 0) = 0) (p : ℝ × ℂ) : ‖v p‖ ≤ 1 / 2 * ‖p.2‖ := by
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun p _ => hv.differentiable (by simp) p) (fun p _ => hv1 p) (mem_univ (p.1, (0 : ℂ)))
    (mem_univ p)
  have h2 : p - (p.1, 0) = (0, p.2) := by ext <;> simp
  have h3 : ‖((0 : ℝ), p.2)‖ = ‖p.2‖ := by simp
  rwa [hv0, sub_zero, h2, h3] at h1

/-- The inverse is near the identity. -/
theorem norm_snd_inverse_le (hv : ContDiff ℝ ∞ v) (hv1 : ∀ p, ‖fderiv ℝ v p‖ ≤ 1 / 2)
    (hv0 : ∀ t, v (t, 0) = 0) (h : ∀ q, ψ q + v (ψ q) = q) (q : ℝ × ℂ) : ‖(ψ q).2‖ ≤ 2 * ‖q.2‖ := by
  have h1 := (norm_snd_le (v (ψ q))).trans (norm_apply_le_half hv hv1 hv0 (ψ q))
  have h2 : (ψ q).2 = q.2 - (v (ψ q)).2 := eq_sub_of_add_eq (congrArg Prod.snd (h q))
  have h3 := norm_sub_le q.2 (v (ψ q)).2
  rw [← h2] at h3
  linarith

/-- The inverse of a periodic map. -/
theorem inverse_add_period {T : ℝ} (hv : ∀ t z, v (t + T, z) = v (t, z))
    (h1 : ∀ q, ψ q + v (ψ q) = q) (h2 : ∀ p, ψ (p + v p) = p) (t : ℝ) (z : ℂ) :
    ψ (t + T, z) = ((ψ (t, z)).1 + T, (ψ (t, z)).2) := by
  have h3 : ((ψ (t, z)).1 + T, (ψ (t, z)).2) = ψ (t, z) + (T, 0) := Prod.ext rfl (add_zero _).symm
  have h4 : v (ψ (t, z) + (T, 0)) = v (ψ (t, z)) := by rw [← h3, hv]
  have h5 : (t + T, z) = ψ (t, z) + (T, 0) + v (ψ (t, z) + (T, 0)) := by
    rw [h4, add_right_comm, h1]
    simp
  rw [h3, h5, h2]

/-- **The derivatives of the inverse.** -/
theorem norm_fderiv_inverse_le (hv : ContDiff ℝ ∞ v) (hv1 : ∀ p, ‖fderiv ℝ v p‖ ≤ 1 / 2)
    (hψ : ContDiff ℝ ∞ ψ) (h : ∀ q, ψ q + v (ψ q) = q) (q : ℝ × ℂ) : ‖fderiv ℝ ψ q‖ ≤ 2 ∧
    ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤ 8 * ‖fderiv ℝ (fderiv ℝ v) (ψ q)‖ := by
  have h1 : ContDiff ℝ ∞ fun q => v (ψ q) := hv.comp hψ
  have h2 : ψ = fun q => q - v (ψ q) := funext fun q => eq_sub_of_add_eq (h q)
  have h3 : fderiv ℝ ψ = fun q => ContinuousLinearMap.id ℝ _ - fderiv ℝ (fun q => v (ψ q)) q := by
    funext q
    conv_lhs => rw [h2]
    exact ((hasFDerivAt_id q).sub (h1.differentiable (by simp) q).hasFDerivAt).fderiv
  have h4 : ‖fderiv ℝ ψ q‖ ≤ 2 := by
    have h5 : fderiv ℝ (fun q => v (ψ q)) q = (fderiv ℝ v (ψ q)).comp (fderiv ℝ ψ q) :=
      fderiv_comp q (hv.differentiable (by simp) _) (hψ.differentiable (by simp) _)
    have h6 : ‖fderiv ℝ ψ q‖ ≤ 1 + 1 / 2 * ‖fderiv ℝ ψ q‖ := by
      conv_lhs => rw [h3]
      refine (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
      rw [h5]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hv1 _)
    linarith
  refine ⟨h4, ?_⟩
  have h5 : ‖fderiv ℝ (fderiv ℝ ψ) q‖ = ‖fderiv ℝ (fderiv ℝ fun q => v (ψ q)) q‖ := by
    conv_lhs => rw [h3]
    rw [fderiv_const_sub]
    exact norm_neg (fderiv ℝ (fderiv ℝ fun q => v (ψ q)) q)
  have h6 := norm_fderiv_fderiv_comp_le (x := q) (hv.contDiffAt.of_le ENat.LEInfty.out)
    (hψ.contDiffAt.of_le ENat.LEInfty.out)
  rw [← h5] at h6
  have h7 : ‖fderiv ℝ (fderiv ℝ v) (ψ q)‖ * ‖fderiv ℝ ψ q‖ ^ 2 ≤
      ‖fderiv ℝ (fderiv ℝ v) (ψ q)‖ * 2 ^ 2 := by gcongr
  have h8 : ‖fderiv ℝ v (ψ q)‖ * ‖fderiv ℝ (fderiv ℝ ψ) q‖ ≤
      1 / 2 * ‖fderiv ℝ (fderiv ℝ ψ) q‖ := by
    gcongr
    exact hv1 _
  linarith

/-- Families of functions after a change of coordinates near the identity. -/
theorem IsTubeFamily.comp_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ}
    {y : V} {u : ℝ → ℝ × ℂ → V} {v ψ : ℝ → ℝ × ℂ → ℝ × ℂ} (hc : 0 < c)
    (hu : IsTubeFamily (2 * c) y u) (hv : ∀ δ, ContDiff ℝ ∞ (v δ)) (hv0 : ∀ δ t, v δ (t, 0) = 0)
    (hv' : IsTubeFamily (2 * c) 0 fun δ => fderiv ℝ (v δ))
    (hψ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ p, ‖fderiv ℝ (v δ) p‖ ≤ 1 / 2) ∧ ContDiff ℝ ∞ (ψ δ) ∧
      ∀ q, ψ δ q + v δ (ψ δ q) = q) : IsTubeFamily c y fun δ q => u δ (ψ δ q) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨B, hB⟩ := hv'
  refine ⟨C * (4 + 8 * B), ?_⟩
  filter_upwards [hC, hB, hψ, self_mem_nhdsWithin] with δ h h' ⟨h1, h2, h3⟩ (hδ : 0 < δ)
  have hs : 0 < c * δ := mul_pos hc hδ
  have hs' : 0 < 2 * c * δ := by positivity
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h.1 (0, 0) (by simpa using hs')).2.1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (h'.1 (0, 0) (by simpa using hs')).2.1
  refine ⟨(hasTubeBounds_singleton hs).2 fun q hq => ?_, fun t => ?_⟩
  · have hp : ‖(ψ δ q).2‖ < 2 * c * δ :=
      (norm_snd_inverse_le (hv δ) h1 (hv0 δ) h3 q).trans_lt (by linarith)
    obtain ⟨h4, h5, h6⟩ := (hasTubeBounds_singleton hs').1 h.1 _ hp
    have h7 := (h'.1 _ hp).2.1
    obtain ⟨h8, h9⟩ := norm_fderiv_inverse_le (hv δ) h1 h2 h3 q
    refine ⟨h4.comp q h2.contDiffAt, ?_, ?_⟩
    · have h10 : fderiv ℝ (fun q => u δ (ψ δ q)) q = _ :=
        fderiv_comp q (h4.differentiableAt (by simp)) (h2.differentiable (by simp) q)
      rw [h10]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc _ ≤ C * 2 := by gcongr
        _ ≤ _ := by
          gcongr
          linarith
    · refine (norm_fderiv_fderiv_comp_le (h4.of_le ENat.LEInfty.out)
        (h2.contDiffAt.of_le ENat.LEInfty.out)).trans ?_
      have h11 : (2 * c * δ)⁻¹ ≤ (c * δ)⁻¹ := by
        gcongr
        linarith
      calc _ ≤ C * (1 + (c * δ)⁻¹) * 2 ^ 2 + C * (8 * B) := by
            gcongr
            · exact h6.trans (by gcongr)
            · exact h9.trans (by gcongr)
        _ ≤ C * (1 + (c * δ)⁻¹) * 2 ^ 2 + C * (8 * B) * (1 + (c * δ)⁻¹) := by
            have h12 : 0 ≤ (c * δ)⁻¹ := by positivity
            exact add_le_add_right (le_mul_of_one_le_right (by positivity) (by linarith)) _
        _ = _ := by ring
  · have h4 := norm_snd_inverse_le (hv δ) h1 (hv0 δ) h3 (t, 0)
    rw [norm_zero, mul_zero, norm_le_zero_iff] at h4
    have h5 : ψ δ (t, 0) = ((ψ δ (t, 0)).1, 0) := Prod.ext rfl h4
    rw [h5, h.2]

end EmbeddedContact.Flat
