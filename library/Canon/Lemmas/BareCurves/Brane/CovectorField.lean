/-
A field of covectors without zeros that is explicit near a knot.
-/
import Canon.Lemmas.BareCurves.SpaceTube
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A field of covectors

Near a knot with the orthonormal frame `N`, `N'` of its normal planes, the differential of the
coordinate in the direction of `-N` is a field of covectors.  It extends to a field without zeros on
three-space.

## Main results

* `BareCurves.exists_covectorField_ne`: the field.
-/

open KnotContact Set
open scoped ContDiff RealInnerProductSpace

namespace BareCurves

variable {K : SpaceKnot} {N N' : ℝ → Space}

/-- There is a field of covectors that is dual to `-N` near the knot, and that is nowhere zero and
nowhere opposite to a fixed vector `c`. -/
theorem exists_covectorField_ne (h : IsSpaceFrame K N N') : ∃ (ξ : Space → Space) (c : Space)
    (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ ξ ∧ c ≠ 0 ∧ (∀ x, ∀ s ≤ (0 : ℝ), ξ x ≠ s • c) ∧
    ∀ t c c', |c| < δ → |c'| < δ → let η := ξ (K 0 t + c • N t + c' • N' t)
      ⟪η, deriv (K 0) t + c • deriv N t + c' • deriv N' t⟫ = 0 ∧ ⟪η, N t⟫ = -1 ∧ ⟪η, N' t⟫ = 0 := by
  -- A unit vector that is no value of `N`.
  obtain ⟨e, he, heN⟩ : ∃ e : Space, ‖e‖ = 1 ∧ ∀ t, N t ≠ e := by
    obtain ⟨v, hv⟩ := NormalFrame.exists_forall_ne_smul (h.contDiff.1.of_le (m := 1) (by simp))
    have hv0 : v ≠ 0 := fun h0 => hv 0 0 (by rw [h0, zero_smul])
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hv0, fun t ht => hv ‖v‖ t ?_⟩
    rw [ht, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
  obtain ⟨δ₁, hδ₁, h1, h2⟩ := exists_tube_radius h
  obtain ⟨η, hη⟩ : ∃ η : ℝ × (Fin 2 → ℝ) → Space, η = fun q => tubeCovector K N N' q 0 ![-1, 0] :=
    ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂, h3⟩ : ∃ δ₂ > 0, ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ₂ → 0 < ‖η q‖ + ⟪η q, e⟫ := by
    have hd {f : ℝ → Space} (hf : ContDiff ℝ ∞ f) : Continuous (deriv f) :=
      (contDiff_infty_iff_deriv.1 hf).2.continuous
    have hp {f : ℝ → Space} (hf : f.Periodic (2 * Real.pi)) (t : ℝ) :
        deriv f (t + 2 * Real.pi) = deriv f t := by rw [← deriv_comp_add_const, funext hf]
    -- A continuous multiple of `η`.
    obtain ⟨D, hD⟩ : ∃ D : ℝ × (Fin 2 → ℝ) → ℝ,
      D = fun q => ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫ := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ × (Fin 2 → ℝ) → Space,
      κ = fun q => ⟪N q.1, tubeSpeed K N N' q⟫ • deriv (K 0) q.1 - D q • N q.1 := ⟨_, rfl⟩
    have hκη (q) (hq : 0 < D q) : κ q = D q • η q := by
      simp only [hκ, hη, tubeCovector, hD] at hq ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, neg_smul, one_smul,
        inner_neg_left, zero_sub, neg_neg]
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hq.ne', smul_neg]
      abel
    obtain ⟨δ₂, hδ₂, h3⟩ := ThinTube.exists_pos_forall_mem
      (Φ := fun q => ‖κ q‖ + ⟪κ q, e⟫) (U := Ioi 0) (by
        have h1 := hd (K.contDiff 0)
        have h2 := hd h.contDiff.1
        have h3 := hd h.contDiff.2
        have h4 := h.contDiff.1.continuous
        simp only [hκ, hD, tubeSpeed]
        fun_prop) (fun t x => by
        simp only [hκ, hD, tubeSpeed, hp (K.periodic 0), hp h.periodic.1, hp h.periodic.2,
          h.periodic.1 t]) isOpen_Ioi fun t => by
        have h4 : κ (t, 0) = -(‖deriv (K 0) t‖ ^ 2 • N t) := by
          simp [hκ, hD, tubeSpeed, (h.inner_deriv t).1]
        have h5 : ‖N t‖ = 1 := (h.orthonormal t).1 0
        have h6 := (inner_lt_one_iff_real_of_norm_eq_one h5 he).2 (heN t)
        have h7 := pow_pos (norm_pos_iff.2 (K.deriv_ne_zero 0 t)) 2
        rw [mem_Ioi, h4, norm_neg, norm_smul, h5, inner_neg_left, real_inner_smul_left, mul_one,
          Real.norm_of_nonneg h7.le]
        nlinarith
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ?_⟩
    have h4 : 0 < D q := hD ▸ h1 q (hq.trans_le (min_le_left _ _))
    have h5 := mem_Ioi.1 (h3 q.1 q.2 (hq.trans_le (min_le_right _ _)))
    rw [hκη q h4, norm_smul, Real.norm_of_nonneg h4.le, real_inner_smul_left, ← mul_add] at h5
    exact pos_of_mul_pos_right h5 h4.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ lt_min hδ₁ hδ₂
  replace h1 (q) (hq : ‖q.2‖ < δ) := (h1 q (hq.trans_le (hδ ▸ min_le_left _ _))).ne'
  replace h2 (q q') (hq : ‖q.2‖ < δ) (hq' : ‖q'.2‖ < δ) :=
    h2 q q' (hq.trans_le (hδ ▸ min_le_left _ _)) (hq'.trans_le (hδ ▸ min_le_left _ _))
  replace h3 (q) (hq : ‖q.2‖ < δ) := h3 q (hq.trans_le (hδ ▸ min_le_right _ _))
  let χ : ContDiffBump (0 : Fin 2 → ℝ) := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hηc (q) (hq : ‖q.2‖ < δ) : ContDiffAt ℝ ∞ η q := hη ▸
    (contDiffAt_tubeCovector h contDiffAt_id contDiffAt_const contDiffAt_const (h1 q hq)).snd
  have hχ : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => χ q.2 := χ.contDiff.comp contDiff_snd
  obtain ⟨ξ, hξ, hξG, hξe⟩ := exists_contDiff_of_tube h (by linarith : δ / 2 < δ) h1 h2
    (G := fun q => χ q.2 • η q + (1 - χ q.2) • e) (e := e)
    (fun q hq => (hχ.contDiffAt.smul (hηc q hq)).add
      ((contDiffAt_const.sub hχ.contDiffAt).smul contDiffAt_const))
    (fun t k x => by simp only [hη, (tube_add_int_mul h t k x).2.2])
    fun q hq _ => by
      rw [χ.zero_of_le_dist (by simpa using hq.le), zero_smul, zero_add, sub_zero, one_smul]
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
  have hes (s : ℝ) (hs : s ≤ 0) : e ≠ s • e := fun h0 => by
    have h4 : (1 - s) • e = 0 := by rw [sub_smul, one_smul, ← h0, sub_self]
    exact (smul_eq_zero.1 h4).elim (fun h5 => by linarith) he0
  refine ⟨ξ, e, δ / 3, by linarith, hξ, he0, fun x s hs => ?_, fun t c c' hc hc' => ?_⟩
  · by_cases hx : ∀ q, ‖q.2‖ < δ → tubeBase K N N' q ≠ x
    · rw [hξe x hx]
      exact hes s hs
    · push Not at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [hξG q hq]
      intro h0
      have h4 := h3 q hq
      obtain h5 | h5 := (χ.nonneg (x := q.2)).eq_or_lt
      · rw [← h5, zero_smul, zero_add, sub_zero, one_smul] at h0
        exact hes s hs h0
      · have h6 : ‖χ q.2 • η q‖ + ⟪χ q.2 • η q, e⟫ = 0 := by
          rw [show χ q.2 • η q = -((1 - χ q.2 - s) • e) by
            rw [sub_smul, ← h0]
            abel, norm_neg, norm_smul, he, inner_neg_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he,
            Real.norm_of_nonneg (by linarith [χ.le_one (x := q.2)])]
          ring
        rw [norm_smul, Real.norm_of_nonneg h5.le, real_inner_smul_left, ← mul_add] at h6
        exact (mul_pos h5 h4).ne' h6
  · have hq : ‖![c, c']‖ < δ / 3 :=
      (pi_norm_lt_iff (by linarith)).2 (Fin.forall_fin_two.2 ⟨hc, hc'⟩)
    have h4 : ξ (K 0 t + c • N t + c' • N' t) = η (t, ![c, c']) := by
      refine (hξG (t, ![c, c']) (hq.trans (by linarith))).trans ?_
      rw [χ.one_of_mem_closedBall (by simpa using hq.le), one_smul, sub_self, zero_smul, add_zero]
    have h5 := inner_tubeCovector h (t, ![c, c']) (h1 _ (hq.trans (by linarith))) 0 ![-1, 0]
    intro η'
    rw [show η' = _ from h4, hη]
    exact ⟨by simpa [tubeSpeed] using h5 (1, 0), by simpa using h5 (0, ![1, 0]),
      by simpa using h5 (0, ![0, 1])⟩

end BareCurves
