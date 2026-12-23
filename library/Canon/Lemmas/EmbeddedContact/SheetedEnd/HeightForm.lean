/-
Distances between the values of a holomorphic curve near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.BaseStructure
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Slopes

/-!
# Slopes of two values

Let `δ` be the difference of two values of a holomorphic curve near a closed orbit. Up to terms of
lower order the structure carries the differential of `log |δ|` to minus that of the argument of
`δ`.

## Main definition

* `EmbeddedContact.Ends.heightForm K p`: the differential of the height, composed with the
  structure.

## Main results

* `EmbeddedContact.Ends.IsFibredTube.exists_slope_sub`: the equation for the logarithm of `δ`.
* `EmbeddedContact.Ends.IsTubeStructure.exists_fderiv_heightForm_le`: the form is nearly closed.
-/

open Complex Filter Topology Function EmbeddedContact.Flat
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The form that the structure makes from the differential of the height. -/
def heightForm (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).comp ((K p).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)))

theorem heightForm_apply (p : ℝ × ℂ) (v : ℝ × ℝ) :
    heightForm K p v = (K p (v.1, v.2, 0)).1 := rfl

/-- The inequality between the components of the logarithmic derivative of a distance. -/
theorem jensen_inequality {ls lt ws wt α μ γ e₁ e₂ e B : ℝ} (hB : 1 ≤ B)
    (h : α ^ 2 + μ * γ = -1) (hμ0 : 0 < μ) (hμ : μ ≤ B) (hγ : -B ≤ γ)
    (h₁ : α * ls + μ * lt = -ws + e₁) (h₂ : γ * ls - α * lt = -wt + e₂) (he₁ : |e₁| ≤ e)
    (he₂ : |e₂| ≤ e) :
    (ls ^ 2 + ws ^ 2 + lt ^ 2 + wt ^ 2) / (4 * B) - 4 * B * e ^ 2 ≤ ls * wt - lt * ws := by
  have hγ0 : γ < 0 := by
    by_contra hγ0
    nlinarith [mul_nonneg hμ0.le (not_lt.1 hγ0), sq_nonneg α]
  have hB0 : 0 < B := by linarith
  have he1 : e₁ ^ 2 ≤ e ^ 2 := sq_le_sq' (abs_le.1 he₁).1 (abs_le.1 he₁).2
  have he2 : e₂ ^ 2 ≤ e ^ 2 := sq_le_sq' (abs_le.1 he₂).1 (abs_le.1 he₂).2
  set Q := -γ * ls ^ 2 + 2 * α * ls * lt + μ * lt ^ 2 with hQ
  have h3 : (μ - γ) * Q = ls ^ 2 + lt ^ 2 + (wt - e₂) ^ 2 + (ws - e₁) ^ 2 := by
    rw [hQ, show wt - e₂ = -(γ * ls - α * lt) by linarith,
      show ws - e₁ = -(α * ls + μ * lt) by linarith]
    linear_combination (-ls ^ 2 - lt ^ 2) * h
  have h4 : ls * wt - lt * ws = Q + ls * e₂ - lt * e₁ := by
    rw [hQ, show wt = e₂ - (γ * ls - α * lt) by linarith,
      show ws = e₁ - (α * ls + μ * lt) by linarith]
    ring
  have h5 : ls ^ 2 + lt ^ 2 + (wt - e₂) ^ 2 + (ws - e₁) ^ 2 ≤ 2 * B * Q := by
    have hQ0 : 0 ≤ Q := by
      have : 0 ≤ (μ - γ) * Q := by rw [h3]; positivity
      exact nonneg_of_mul_nonneg_right this (by linarith)
    rw [← h3]
    gcongr
    linarith
  rw [h4, div_sub' (by positivity), div_le_iff₀ (by positivity)]
  have h6 : 0 ≤ (ls + 2 * B * e₂) ^ 2 := sq_nonneg _
  have h7 : 0 ≤ (lt - 2 * B * e₁) ^ 2 := sq_nonneg _
  have h8 : 0 ≤ (wt - 2 * e₂) ^ 2 := sq_nonneg _
  have h9 : 0 ≤ (ws - 2 * e₁) ^ 2 := sq_nonneg _
  have h10 : 0 ≤ B ^ 2 * (e ^ 2 - e₁ ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have h11 : 0 ≤ B ^ 2 * (e ^ 2 - e₂ ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have h12 : e ^ 2 ≤ B ^ 2 * e ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hB)
  nlinarith

/-- The equation of a complex slope. -/
theorem IsFibredTube.apply_slope (hK : IsFibredTube K) {p : ℝ × ℂ} {L : ℝ × ℝ →L[ℝ] ℂ}
    (h : IsComplexSlope K p L) (v : ℝ × ℝ) :
    L ((K p (v.1, v.2, 0)).1, (K p (v.1, v.2, 0)).2.1) = (K p (v.1, v.2, 0)).2.2 + I * L v := by
  obtain ⟨w, hw⟩ := h v
  have h1 : K p (v.1, v.2, L v) = K p (v.1, v.2, 0) + (0, 0, I * L v) := by
    rw [← hK.apply_fibre, ← map_add]
    simp
  rw [h1] at hw
  have h2 : w = ((K p (v.1, v.2, 0)).1, (K p (v.1, v.2, 0)).2.1) := by
    have h3 := congrArg (·.1) hw
    have h4 := congrArg (·.2.1) hw
    ext
    · simpa using h3.symm
    · simpa using h4.symm
  simpa [← h2] using (congrArg (·.2.2) hw).symm

/-- A linear map on the plane is bounded by its values at the two unit vectors. -/
theorem norm_le_add_norm (L : ℝ × ℝ →L[ℝ] ℂ) : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  have h1 : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  calc ‖L v‖ ≤ ‖v.1‖ * ‖L (1, 0)‖ + ‖v.2‖ * ‖L (0, 1)‖ := by
        rw [h1, ← norm_smul, ← norm_smul]
        exact norm_add_le _ _
    _ ≤ ‖v‖ * ‖L (1, 0)‖ + ‖v‖ * ‖L (0, 1)‖ := by
        gcongr
        · exact norm_fst_le v
        · exact norm_snd_le v
    _ = _ := by ring

/-- The structure is Lipschitz across the cylinder over the orbit. -/
theorem IsTubeStructure.exists_norm_sub_le_of_norm_le (hK : IsTubeStructure K) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (θ : ℝ) (z z' : ℂ), ‖z‖ ≤ r → ‖z'‖ ≤ r →
      ‖K (θ, z) - K (θ, z')‖ ≤ C * ‖z - z'‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_le_of_norm_le one_pos
    (contDiff_fibreDeriv hK.contDiff).continuous (fibreDeriv_periodic hK.periodic) r
  refine ⟨C, hC.le, fun θ z z' hz hz' => ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun w => K (θ, w))
    (s := Metric.closedBall 0 r)
    (fun w _ => (hK.contDiff.comp (contDiff_prodMk_right θ)).differentiable (by simp) w)
    (fun w hw => h θ w (by simpa using hw)) (convex_closedBall _ _)
    (by simpa using hz') (by simpa using hz)

/-- The structure on the plane of height and angle in coordinates. -/
theorem IsFibredTube.exists_base (hK : IsFibredTube K) (p : ℝ × ℂ) : ∃ (α μ γ : ℝ) (b₁ b₂ : ℂ),
    K p (1, 0, 0) = (α, μ, b₁) ∧ K p (0, 1, 0) = (γ, -α, b₂) ∧ α ^ 2 + μ * γ = -1 ∧ 0 < μ := by
  obtain ⟨⟨α, μ, b₁⟩, hp₁⟩ : ∃ u, K p (1, 0, 0) = u := ⟨_, rfl⟩
  obtain ⟨⟨γ, ν, b₂⟩, hp₂⟩ : ∃ u, K p (0, 1, 0) = u := ⟨_, rfl⟩
  have hμ : 0 < μ := by simpa [baseStructure_apply, hp₁] using hK.baseStructure_one_im_pos p
  have h1 : K p (α, μ, b₁) = α • (α, μ, b₁) + μ • (γ, ν, b₂) + (0, 0, I * b₁) := by
    have : ((α, μ, b₁) : ℝ × ℝ × ℂ) = α • (1, 0, 0) + μ • (0, 1, 0) + (0, 0, b₁) := by
      ext <;> simp
    conv_lhs => rw [this, map_add, map_add, map_smul, map_smul, hp₁, hp₂, hK.apply_fibre]
  rw [← hp₁, hK.apply_apply, hp₁] at h1
  have h2 : α * α + μ * γ = -1 := by simpa using (congrArg (·.1) h1).symm
  have h3 : α * μ + μ * ν = 0 := by simpa using (congrArg (·.2.1) h1).symm
  have h4 : ν = -α := by
    have : μ * (α + ν) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hμ.ne']
  exact ⟨α, μ, γ, b₁, b₂, hp₁, h4 ▸ hp₂, by rw [sq, h2], hμ⟩

/-- The logarithmic derivative of the distance of two values. -/
theorem IsFibredTube.exists_slope_sub (hK : IsFibredTube K) (r : ℝ) : ∃ C c, 0 ≤ C ∧ 0 < c ∧
    ∀ (θ : ℝ) (z z' : ℂ) (L L' : ℝ × ℝ →L[ℝ] ℂ), ‖z‖ ≤ r → ‖z'‖ ≤ r → z ≠ z' →
      IsComplexSlope K (θ, z) L → IsComplexSlope K (θ, z') L' →
      |((L - L') (0, 1) / (z - z')).im +
        ((L - L') (1, 0) / (z - z')).re * heightForm K (θ, z) (0, 1) -
        ((L - L') (0, 1) / (z - z')).re * heightForm K (θ, z) (1, 0)| ≤ C * (1 + ‖L'‖) ∧
      c * (‖L - L'‖ / ‖z - z'‖) ^ 2 - C * (1 + ‖L'‖) ^ 2 ≤
        ((L - L') (1, 0) / (z - z')).re * ((L - L') (0, 1) / (z - z')).im -
        ((L - L') (0, 1) / (z - z')).re * ((L - L') (1, 0) / (z - z')).im := by
  obtain ⟨B', hB', hB⟩ := exists_norm_le_of_norm_le one_pos hK.contDiff.continuous hK.periodic r
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_norm_sub_le_of_norm_le r
  set B := max B' 1
  have hB1 : 1 ≤ B := le_max_right _ _
  refine ⟨C₂ + 4 * B * C₂ ^ 2, 1 / (8 * B), by positivity, by positivity,
    fun θ z z' L L' hz hz' hzz' hL hL' => ?_⟩
  have hδ : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hzz')
  obtain ⟨α, μ, γ, b₁, b₂, hp₁, hp₂, hdet, hμ0⟩ := hK.exists_base (θ, z)
  have hv (v : ℝ × ℝ × ℂ) (hv : ‖v‖ ≤ 1) : ‖K (θ, z) v‖ ≤ B :=
    ((K (θ, z)).unit_le_opNorm v hv).trans ((hB θ z hz).trans (le_max_left _ _))
  have hμ : μ ≤ B := by
    have h1 := hv (1, 0, 0) (by simp [Prod.norm_def])
    rw [hp₁] at h1
    exact (le_abs_self μ).trans (((norm_fst_le _).trans (norm_snd_le _)).trans h1)
  have hγ : -B ≤ γ := by
    have h1 := hv (0, 1, 0) (by simp [Prod.norm_def])
    rw [hp₂] at h1
    exact (abs_le.1 ((norm_fst_le _).trans h1)).1
  have hE (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖(L - L') ((K (θ, z) (v.1, v.2, 0)).1,
      (K (θ, z) (v.1, v.2, 0)).2.1) - I * (L - L') v‖ ≤ C₂ * ‖z - z'‖ * (1 + ‖L'‖) := by
    set u := K (θ, z) (v.1, v.2, 0) with hu
    set u' := K (θ, z') (v.1, v.2, 0) with hu'
    have h6 : ‖u - u'‖ ≤ C₂ * ‖z - z'‖ := by
      have h7 := ContinuousLinearMap.le_of_opNorm_le _ (h₂ θ z z' hz hz') (v.1, v.2, 0)
      refine h7.trans (mul_le_of_le_one_right (by positivity) ?_)
      simpa [Prod.norm_def] using hv
    have h7 : (L - L') (u.1, u.2.1) - I * (L - L') v =
        (u - u').2.2 - L' ((u - u').1, (u - u').2.1) := by
      have h8 := hK.apply_slope hL v
      have h9 := hK.apply_slope hL' v
      rw [← hu] at h8
      rw [← hu'] at h9
      have h10 : L' ((u - u').1, (u - u').2.1) = L' (u.1, u.2.1) - L' (u'.1, u'.2.1) := by
        rw [← map_sub]
        simp
      rw [h10, h9, sub_apply, h8, sub_apply]
      simp only [Prod.snd_sub]
      ring
    rw [h7]
    calc _ ≤ ‖(u - u').2.2‖ + ‖L'‖ * ‖((u - u').1, (u - u').2.1)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact L'.le_opNorm _)
      _ ≤ ‖u - u'‖ + ‖L'‖ * ‖u - u'‖ := by
          gcongr
          · exact (norm_snd_le _).trans (norm_snd_le _)
          · exact max_le (norm_fst_le (u - u'))
              ((norm_fst_le (u - u').2).trans (norm_snd_le (u - u')))
      _ = ‖u - u'‖ * (1 + ‖L'‖) := by ring
      _ ≤ _ := by gcongr
  have hD (a b : ℝ) : (L - L') (a, b) = a * (L - L') (1, 0) + b * (L - L') (0, 1) := by
    rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hE₁ := hE (1, 0) (by simp [Prod.norm_def])
  have hE₂ := hE (0, 1) (by simp [Prod.norm_def])
  simp only [hp₁, hp₂] at hE₁ hE₂
  rw [hD] at hE₁ hE₂
  set D₁ := (L - L') (1, 0) with hD₁
  set D₂ := (L - L') (0, 1) with hD₂
  have hdiv {w : ℂ} (hw : ‖w‖ ≤ C₂ * ‖z - z'‖ * (1 + ‖L'‖)) :
      |(w / (z - z')).re| ≤ C₂ * (1 + ‖L'‖) := by
    refine (abs_re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ hδ]
    linarith
  have e₁ : α * (D₁ / (z - z')).re + μ * (D₂ / (z - z')).re =
      -(D₁ / (z - z')).im + ((α * D₁ + μ * D₂ - I * D₁) / (z - z')).re := by
    rw [sub_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    simp
  have e₂ : γ * (D₁ / (z - z')).re - α * (D₂ / (z - z')).re =
      -(D₂ / (z - z')).im + ((γ * D₁ + (-α : ℝ) * D₂ - I * D₂) / (z - z')).re := by
    rw [sub_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    simp
    ring
  have hL0 := norm_nonneg L'
  have hform : heightForm K (θ, z) (0, 1) = γ ∧ heightForm K (θ, z) (1, 0) = α := by
    simp [heightForm_apply, hp₁, hp₂]
  constructor
  · rw [hform.1, hform.2]
    have h6 := hdiv hE₂
    have h7 : (D₂ / (z - z')).im + (D₁ / (z - z')).re * γ - (D₂ / (z - z')).re * α =
        ((γ * D₁ + (-α : ℝ) * D₂ - I * D₂) / (z - z')).re := by linarith
    rw [h7]
    exact h6.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · have h6 := jensen_inequality hB1 hdet hμ0 hμ hγ e₁ e₂ (hdiv hE₁) (hdiv hE₂)
    have h7 : (‖L - L'‖ / ‖z - z'‖) ^ 2 ≤ 2 * ((D₁ / (z - z')).re ^ 2 + (D₁ / (z - z')).im ^ 2 +
        (D₂ / (z - z')).re ^ 2 + (D₂ / (z - z')).im ^ 2) := by
      have h8 (w : ℂ) : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]
        ring
      have h9 : ‖L - L'‖ / ‖z - z'‖ ≤ ‖D₁ / (z - z')‖ + ‖D₂ / (z - z')‖ := by
        rw [norm_div, norm_div, ← add_div]
        gcongr
        exact norm_le_add_norm _
      rw [add_assoc, h8, h8]
      calc _ ≤ (‖D₁ / (z - z')‖ + ‖D₂ / (z - z')‖) ^ 2 := by gcongr
        _ ≤ _ := add_sq_le
    refine le_trans ?_ h6
    refine sub_le_sub ?_ ?_
    · rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · nlinarith [mul_nonneg hC₂ (sq_nonneg (1 + ‖L'‖))]

theorem IsTubeStructure.contDiff_heightForm (hK : IsTubeStructure K) :
    ContDiff ℝ ∞ (heightForm K) :=
  contDiff_const.clm_comp (hK.contDiff.clm_comp contDiff_const)

/-- The form made from the differential of the height is constant on the orbit. -/
theorem IsTubeStructure.exists_fderiv_heightForm_le (hK : IsTubeStructure K) (r : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (θ : ℝ) (z : ℂ), ‖z‖ ≤ r → ‖heightForm K (θ, z)‖ ≤ C ∧ ∀ (f' : ℝ × ℝ →L[ℝ] ℂ),
      |fderiv ℝ (heightForm K) (θ, z) (0, f' (1, 0)) (0, 1) -
        fderiv ℝ (heightForm K) (θ, z) (1, f' (0, 1)) (1, 0)| ≤ C * (‖z‖ + ‖f'‖) := by
  have hd := hK.contDiff_heightForm
  have hp (θ : ℝ) (z : ℂ) : heightForm K (θ + 1, z) = heightForm K (θ, z) := by
    ext <;> simp [heightForm_apply, hK.periodic]
  have hd' : ContDiff ℝ ∞ (fderiv ℝ (heightForm K)) := hd.fderiv_right (by simp)
  have hp' (θ : ℝ) (z : ℂ) : fderiv ℝ (heightForm K) (θ + 1, z) =
      fderiv ℝ (heightForm K) (θ, z) := by
    have h1 : heightForm K = fun p => heightForm K (p + (1, 0)) := funext fun p => by
      rw [show p + (1, 0) = (p.1 + 1, p.2) by ext <;> simp, hp]
    conv_rhs => rw [h1, fderiv_comp_add_right]
    simp
  have hN : ContDiff ℝ ∞ fun p => fderiv ℝ (heightForm K) p (1, 0) := hd'.clm_apply contDiff_const
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_le_of_norm_le one_pos hd.continuous hp r
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_le_of_norm_le one_pos hd'.continuous hp' r
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_le_of_norm_le one_pos (contDiff_fibreDeriv hN).continuous
    (fibreDeriv_periodic fun θ z => by rw [hp']) r
  have h4 (θ : ℝ) : fderiv ℝ (heightForm K) (θ, 0) (1, 0) = 0 := by
    have h1 : HasDerivAt (heightForm K ∘ fun t => (t, (0 : ℂ)))
        (fderiv ℝ (heightForm K) (θ, 0) (1, 0)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun t => (t, (0 : ℂ))) θ
        (hd.differentiable (by simp) (θ, 0)).hasFDerivAt
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))
    have h2 : (heightForm K ∘ fun t => (t, (0 : ℂ))) = fun _ => heightForm K (0, 0) := by
      funext t
      have h3 (t : ℝ) : K (t, 0) (0, 1, 0) = -(1, 0, 0) := by
        rw [← hK.apply_height t, hK.apply_apply]
      ext <;> simp [heightForm_apply, hK.apply_height, h3]
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const θ _)
  have h5 (θ : ℝ) (z : ℂ) (hz : ‖z‖ ≤ r) : ‖fderiv ℝ (heightForm K) (θ, z) (1, 0)‖ ≤ C₃ * ‖z‖ := by
    have h6 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Metric.closedBall 0 r)
      (f := fun w => fderiv ℝ (heightForm K) (θ, w) (1, 0)) (x := 0) (y := z)
      (fun w _ => (hN.comp (contDiff_prodMk_right θ)).differentiable (by simp) w)
      (fun w hw => h₃ θ w (by simpa using hw)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self ((norm_nonneg z).trans hz)) (by simpa using hz)
    simpa only [h4, sub_zero] using h6
  refine ⟨C₁ + 2 * C₂ + C₃, by positivity, fun θ z hz => ⟨(h₁ θ z hz).trans (by linarith),
    fun f' => ?_⟩⟩
  set A := fderiv ℝ (heightForm K) (θ, z)
  have h6 (w : ℂ) : ‖A (0, w)‖ ≤ C₂ * ‖w‖ := by
    have : ‖((0, w) : ℝ × ℂ)‖ = ‖w‖ := by simp [Prod.norm_def]
    exact (A.le_opNorm (0, w)).trans (by rw [this]; gcongr; exact h₂ θ z hz)
  have h7 : A (1, f' (0, 1)) = A (1, 0) + A (0, f' (0, 1)) := by
    rw [← map_add]
    simp
  have h8 (B : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : |B v| ≤ ‖B‖ := B.unit_le_opNorm v hv
  have h9 (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) : ‖f' v‖ ≤ ‖f'‖ := f'.unit_le_opNorm v hv
  calc _ ≤ |A (0, f' (1, 0)) (0, 1)| + |A (1, f' (0, 1)) (1, 0)| := abs_sub _ _
    _ ≤ ‖A (0, f' (1, 0))‖ + (‖A (1, 0)‖ + ‖A (0, f' (0, 1))‖) := by
        gcongr
        · exact h8 _ _ (by simp [Prod.norm_def])
        · rw [h7]
          exact (h8 _ _ (by simp [Prod.norm_def])).trans (norm_add_le _ _)
    _ ≤ C₂ * ‖f'‖ + (C₃ * ‖z‖ + C₂ * ‖f'‖) := by
        gcongr
        · exact (h6 _).trans (by gcongr; exact h9 _ (by simp [Prod.norm_def]))
        · exact h5 θ z hz
        · exact (h6 _).trans (by gcongr; exact h9 _ (by simp [Prod.norm_def]))
    _ ≤ _ := by
        have := norm_nonneg z
        have := norm_nonneg f'
        nlinarith

end EmbeddedContact.Ends
