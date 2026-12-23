import Canon.Lemmas.AndersenKashaev.Line
import Canon.Lemmas.StateIntegral.Inversion

/-!
# The jump of the logarithm of the quantum dilogarithm across the origin

For a complex parameter `b` with positive real part, the line integrals of the kernel at heights
`c` and `-c` differ by the residue at the origin, a quadratic polynomial in the argument, and the
integral does not depend on the positive height.
-/

open MeasureTheory Filter Topology Asymptotics
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The principal part at the origin of the kernel. -/
def principalPart (b z w : ℂ) : ℂ :=
  1 / (4 * w ^ 3) + -Complex.I * z / 2 / w ^ 2 +
    (-z ^ 2 / 2 - (b ^ 2 + (b ^ 2)⁻¹) / 24) / w

/-- The kernel minus its principal part is bounded near zero. -/
theorem kernel_sub_principalPart_isBigO_one {b : ℂ} (hb : b ≠ 0) (z : ℂ) :
    (fun w => kernel b z w - principalPart b z w) =O[𝓝[≠] 0] fun _ => (1 : ℂ) := by
  have hi : b⁻¹ ≠ 0 := inv_ne_zero hb
  set q : ℂ → ℂ := fun w => 1 + -2 * Complex.I * z * w +
    (-2 * z ^ 2 - (b ^ 2 + (b ^ 2)⁻¹) / 6) * w ^ 2 with hq
  set u : ℂ → ℂ := fun w => -2 * Complex.I * z * w with hu
  set S : ℂ → ℂ := fun w => Complex.sinh (b * w) with hS
  set T : ℂ → ℂ := fun w => Complex.sinh (b⁻¹ * w) with hT
  have hmul : ∀ a : ℂ, (fun w : ℂ => a * w) =O[𝓝 0] fun w => w := fun a =>
    (isBigO_refl _ _).const_mul_left a
  have tends : ∀ a : ℂ, Tendsto (fun w : ℂ => a * w) (𝓝 0) (𝓝 0) := fun a =>
    (by fun_prop : Continuous fun w : ℂ => a * w).tendsto' 0 0 (mul_zero a)
  have he : ∀ a : ℂ, (fun w : ℂ => Complex.sinh (a * w) - (a * w + (a * w) ^ 3 / 6))
      =O[𝓝 0] fun w => w ^ 4 := fun a =>
    (StateIntegral.sinh_sub_cubic_isBigO.comp_tendsto (tends a)).trans ((hmul a).pow 4)
  have hexp : (fun w : ℂ => Complex.exp (u w) - (1 + u w + u w ^ 2 / 2))
      =O[𝓝 0] fun w => w ^ 3 :=
    (StateIntegral.exp_sub_quadratic_isBigO.comp_tendsto (tends _)).trans ((hmul _).pow 3)
  have hbdd : ∀ f : ℂ → ℂ, Continuous f → f =O[𝓝 0] fun _ => (1 : ℂ) := fun f hf =>
    (hf.tendsto 0).isBigO_one ℂ
  have hN : (fun w => Complex.exp (u w) * w ^ 2 - S w * T w * q w) =O[𝓝 0] fun w => w ^ 5 := by
    set R : ℂ → ℂ := fun w => (b * w + (b * w) ^ 3 / 6)
    set R' : ℂ → ℂ := fun w => (b⁻¹ * w + (b⁻¹ * w) ^ 3 / 6)
    have h1 : (fun w => (Complex.exp (u w) - (1 + u w + u w ^ 2 / 2)) * w ^ 2)
        =O[𝓝 0] fun w => w ^ 5 := by
      exact (hexp.mul (isBigO_refl (fun w : ℂ => w ^ 2) _)).congr_right fun w => by ring
    have h2 : (fun w => (1 + u w + u w ^ 2 / 2) * w ^ 2 - R w * R' w * q w)
        =O[𝓝 0] fun w => w ^ 5 := by
      set s : ℂ := b ^ 2 / 6 + (b⁻¹) ^ 2 / 6
      refine IsBigO.congr_left (f₁ := fun w => w ^ 5 *
        (-((s + w ^ 2 / 36) * (-2 * Complex.I * z)) -
          w * (1 / 36 + (s + w ^ 2 / 36) * (-2 * z ^ 2 - (b ^ 2 + (b ^ 2)⁻¹) / 6))))
        ?_ fun w => ?_
      · simpa using (isBigO_refl (fun w : ℂ => w ^ 5) _).mul (hbdd _ (by fun_prop))
      · simp only [R, R', hq, hu, s]
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
    have h3 : (fun w => (S w - R w) * T w * q w) =O[𝓝 0] fun w => w ^ 5 := by
      simpa [← pow_succ] using
        ((he b).mul (StateIntegral.isBigO_sinh_mul_id b⁻¹)).mul (hbdd q (by fun_prop))
    have h4 : (fun w => R w * (T w - R' w) * q w) =O[𝓝 0] fun w => w ^ 5 := by
      have hR : R =O[𝓝 0] fun w => w := by
        have := (isBigO_refl (fun w : ℂ => w) (𝓝 0)).mul
          (hbdd (fun w => b + b ^ 3 * w ^ 2 / 6) (by fun_prop))
        simp only [mul_one] at this
        exact this.congr_left fun w => by simp only [R]; ring
      simpa [← pow_succ'] using (hR.mul (he b⁻¹)).mul (hbdd q (by fun_prop))
    exact (((h1.add h2).sub h3).sub h4).congr_left fun w => by ring
  have hD : (fun w : ℂ => w ^ 5) =O[𝓝 0] fun w => 4 * S w * T w * w ^ 3 := by
    have := (((StateIntegral.isBigO_id_sinh_mul hb).mul (StateIntegral.isBigO_id_sinh_mul hi)).mul
      (isBigO_refl (fun w : ℂ => w ^ 3) (𝓝 0))).const_mul_right (c := (4 : ℂ)) (by norm_num)
    refine this.congr (fun w => by ring) (fun w => by simp only [hS, hT]; ring)
  have hH : ∀ᶠ w in 𝓝[≠] (0 : ℂ), kernel b z w - principalPart b z w =
      (Complex.exp (u w) * w ^ 2 - S w * T w * q w) * (4 * S w * T w * w ^ 3)⁻¹ := by
    have hz : ∀ᶠ w in 𝓝[≠] (0 : ℂ), S w ≠ 0 ∧ T w ≠ 0 := by
      have aux : ∀ a : ℂ, a ≠ 0 → ∀ᶠ w in 𝓝[≠] (0 : ℂ), Complex.sinh (a * w) ≠ 0 := fun a ha => by
        filter_upwards
          [(StateIntegral.isBigO_id_sinh_mul ha).eq_zero_imp.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with w h hw h0
        exact hw (h h0)
      exact (aux b hb).and (aux b⁻¹ hi)
    filter_upwards [hz, self_mem_nhdsWithin] with w ⟨hs, ht⟩ hw
    have hw' : w ≠ 0 := hw
    have e : w / b = b⁻¹ * w := div_eq_inv_mul _ _
    simp only [kernel, principalPart, hS, hT, hq, hu] at hs ht ⊢
    rw [e]
    generalize Complex.sinh (b * w) = σ at hs ⊢
    generalize Complex.sinh (b⁻¹ * w) = τ at ht ⊢
    field_simp
    ring
  refine IsBigO.congr' ?_ (hH.mono fun _ h => h.symm) .rfl
  have h5 : (fun w : ℂ => (4 * S w * T w * w ^ 3)⁻¹) =O[𝓝[≠] 0] fun w => (w ^ 5)⁻¹ :=
    (hD.mono nhdsWithin_le_nhds).inv_rev
      (eventually_nhdsWithin_of_forall fun w hw h => absurd h (pow_ne_zero 5 hw))
  refine ((hN.mono nhdsWithin_le_nhds).mul h5).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact mul_inv_cancel₀ (pow_ne_zero 5 hw)

/-- The residue computation: the kernel integrated above minus below the origin. -/
theorem integral_kernel_sub_neg_height {b : ℂ} {c : ℝ} (hb : 0 < b.re) (hc : IsHeight b c)
    (hc0 : 0 < c) {z : ℂ} (hz : |z.im| < width b / 2) :
    (∫ t : ℝ, kernel b z (t + c * Complex.I)) -
        ∫ t : ℝ, kernel b z (t + (-c : ℝ) * Complex.I) =
      π * Complex.I * z ^ 2 + π * Complex.I * (b ^ 2 + (b ^ 2)⁻¹) / 12 := by
  set f : ℂ → ℂ := fun w => kernel b z w - 1 / (4 * w ^ 3) with hf
  set a₁ : ℂ := -z ^ 2 / 2 - (b ^ 2 + (b ^ 2)⁻¹) / 24 with ha₁
  have hd : ∀ w : ℂ, w ≠ 0 → |w.im| ≤ c → DifferentiableAt ℂ f w := fun w hw hy => by
    obtain ⟨-, h1, h2⟩ := hc
    rw [abs_of_pos hc0] at h1 h2
    exact (differentiableAt_kernel hb z hw (hy.trans_lt h1) (hy.trans_lt h2)).sub
      (by fun_prop (disch := simp [hw]))
  have hH : ∀ w : ℂ, kernel b z w - principalPart b z w =
      f w - a₁ / (w - 0) - -Complex.I * z / 2 / (w - 0) ^ 2 := fun w => by
    simp only [hf, principalPart, ← ha₁, sub_zero]
    ring
  have hpun : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ
      (fun w => kernel b z w - principalPart b z w) w := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hc0)] with w hw hwc
    have hw0 : w ≠ 0 := hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hH)
    exact ((hd w hw0 ((Complex.abs_im_le_norm w).trans (mem_ball_zero_iff.1 hwc).le)).sub
      (by fun_prop (disch := simp [hw0]))).sub (by fun_prop (disch := simp [hw0]))
  have hlim := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hpun
    (((kernel_sub_principalPart_isBigO_one (ne_zero_of_re_pos hb) z).sub
      (isBigO_const_one ℂ _ _)).isBoundedUnder_le)
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_kernel hb hz c
  have hI : ∀ d : ℝ, IsHeight b d → Integrable fun t : ℝ => f (t + d * Complex.I) := fun d hd' =>
    (integrable_kernel hb hd' hz).sub (StateIntegral.integral_line_inv_pow_three hd'.1).1
  have key := Complex.integral_lineDiff_eq_sum_residues (f := f) (a := -c) (b := c)
    (S := {0}) (c := fun _ => a₁) (d := fun _ => -Complex.I * z / 2)
    (by linarith) (fun p hp => by simp [Finset.mem_singleton.1 hp, hc0])
    (fun w hw hw0 => hd w (by simpa using hw0) (abs_le.2 hw))
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      exact ⟨_, hlim.congr hH⟩)
    (hI (-c) hc.neg) (hI c hc) (B := fun R => B R + 1 / (4 * R))
    (by simpa using hB.add (tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)) :
        Tendsto (fun R : ℝ => (1 : ℝ) / (4 * R)) atTop (𝓝 0)))
    (by
      filter_upwards [hbd, eventually_ge_atTop 1] with R hR hR1 y hy
      obtain ⟨p1, p2⟩ := hR y (abs_le.2 hy)
      have hR0 : 0 < R := by linarith
      have h3 : ∀ w : ℂ, |w.re| = R → ‖1 / (4 * w ^ 3)‖ ≤ 1 / (4 * R) := fun w hw => by
        have hRw : R ≤ ‖w‖ := hw ▸ Complex.abs_re_le_norm w
        simp only [norm_div, norm_one, norm_mul, norm_pow, RCLike.norm_ofNat]
        refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact hRw.trans (le_self_pow₀ (hR1.trans hRw) (by norm_num))
      exact ⟨(norm_sub_le _ _).trans (add_le_add p1 (h3 _ (by simp [abs_of_pos hR0]))),
        (norm_sub_le _ _).trans (add_le_add p2 (h3 _ (by simp [abs_of_pos hR0])))⟩)
  simp only [hf, Finset.sum_singleton,
    integral_sub (integrable_kernel hb hc hz)
      (StateIntegral.integral_line_inv_pow_three hc.1).1,
    integral_sub (integrable_kernel hb hc.neg hz)
      (StateIntegral.integral_line_inv_pow_three hc.neg.1).1,
    (StateIntegral.integral_line_inv_pow_three hc.1).2,
    (StateIntegral.integral_line_inv_pow_three hc.neg.1).2, sub_zero]
    at key
  rw [ha₁] at key
  linear_combination -key

/-- Two positive admissible heights give the same integral of the kernel. -/
theorem integral_kernel_height_eq {b : ℂ} {c c' : ℝ} (hb : 0 < b.re) (hc : IsHeight b c)
    (h0 : 0 < c) (hc' : IsHeight b c') (h0' : 0 < c') {z : ℂ} (hz : |z.im| < width b / 2) :
    ∫ t : ℝ, kernel b z (t + c * Complex.I) = ∫ t : ℝ, kernel b z (t + c' * Complex.I) := by
  wlog h : c < c' generalizing c c'
  · rcases (not_lt.1 h).lt_or_eq with h | h
    · exact (this hc' h0' hc h0 h).symm
    · rw [h]
  have h' : IsHeight b c' := hc'
  obtain ⟨-, h1, h2⟩ := hc'
  rw [abs_of_pos h0'] at h1 h2
  obtain ⟨B, hB, hbd⟩ := exists_tendsto_bound_kernel hb hz c'
  have key := Complex.integral_lineDiff_eq_sum_residues (f := kernel b z) (S := ∅)
    (c := fun _ => 0) (d := fun _ => 0) h (by simp) (fun w hw _ => by
      have hw0 : 0 < w.im := h0.trans_le hw.1
      refine differentiableAt_kernel hb z (fun e => by simp [e] at hw0) ?_ ?_
      · rw [abs_of_pos hw0]; exact hw.2.trans_lt h1
      · rw [abs_of_pos hw0]; exact hw.2.trans_lt h2)
    (by simp) (integrable_kernel hb hc hz) (integrable_kernel hb h' hz) hB
    (hbd.mono fun R hR y hy => hR y (abs_le.2 ⟨by linarith [hy.1], hy.2⟩))
  simpa [sub_eq_zero] using key

end AndersenKashaev
