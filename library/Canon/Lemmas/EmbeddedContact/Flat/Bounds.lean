import Canon.Lemmas.EmbeddedContact.Flat.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Bounds for flattened functions

Let `H` be a smooth function on `ℝ × ℂ` of period `T` in the first variable, which vanishes on the
axis together with its derivative. The flattened functions of `H` vanish there to the second order,
and their difference from the quadratic part to the third, uniformly in `δ`.

## Main results

* `EmbeddedContact.Flat.exists_bounds`: the bounds.
-/

open Filter Set
open scoped ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact.Flat

section Fibre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the second variable. -/
def fibreDeriv (G : ℝ × ℂ → F) (p : ℝ × ℂ) : ℂ →L[ℝ] F :=
  fderiv ℝ (fun w => G (p.1, w)) p.2

/-- The derivative in the second variable of a smooth function is smooth. -/
theorem contDiff_fibreDeriv {G : ℝ × ℂ → F} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fibreDeriv G) :=
  ContDiff.fderiv (f := fun (p : ℝ × ℂ) w => G (p.1, w))
    (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd (by simp)

/-- The derivative in the second variable of a function periodic in the first one is periodic. -/
theorem fibreDeriv_periodic {T : ℝ} {G : ℝ × ℂ → F} (hG : ∀ t z, G (t + T, z) = G (t, z)) (t : ℝ)
    (z : ℂ) : fibreDeriv G (t + T, z) = fibreDeriv G (t, z) := by
  simp only [fibreDeriv, hG]

omit [NormedSpace ℝ F] in
/-- A periodic continuous function is bounded in tubes about the axis. -/
theorem exists_norm_le_of_norm_le {T : ℝ} (hT : 0 < T) {G : ℝ × ℂ → F} (hG : Continuous G)
    (hp : ∀ t z, G (t + T, z) = G (t, z)) (r : ℝ) :
    ∃ C, 0 < C ∧ ∀ t z, ‖z‖ ≤ r → ‖G (t, z)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_closedBall (0 : ℂ) r)
    |>.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨max C 1, by positivity, fun t z hz => ?_⟩
  obtain ⟨s, hs, h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => G (t, z))
    (fun t => hp t z) hT t
  exact h ▸ (hC _ ⟨Ico_subset_Icc_self hs, by simpa using hz⟩).trans (le_max_left _ _)

omit [NormedSpace ℝ F] in
/-- A periodic continuous function is bounded near the axis. -/
theorem exists_norm_le {T : ℝ} (hT : 0 < T) {G : ℝ × ℂ → F} (hG : Continuous G)
    (hp : ∀ t z, G (t + T, z) = G (t, z)) : ∃ C, 0 < C ∧ ∀ t z, ‖z‖ ≤ 1 → ‖G (t, z)‖ ≤ C :=
  exists_norm_le_of_norm_le hT hG hp 1

/-- A function that vanishes at zero is bounded by one power more than its derivative. -/
theorem norm_le_of_norm_fderiv_le {f : ℂ → F} (hf : Differentiable ℝ f) (h0 : f 0 = 0) {C : ℝ}
    {n : ℕ} (hC : 0 ≤ C) (h : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ f z‖ ≤ C * ‖z‖ ^ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ C * ‖z‖ ^ (n + 1) := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) (C := C * ‖z‖ ^ n)
    (s := Metric.closedBall 0 ‖z‖) (x := 0) (y := z) (fun w _ => hf w) (fun w hw => ?_)
    (convex_closedBall _ _) (by simp) (by simp)
  · rwa [h0, sub_zero, sub_zero, mul_assoc, ← pow_succ] at h1
  · have hw' : ‖w‖ ≤ ‖z‖ := by simpa using hw
    exact (h w (hw'.trans hz)).trans (by gcongr)

end Fibre

variable {T : ℝ} {H : ℝ × ℂ → ℝ}

/-- The quadratic part is half the second derivative. -/
theorem quadraticPart_eq_fibreDeriv (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :
    quadraticPart H p = fibreDeriv (fibreDeriv H) (p.1, 0) p.2 p.2 / 2 := by
  rw [quadraticPart, iteratedFDeriv_two_apply]
  rfl

/-- The derivative of the quadratic part is the second derivative of the function. -/
theorem hasFDerivAt_quadraticPart (hH : ContDiff ℝ ∞ H) (t : ℝ) (z : ℂ) :
    HasFDerivAt (fun w => quadraticPart H (t, w)) (fibreDeriv (fibreDeriv H) (t, 0) z) z := by
  let B := fibreDeriv (fibreDeriv H) (t, 0)
  have hs : ∀ v w, B v w = B w v :=
    ((hH.comp (contDiff_prodMk_right t)).contDiffAt (x := (0 : ℂ))).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  have h := ((B.hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id z)).const_mul (1 / 2 : ℝ)
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  · ext v
    change 1 / 2 * (B z v + B v z) = B z v
    rw [hs v z]
    ring
  · change quadraticPart H (t, w) = 1 / 2 * B w w
    rw [quadraticPart_eq_fibreDeriv]
    ring

/-- The derivative in the second variable vanishes with the derivative. -/
theorem fibreDeriv_eq_zero (hH : ContDiff ℝ ∞ H) (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) (t : ℝ) :
    fibreDeriv H (t, 0) = 0 := by
  have h := ((hH.differentiable (by simp)) (t, (0 : ℂ))).hasFDerivAt.comp 0
    (hasFDerivAt_prodMk_right t (0 : ℂ))
  rw [h1, ContinuousLinearMap.zero_comp] at h
  exact h.fderiv

/-- The bounds for the derivatives of the difference of `H` and its quadratic part. -/
theorem exists_taylor_bounds (hT : 0 < T) (hH : ContDiff ℝ ∞ H)
    (hp : ∀ t z, H (t + T, z) = H (t, z)) (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) : ∃ C, 0 < C ∧ ∀ t z, ‖z‖ ≤ 1 →
      ‖fibreDeriv (fibreDeriv H) (t, z)‖ ≤ C ∧
      ‖fibreDeriv H (t, z) - fibreDeriv (fibreDeriv H) (t, 0) z‖ ≤ C * ‖z‖ ^ 2 ∧
      |H (t, z) - quadraticPart H (t, z)| ≤ C * ‖z‖ ^ 3 := by
  have hH₁ := contDiff_fibreDeriv hH
  have hH₂ := contDiff_fibreDeriv hH₁
  have hp₁ := fibreDeriv_periodic hp
  have hp₂ := fibreDeriv_periodic hp₁
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_le hT hH₂.continuous hp₂
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_le hT (contDiff_fibreDeriv hH₂).continuous
    (fibreDeriv_periodic hp₂)
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × ℂ → F}
      (hG : ContDiff ℝ ∞ G) (t : ℝ) : Differentiable ℝ fun w => G (t, w) :=
    (hG.comp (contDiff_prodMk_right t)).differentiable (by simp)
  have h₄ : ∀ t z, ‖z‖ ≤ 1 → ‖fibreDeriv (fibreDeriv H) (t, z) -
      fibreDeriv (fibreDeriv H) (t, 0)‖ ≤ C₃ * ‖z‖ ^ 1 := fun t z hz =>
    norm_le_of_norm_fderiv_le (n := 0)
      (f := fun w => fibreDeriv (fibreDeriv H) (t, w) - fibreDeriv (fibreDeriv H) (t, 0))
      ((hd hH₂ t).sub_const _) (sub_self _) hC₃.le (fun w hw => by
        rw [fderiv_sub_const, pow_zero, mul_one]
        exact h₃ t w hw) hz
  have h₅ : ∀ t z, ‖z‖ ≤ 1 → ‖fibreDeriv H (t, z) - fibreDeriv (fibreDeriv H) (t, 0) z‖ ≤
      C₃ * ‖z‖ ^ 2 := fun t z hz =>
    norm_le_of_norm_fderiv_le (n := 1)
      (f := fun w => fibreDeriv H (t, w) - fibreDeriv (fibreDeriv H) (t, 0) w)
      ((hd hH₁ t).sub (ContinuousLinearMap.differentiable _)) (by
        rw [map_zero, sub_zero]
        exact fibreDeriv_eq_zero hH h1 t) hC₃.le (fun w hw => by
        rw [fderiv_fun_sub (hd hH₁ t w) (ContinuousLinearMap.differentiableAt _),
          ContinuousLinearMap.fderiv]
        exact h₄ t w hw) hz
  refine ⟨max C₂ C₃, by positivity, fun t z hz => ⟨(h₂ t z hz).trans (le_max_left _ _),
    (h₅ t z hz).trans (by gcongr; exact le_max_right _ _), ?_⟩⟩
  refine (norm_le_of_norm_fderiv_le (n := 2) (f := fun w => H (t, w) - quadraticPart H (t, w))
    ((hd hH t).sub fun w => (hasFDerivAt_quadraticPart hH t w).differentiableAt) ?_ hC₃.le
      (fun w hw => ?_) hz).trans (by gcongr; exact le_max_right _ _)
  · simp [h0, quadraticPart_eq_fibreDeriv]
  · rw [fderiv_fun_sub (hd hH t w) (hasFDerivAt_quadraticPart hH t w).differentiableAt,
      (hasFDerivAt_quadraticPart hH t w).fderiv]
    exact h₅ t w hw

/-- The cut-off of the flattened functions: zero for `‖z‖ ≤ δ` and one for `‖z‖ ≥ 2 δ`. -/
def cutoff (δ : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 / δ ^ 2 - 1) / 3)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_norm_sq ℝ).div_const _).sub contDiff_const).div_const _)

/-- The cut-off vanishes for `‖z‖ ≤ δ`. -/
theorem cutoff_eq_zero {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ ≤ δ) : cutoff δ z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  rw [sub_nonpos, div_le_one (by positivity)]
  gcongr

/-- The cut-off is one for `‖z‖ ≥ 2 δ`. -/
theorem cutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 2 * δ ≤ ‖z‖) : cutoff δ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : 4 ≤ ‖z‖ ^ 2 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * δ ^ 2 = (2 * δ) ^ 2 := by ring
      _ ≤ ‖z‖ ^ 2 := by gcongr
  linarith

/-- The flattened functions are smooth. -/
theorem contDiff_flattened (hH : ContDiff ℝ ∞ H) (δ : ℝ) : ContDiff ℝ ∞ (flattened δ H) := by
  have hQ : ContDiff ℝ ∞ (quadraticPart H) := by
    rw [funext (quadraticPart_eq_fibreDeriv H)]
    exact ((((contDiff_fibreDeriv (contDiff_fibreDeriv hH)).comp (contDiff_fst.prodMk
      contDiff_const)).clm_apply contDiff_snd).clm_apply contDiff_snd).div_const 2
  exact hQ.add (((contDiff_cutoff δ).comp contDiff_snd).mul (hH.sub hQ))

/-- The flattened functions are periodic. -/
theorem flattened_periodic (hp : ∀ t z, H (t + T, z) = H (t, z)) (δ t : ℝ) (z : ℂ) :
    flattened δ H (t + T, z) = flattened δ H (t, z) := by
  simp only [flattened, quadraticPart, hp]

/-- The flattened functions are the given function for `‖z‖ ≥ 2 δ`. -/
theorem flattened_eq {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℂ} (hz : 2 * δ ≤ ‖p.2‖) :
    flattened δ H p = H p := by
  change quadraticPart H p + cutoff δ p.2 * _ = _
  rw [cutoff_eq_one hδ hz, one_mul, add_sub_cancel]

/-- The derivative of the cut-off is at most of the size of the inverse of the distance from the
axis. -/
theorem exists_norm_fderiv_cutoff_le : ∃ S, 0 ≤ S ∧ ∀ δ, 0 < δ → ∀ z,
    ‖fderiv ℝ (cutoff δ) z‖ * ‖z‖ ≤ S := by
  have hc : Continuous fun z => ‖fderiv ℝ (cutoff 1) z‖ * ‖z‖ :=
    ((contDiff_cutoff 1).continuous_fderiv (by simp)).norm.mul continuous_norm
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max S 0, le_max_right _ _, fun δ hδ z => ?_⟩
  have h1 : cutoff δ = fun w => cutoff 1 (δ⁻¹ • w) := funext fun w => by
    rw [cutoff, cutoff, norm_smul, Real.norm_of_nonneg (by positivity)]
    congr 2
    field_simp
  have h2 : fderiv ℝ (cutoff δ) z = δ⁻¹ • fderiv ℝ (cutoff 1) (δ⁻¹ • z) := by
    rw [h1]
    exact fderiv_comp_smul _
  have h3 : ‖fderiv ℝ (cutoff δ) z‖ * ‖z‖ = ‖fderiv ℝ (cutoff 1) (δ⁻¹ • z)‖ * ‖δ⁻¹ • z‖ := by
    rw [h2, norm_smul, norm_smul]
    ring
  rw [h3]
  rcases le_or_gt ‖δ⁻¹ • z‖ 2 with h | h
  · exact (le_abs_self _).trans ((hS _ (by simpa using h)).trans (le_max_left _ _))
  · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)), fderiv_fun_const]
    · simp
    · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with w hw
      exact cutoff_eq_one one_pos (by simpa using le_of_lt hw)

/-- **The flattened functions vanish on the axis to the second order, and their difference from the
quadratic part to the third, uniformly in `δ`.** -/
theorem exists_bounds (hT : 0 < T) (hH : ContDiff ℝ ∞ H) (hp : ∀ t z, H (t + T, z) = H (t, z))
    (h0 : ∀ t, H (t, 0) = 0) (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) : ∃ C, 0 < C ∧
      (∀ t z w, ‖gradient (fun v => quadraticPart H (t, v)) z -
        gradient (fun v => quadraticPart H (t, v)) w‖ ≤ C * ‖z - w‖) ∧
      ∀ δ, 0 < δ → ∀ t z, ‖z‖ ≤ 1 → |flattened δ H (t, z)| ≤ C * ‖z‖ ^ 2 ∧
        ‖gradient (fun w => flattened δ H (t, w)) z‖ ≤ C * ‖z‖ ∧
        ‖gradient (fun w => flattened δ H (t, w)) z -
          gradient (fun w => quadraticPart H (t, w)) z‖ ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_taylor_bounds hT hH hp h0 h1
  obtain ⟨S, hS0, hS⟩ := exists_norm_fderiv_cutoff_le
  have hQ := hasFDerivAt_quadraticPart hH
  have hd (t : ℝ) : Differentiable ℝ fun w => H (t, w) :=
    (hH.comp (contDiff_prodMk_right t)).differentiable (by simp)
  refine ⟨C * (2 + S), by positivity, fun t z w => ?_, fun δ hδ t z hz => ?_⟩
  · rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, (hQ t z).fderiv,
      (hQ t w).fderiv, ← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    exact (h t 0 (by simp)).1.trans (le_mul_of_one_le_right hC.le (by linarith))
  · obtain ⟨h2, h3, h4⟩ := h t z hz
    have hB : ‖fibreDeriv (fibreDeriv H) (t, 0) z‖ ≤ C * ‖z‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        gcongr
        exact (h t 0 (by simp)).1)
    have hσ0 : 0 ≤ cutoff δ z := Real.smoothTransition.nonneg _
    have hσ1 : cutoff δ z ≤ 1 := Real.smoothTransition.le_one _
    have hf := (hQ t z).add ((((contDiff_cutoff δ).differentiable (by simp)) z).hasFDerivAt.mul
      ((hd t z).hasFDerivAt.sub (hQ t z)))
    have hf' : fderiv ℝ (fun w => flattened δ H (t, w)) z = _ := hf.fderiv
    have h5 : ‖fderiv ℝ (fun w => flattened δ H (t, w)) z - fibreDeriv (fibreDeriv H) (t, 0) z‖ ≤
        C * (1 + S) * ‖z‖ ^ 2 := by
      rw [hf', add_sub_cancel_left]
      have h6 : ‖fderiv ℝ (cutoff δ) z‖ * |H (t, z) - quadraticPart H (t, z)| ≤
          C * S * ‖z‖ ^ 2 :=
        calc _ ≤ ‖fderiv ℝ (cutoff δ) z‖ * (C * ‖z‖ ^ 3) := by gcongr
          _ = C * (‖fderiv ℝ (cutoff δ) z‖ * ‖z‖) * ‖z‖ ^ 2 := by ring
          _ ≤ _ := by
            gcongr
            exact hS δ hδ z
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ0, Real.norm_eq_abs, mul_comm |_|]
      exact (add_le_add (mul_le_mul hσ1 h3 (norm_nonneg _) zero_le_one) h6).trans
        (le_of_eq (by ring))
    have hz2 : ‖z‖ ^ 2 ≤ ‖z‖ := by
      rw [pow_two]
      exact mul_le_of_le_one_left (norm_nonneg z) hz
    have hz3 : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg z) hz (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · have h6 : |quadraticPart H (t, z)| ≤ C * ‖z‖ ^ 2 := by
        rw [quadraticPart_eq_fibreDeriv, abs_div, abs_two]
        have := ((fibreDeriv (fibreDeriv H) (t, 0) z).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg z))
        rw [Real.norm_eq_abs] at this
        have h7 := abs_nonneg (fibreDeriv (fibreDeriv H) (t, 0) z z)
        change |fibreDeriv (fibreDeriv H) (t, 0) z z| / 2 ≤ _
        linarith
      have h7 : |cutoff δ z * (H (t, z) - quadraticPart H (t, z))| ≤ C * ‖z‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hσ0]
        calc _ ≤ 1 * (C * ‖z‖ ^ 3) := by gcongr
          _ ≤ _ := by rw [one_mul]; gcongr
      refine (abs_add_le _ _).trans ((add_le_add h6 h7).trans ?_)
      have : 0 ≤ C * S * ‖z‖ ^ 2 := by positivity
      linarith
    · rw [gradient, LinearIsometryEquiv.norm_map]
      have := norm_le_norm_add_norm_sub' (fderiv ℝ (fun w => flattened δ H (t, w)) z)
        (fibreDeriv (fibreDeriv H) (t, 0) z)
      have h8 : C * (1 + S) * ‖z‖ ^ 2 ≤ C * (1 + S) * ‖z‖ := by gcongr
      linarith
    · rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map, (hQ t z).fderiv]
      refine h5.trans ?_
      gcongr
      norm_num

/-- The derivative of the flattened functions vanishes on the axis. -/
theorem fderiv_flattened_eq_zero (hT : 0 < T) (hH : ContDiff ℝ ∞ H)
    (hp : ∀ t z, H (t + T, z) = H (t, z)) (h0 : ∀ t, H (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ H (t, 0) = 0) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    fderiv ℝ (flattened δ H) (t, 0) = 0 := by
  obtain ⟨C, hC, -, h⟩ := exists_bounds hT hH hp h0 h1
  refine (Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound C ?_)
    one_lt_two).fderiv
  filter_upwards [Metric.closedBall_mem_nhds (t, (0 : ℂ)) one_pos] with p hp'
  have h2 : ‖p.2‖ ≤ ‖p - (t, 0)‖ :=
    (congrArg norm (sub_zero p.2)).ge.trans (norm_snd_le (p - (t, 0)))
  rw [norm_pow, norm_norm]
  exact (h δ hδ p.1 p.2 (h2.trans (mem_closedBall_iff_norm.1 hp'))).1.trans (by gcongr)

end EmbeddedContact.Flat

end
