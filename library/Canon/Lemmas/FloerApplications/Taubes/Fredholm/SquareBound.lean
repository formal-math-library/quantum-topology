/-
The supremum of a function on the cylinder from square integrals.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopMean
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.SquareGap
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The supremum from square integrals

A smooth function on the cylinder whose Cauchy-Riemann derivative is bounded by a constant and the
function is at most a multiple of this constant and the square integral over a neighbourhood: its
energy bounds the square means over the circles, and they bound the supremum.

## Main results

* `FarFloer.Taubes.IsPeriodicField.norm_loop_sq_le`: the square means over the circles.
* `FarFloer.Taubes.exists_norm_le_of_integral`: the bound.
-/

open MeasureTheory Set EmbeddedContact.Ends
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {f : ℝ → ℝ → ℂ}

/-- The loops of a function with compact support are bounded by square integrals. -/
theorem IsPeriodicField.norm_loop_sq_le (hf : IsPeriodicField f) (hs : HasCompactSupport f)
    (s : ℝ) : ‖hf.loop s‖ ^ 2 ≤ (∫ s, ‖hf.loop s‖ ^ 2) + ∫ s, ‖hf.dbar.loop s‖ ^ 2 := by
  have hc {w : ℝ → loops} (hw : Continuous w) : Integrable fun s => ⟪hf.loop s, w s⟫ :=
    (hf.continuous_loop.inner (𝕜 := ℝ) hw).integrable_of_hasCompactSupport
      (hs.mono fun s hs h => hs (by simp [show hf.loop s = 0 from Subtype.ext h]))
  have h1 (s : ℝ) : HasDerivAt (fun s => ⟪hf.loop s, hf.loop s⟫)
      (2 * ⟪hf.loop s, hf.timeDerivative.loop s⟫) s :=
    ((hf.hasDerivAt_loop s).inner ℝ (hf.hasDerivAt_loop s)).congr_deriv (by
      rw [real_inner_comm (hf.loop s), two_mul])
  have h2 : (hf.cylinderOperator isSymmetricLoop_zero).loop = hf.dbar.loop :=
    funext fun s => Subtype.ext (funext fun t => add_zero _)
  have h3 := hf.integral_cylinderOperator_sq isSymmetricLoop_zero hs
  have h5 := (hc hf.timeDerivative.continuous_loop).const_mul 2
  have h4 := integral_Iic_of_hasDerivAt_of_tendsto' (a := s) (fun s _ => h1 s) h5.integrableOn
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := s) (fun s _ => h1 s) h5.integrableOn
      (hc hf.continuous_loop).integrableOn)
  rw [sub_zero, real_inner_self_eq_norm_sq] at h4
  have h6 := (hf.timeDerivative.continuous_loop.norm.pow 2).aestronglyMeasurable (μ := volume)
  have h7 : Integrable fun s => ‖hf.timeDerivative.loop s‖ ^ 2 :=
    h3.1.mono' h6 (ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have h8 := hf.integrable_norm_loop hs
  have h9 : ∫ s, ‖hf.timeDerivative.loop s‖ ^ 2 ≤ ∫ s, ‖hf.dbar.loop s‖ ^ 2 := by
    rw [← h2, h3.2]
    exact integral_mono h7 h3.1 fun s => le_add_of_nonneg_right (sq_nonneg _)
  rw [← h4]
  refine (setIntegral_mono h5.integrableOn (h8.add h7).integrableOn fun s => ?_).trans
    ((setIntegral_le_integral (h8.add h7) (ae_of_all _ fun s => ?_)).trans ?_)
  · have h10 := real_inner_le_norm (hf.loop s) (hf.timeDerivative.loop s)
    change _ ≤ ‖hf.loop s‖ ^ 2 + ‖hf.timeDerivative.loop s‖ ^ 2
    nlinarith [sq_nonneg (‖hf.loop s‖ - ‖hf.timeDerivative.loop s‖)]
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw [integral_add' h8 h7]
    exact add_le_add_right h9 _

/-- The bound from the square means of the derivative. -/
private theorem exists_norm_le_of_integral_loop {C : ℝ} (hC : 0 ≤ C) : ∃ K, ∀ {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicField u) {σ M : ℝ}, 0 ≤ M →
      (∀ s, |s - σ| ≤ 2 → ‖hu.dbar.loop s‖ ≤ M + C * ‖hu.loop s‖) →
      ∫ s in Icc (σ - 2) (σ + 2), ‖hu.loop s‖ ^ 2 ≤ M ^ 2 → ∀ t, ‖u σ t‖ ≤ K * M := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_le_of_loop
  set β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ (β : ℝ → ℝ) := β.contDiff
  obtain ⟨L, hL⟩ : ∃ L, ∀ x, ‖deriv β x‖ ≤ L :=
    (β.hasCompactSupport.deriv).exists_bound_of_continuous (hβ.continuous_deriv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set D := √(9 + 2 * (L + C) ^ 2)
  refine ⟨K * (1 + C * D + D), fun {u} hu {σ M} hM h h' t => ?_⟩
  set χ : ℝ → ℝ := fun s => β (s - σ)
  have hχ : ContDiff ℝ ∞ χ := hβ.comp (contDiff_id.sub contDiff_const)
  have hχ1 (s : ℝ) (hs : |s - σ| ≤ 1) : χ s = 1 := β.one_of_mem_closedBall (by simpa [β] using hs)
  have hχ0 (s : ℝ) (hs : 2 ≤ |s - σ|) : χ s = 0 := β.zero_of_le_dist (by simpa [β] using hs)
  have hχb (s : ℝ) : ‖χ s‖ ≤ 1 := by
    rw [Real.norm_of_nonneg β.nonneg]
    exact β.le_one
  have hχd (s : ℝ) : HasDerivAt χ (deriv β (s - σ)) s :=
    (hβ.differentiable (by simp) (s - σ)).hasDerivAt.comp_sub_const s σ
  set w : ℝ → ℝ → ℂ := fun s t => χ s • u s t
  have hw : IsPeriodicField w := ⟨(hχ.comp contDiff_fst).smul hu.smooth, fun s t => by
    simp only [w, hu.periodic s t]⟩
  have hd (s : ℝ) : hw.dbar.loop s = deriv β (s - σ) • hu.loop s + χ s • hu.dbar.loop s := by
    refine Subtype.ext (funext fun t => ?_)
    have h1 : timeDerivative w s t = _ :=
      ((hχd s).smul (hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
    have h2 : circleDerivative w s t = χ s • circleDerivative u s t :=
      ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_smul (χ s)).deriv
    change dbarField w s t = deriv β (s - σ) • u s t + χ s • dbarField u s t
    rw [dbarField, h1, h2, dbarField, smul_add, mul_smul_comm]
    simp only [timeDerivative]
    abel
  have hl (s : ℝ) : hw.loop s = χ s • hu.loop s := rfl
  have hS {s : ℝ} (hs : s ∉ Icc (σ - 2) (σ + 2)) : 2 < |s - σ| := not_le.1 fun h => hs
    ⟨by linarith [(abs_le.1 h).1], sub_le_iff_le_add'.1 (abs_le.1 h).2⟩
  have hwc : HasCompactSupport w := HasCompactSupport.intro (isCompact_Icc (a := σ - 2)
    (b := σ + 2)) fun s hs => funext fun t => by simp [w, hχ0 s (hS hs).le]
  have hi : IntegrableOn (fun s => ‖hu.loop s‖ ^ 2) (Icc (σ - 2) (σ + 2)) :=
    (hu.continuous_loop.norm.pow 2).integrableOn_Icc
  have h1 : ∫ s, ‖hw.loop s‖ ^ 2 ≤ M ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (σ - 2) (σ + 2)) fun s hs => by
      simp [hl, hχ0 s (hS hs).le]]
    refine (setIntegral_mono (hw.continuous_loop.norm.pow 2).integrableOn_Icc hi
      fun s => ?_).trans h'
    change ‖hw.loop s‖ ^ 2 ≤ _
    rw [hl, norm_smul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hχb s)) 2
  have h2 : ∫ s, ‖hw.dbar.loop s‖ ^ 2 ≤ 8 * M ^ 2 + 2 * (L + C) ^ 2 * M ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (σ - 2) (σ + 2)) fun s hs => by
      have h3 : deriv β (s - σ) = 0 := by
        by_contra h3
        have h4 := support_deriv_subset h3
        rw [β.tsupport_eq, mem_closedBall_zero_iff] at h4
        exact absurd h4 (not_le.2 (hS hs))
      simp [hd, hχ0 s (hS hs).le, h3]]
    have h3 : IntegrableOn (fun _ => 2 * M ^ 2) (Icc (σ - 2) (σ + 2)) :=
      continuous_const.integrableOn_Icc
    refine (setIntegral_mono_on (hw.dbar.continuous_loop.norm.pow 2).integrableOn_Icc
      (h3.add (hi.const_mul (2 * (L + C) ^ 2))) measurableSet_Icc fun s hs => ?_).trans ?_
    · have h4 := h s (abs_le.2 ⟨le_sub_iff_add_le'.2 hs.1, sub_le_iff_le_add'.2 hs.2⟩)
      have h5 : ‖hw.dbar.loop s‖ ≤ M + (L + C) * ‖hu.loop s‖ := by
        rw [hd]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul]
        linarith [mul_le_mul_of_nonneg_right (hL (s - σ)) (norm_nonneg (hu.loop s)),
          mul_le_of_le_one_left (norm_nonneg (hu.dbar.loop s)) (hχb s)]
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
      change _ ≤ 2 * M ^ 2 + 2 * (L + C) ^ 2 * ‖hu.loop s‖ ^ 2
      linarith [sq_nonneg (M - (L + C) * ‖hu.loop s‖)]
    · rw [integral_add' h3 (hi.const_mul _), setIntegral_const, integral_const_mul]
      have h4 : volume.real (Icc (σ - 2) (σ + 2)) = 4 := by
        rw [Real.volume_real_Icc_of_le
            (le_add_of_le_of_nonneg (sub_le_self _ zero_le_two) zero_le_two)]
        ring
      rw [h4, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2 * (L + C) ^ 2)]
  have h3 (s : ℝ) (hs : |s - σ| ≤ 1) : ‖hu.loop s‖ ≤ D * M := by
    have h4 := hw.norm_loop_sq_le hwc s
    rw [hl, hχ1 s hs, one_smul] at h4
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have h4 : 0 ≤ D * M := by positivity
  have h5 : 0 ≤ C * (D * M) := by positivity
  rw [mul_assoc]
  refine hK' hu (fun s hs => ⟨(h3 s hs).trans ?_, (h s (hs.trans one_le_two)).trans ?_⟩) t
  · linarith
  · linarith [mul_le_mul_of_nonneg_left (h3 s hs) hC]

/-- **The supremum from square integrals**, if the Cauchy-Riemann derivative is bounded by the
function. -/
theorem exists_norm_le_of_integral {C : ℝ} (hC : 0 ≤ C) : ∃ K, ∀ {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicField u) {σ M : ℝ}, 0 ≤ M →
      (∀ s, |s - σ| ≤ 2 → ∀ t, ‖dbarField u s t‖ ≤ M + C * ‖u s t‖) →
      ∫ s in Icc (σ - 2) (σ + 2), ‖hu.loop s‖ ^ 2 ≤ M ^ 2 → ∀ t, ‖u σ t‖ ≤ K * M := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_integral_loop (C := 2 * C) (by positivity)
  refine ⟨K * 2, fun {u} hu {σ M} hM h h' t => ?_⟩
  rw [mul_assoc]
  refine hK hu (by positivity) (fun s hs => ?_) (h'.trans (by nlinarith)) t
  have hi {u : ℝ → ℝ → ℂ} (hu : IsPeriodicField u) :
      IntervalIntegrable (fun t => ‖u s t‖ ^ 2) volume 0 1 :=
    ((hu.continuous_right s).norm.pow 2).intervalIntegrable 0 1
  have h1 : ‖hu.dbar.loop s‖ ^ 2 ≤ 2 * M ^ 2 + 2 * C ^ 2 * ‖hu.loop s‖ ^ 2 := by
    have h2 : 2 * M ^ 2 = ∫ _ in (0 : ℝ)..1, 2 * M ^ 2 := by simp
    rw [IsPeriodicField.norm_loop_sq, IsPeriodicField.norm_loop_sq, h2,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add intervalIntegrable_const ((hi hu).const_mul _)]
    refine intervalIntegral.integral_mono_on zero_le_one (hi hu.dbar)
      (intervalIntegrable_const.add ((hi hu).const_mul _)) fun t _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (h s hs t) 2).trans ?_
    nlinarith [sq_nonneg (M - C * ‖u s t‖)]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h1.trans ?_)
  have h2 : 0 ≤ M * (C * ‖hu.loop s‖) := by positivity
  nlinarith [sq_nonneg M, sq_nonneg (C * ‖hu.loop s‖)]

end FarFloer.Taubes
