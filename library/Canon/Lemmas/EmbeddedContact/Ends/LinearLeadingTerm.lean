/-
Leading terms of solutions of linear equations on half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearDecay
import Canon.Lemmas.SpectralFlow.LeadingTerm

/-!
# Leading terms of solutions of linear equations

Let `∂d/∂s + c ∂d/∂t + A d = 0` on a half-cylinder, where the complex structures `c` tend to `i` and
`A` tends to a loop `S` of symmetric endomorphisms, exponentially with all derivatives.  A change of
frame turns `c` into `i`, so the slices of a bounded solution `d` solve `w' = T w + η` with the
operator `T` of `S` and a small `η`.  Hence `d` vanishes far out or has a leading term
`exp (μ s) e (t)` with an eigenvector `e` of `T`.

## Main results

* `EmbeddedContact.Ends.exists_leading_term_linear`: the leading term.
-/

open Complex Filter Topology Asymptotics Set SpectralFlow
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S)

/-- The leading term if the complex structure is constant. -/
theorem exists_leading_term_fixed {A : ℝ × ℝ → ℂ →L[ℝ] ℂ} {f : ℝ × ℝ → ℂ} {s₀ δ B : ℝ}
    (hδ : 0 < δ) (hA : HasDecay δ fun z => A z - S z.2) (hAp : IsPeriodicOn (Ioi s₀) A)
    (hfp : IsPeriodicOn (Ioi s₀) f)
    (he : ∀ z, s₀ < z.1 → fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) + A z (f z) = 0)
    (hb : ∀ z, s₀ < z.1 → ‖f z‖ ≤ B) :
    f =ᶠ[comap Prod.fst atTop] 0 ∨ ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ ≤ 0 ∧ e ≠ 0 ∧
      loopOperator hS e = μ • e ∧ 0 < ρ ∧ ρ ≤ δ ∧
        HasDecay (ρ - μ) fun z => f z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
  have hSp : IsPeriodicOn (Ioi s₀) fun z : ℝ × ℝ => S z.2 :=
    ⟨(hS.contDiff.comp contDiff_snd).contDiffOn, fun s t _ => hS.periodic t⟩
  have hDp : IsPeriodicOn (Ioi s₀) fun z => S z.2 + -A z := hSp.add hAp.neg
  have hgp := hDp.clm_apply hfp
  obtain ⟨C, hC0, hC⟩ := hA.exists_forall_norm_le
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.1 (hC.and (eventually_gt_atTop s₀))
  have hlt : ∀ s ∈ Ici s₁, s₀ < s := fun s hs => (hs₁ s hs).2
  -- the slices solve an equation in the space of loops
  have hT : ∀ s ∈ Ici s₁, loopOperator hS (slice f s) +
      slice (fun z => (S z.2 + -A z) (f z)) s = slice (fun z => fderiv ℝ f z (1, 0)) s := by
    intro s hs
    refine Subtype.ext (funext fun t => ?_)
    have h1 := he (s, t) (hlt s hs)
    rw [slice_apply (hfp.fderiv isOpen_Ioi _) isOpen_Ioi (hlt s hs)]
    change -I * (loopDeriv (slice f s) : ℝ → ℂ) t - S t ((slice f s : ℝ → ℂ) t) +
      (slice _ s : ℝ → ℂ) t = _
    rw [loopDeriv_slice hfp isOpen_Ioi (hlt s hs),
      slice_apply (hfp.fderiv isOpen_Ioi _) isOpen_Ioi (hlt s hs),
      slice_apply hfp isOpen_Ioi (hlt s hs), slice_apply hgp isOpen_Ioi (hlt s hs), add_apply,
      neg_apply]
    linear_combination -h1
  have hcT : ContinuousOn (fun s => loopOperator hS (slice f s)) (Ici s₁) :=
    (((continuousOn_slice (hfp.fderiv isOpen_Ioi (1, 0)) isOpen_Ioi).sub
      (continuousOn_slice hgp isOpen_Ioi)).mono hlt).congr fun s hs => eq_sub_of_add_eq (hT s hs)
  have hη : ∀ s ∈ Ici s₁, ‖slice (fun z => (S z.2 + -A z) (f z)) s‖ ≤
      C * Real.exp (-δ * s) * ‖slice f s‖ := fun s hs => by
    refine norm_le_mul_norm (by positivity) fun t => ?_
    rw [slice_apply hgp isOpen_Ioi (hlt s hs), slice_apply hfp isOpen_Ioi (hlt s hs)]
    refine ((S t + -A (s, t)).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← sub_eq_add_neg, norm_sub_rev]
    exact (hs₁ s hs).1 t
  have hwb : ∀ s ∈ Ici s₁, ‖slice f s‖ ≤ B := fun s hs => norm_le_of_forall_le fun t => by
    rw [slice_apply hfp isOpen_Ioi (hlt s hs)]
    exact hb (s, t) (hlt s hs)
  rcases (regularOperator_loopOperator hS).exists_leading_term hδ
    (fun s hs => ((hasDerivAt_slice hfp isOpen_Ioi (hlt s hs)).congr_deriv
      (hT s hs).symm).hasDerivWithinAt) hcT hη hwb with h0 | ⟨μ, e, ρ, K, hμ, he0, heμ, hρ, hK⟩
  · refine .inl ((eventually_lt_fst s₁).mono fun z hz => ?_)
    rw [← slice_apply hfp isOpen_Ioi (hlt z.1 hz.le), h0 z.1 hz.le]
    rfl
  · refine .inr ⟨μ, e, min ρ δ, hμ, he0, heμ, lt_min hρ hδ, min_le_right _ _, ?_⟩
    set E : ℝ × ℝ → ℂ := fun z => Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 with hE
    have hEp : IsPeriodicOn (Ioi s₀) E := by
      refine ⟨?_, fun s t _ => congrArg (Real.exp (μ * s) • ·) (periodic_loop e t)⟩
      have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.exp (μ * z.1) := by fun_prop
      exact (h1.smul ((contDiff_loop e).comp contDiff_snd)).contDiffOn
    have hEd : HasDecay (-μ) E := by
      have h1 := (hasDecay_exp μ).bilin (hasDecay_of_periodic (contDiff_loop e) (periodic_loop e))
        (.lsmul ℝ ℝ)
      rwa [add_zero] at h1
    have hEe : ∀ z, s₀ < z.1 →
        fderiv ℝ E z (1, 0) + I * fderiv ℝ E z (0, 1) + S z.2 (E z) = 0 := fun z hz => by
      have hd := hEp.differentiableAt isOpen_Ioi hz
      have h1 : HasDerivAt (fun s => E (s, z.2)) ((Real.exp (μ * z.1) * μ) • (e : ℝ → ℂ) z.2) z.1 :=
        (hasDerivAt_const_mul (x := z.1) μ).exp.smul_const ((e : ℝ → ℂ) z.2)
      have h2 : HasDerivAt (fun t => E (z.1, t)) (Real.exp (μ * z.1) • (loopDeriv e : ℝ → ℂ) z.2)
        z.2 := (hasDerivAt_loop e z.2).const_smul (Real.exp (μ * z.1))
      have h3 : -I * (loopDeriv e : ℝ → ℂ) z.2 - S z.2 ((e : ℝ → ℂ) z.2) = μ • (e : ℝ → ℂ) z.2 :=
        congrFun (congrArg Subtype.val heμ) z.2
      rw [(hasDerivAt_height hd).unique h1, (hasDerivAt_angle hd).unique h2, hE, map_smul,
        mul_smul, ← h3, mul_smul_comm, ← smul_add, ← smul_add]
      ring_nf
      simp
    have hA0 : HasDecay 0 A := by
      refine ((hA.mono hδ.le).add (hasDecay_of_periodic hS.contDiff hS.periodic)).congr
        (.of_forall fun z => (sub_add_cancel _ _).symm)
    have hEg := hDp.clm_apply hEp
    have hg : HasDecay (min ρ δ - μ) fun z => (S z.2 + -A z) (E z) := by
      have h1 := hA.neg.bilin hEd (.id ℝ (ℂ →L[ℝ] ℂ))
      refine (h1.mono ?_).congr (.of_forall fun z => ?_)
      · linarith [min_le_right ρ δ]
      · simp [sub_eq_add_neg]
    refine (hasDecay_of_slice hA0 hAp hg (hfp.add hEp.neg) hEg (fun z hz => ?_) ?_).congr
      (.of_forall fun z => sub_eq_add_neg _ _)
    · have h1 : fderiv ℝ (fun z => f z + -E z) z = fderiv ℝ f z + -fderiv ℝ E z := by
        rw [fderiv_fun_add (hfp.differentiableAt isOpen_Ioi hz)
          (hEp.neg.differentiableAt isOpen_Ioi hz), fderiv_fun_neg]
      rw [h1]
      simp only [add_apply, neg_apply, map_add, map_neg]
      linear_combination he z hz - hEe z hz
    · refine .of_bound |K| ?_
      filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop 0] with s hs hs0
      have h1 : slice (fun z => f z + -E z) s = slice f s - Real.exp (μ * s) • e := by
        refine Subtype.ext (funext fun t => ?_)
        rw [slice_apply (hfp.add hEp.neg) isOpen_Ioi (hlt s hs), ← sub_eq_add_neg,
          ← slice_apply hfp isOpen_Ioi (hlt s hs)]
        rfl
      rw [h1, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (hK s hs).trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (abs_nonneg K))
      nlinarith [min_le_left ρ δ]

/-- **The leading term** of a bounded solution on a half-cylinder. -/
theorem exists_leading_term_linear {c A : ℝ × ℝ → ℂ →L[ℝ] ℂ} {d : ℝ × ℝ → ℂ} {s₀ δ B : ℝ}
    (hδ : 0 < δ) (hc : HasDecay δ fun z => c z - I • ContinuousLinearMap.id ℝ ℂ)
    (hA : HasDecay δ fun z => A z - S z.2) (hcc : ∀ z v, s₀ < z.1 → c z (c z v) = -v)
    (hd : ContDiffOn ℝ ∞ d {z | s₀ < z.1}) (hcp : ∀ s t, s₀ < s → c (s, t + 1) = c (s, t))
    (hAp : ∀ s t, s₀ < s → A (s, t + 1) = A (s, t)) (hdp : ∀ s t, s₀ < s → d (s, t + 1) = d (s, t))
    (he : ∀ z, s₀ < z.1 → fderiv ℝ d z (1, 0) + c z (fderiv ℝ d z (0, 1)) + A z (d z) = 0)
    (hb : ∀ z, s₀ < z.1 → ‖d z‖ ≤ B) :
    d =ᶠ[comap Prod.fst atTop] 0 ∨ ∃ (μ : ℝ) (e : loops) (ρ : ℝ), μ ≤ 0 ∧ e ≠ 0 ∧
      loopOperator hS e = μ • e ∧ 0 < ρ ∧
        HasDecay (ρ - μ) fun z => d z - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2 := by
  -- the frame in which the complex structure is constant
  set J : ℂ →L[ℝ] ℂ := I • ContinuousLinearMap.id ℝ ℂ with hJ
  set P : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun z => 1 - (1 / 2 : ℝ) • J.comp (c z - J) with hP
  set Q : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun z => Ring.inverse (P z) with hQ
  have hP1 : HasDecay δ fun z => P z - 1 := by
    have h1 := hc.clm (-(1 / 2 : ℝ) • ContinuousLinearMap.compL ℝ ℂ ℂ ℂ J)
    refine h1.congr (.of_forall fun z => ?_)
    simp [hP]
  have hQ1 := hP1.ringInverse hδ
  have hP0 : HasDecay 0 P := ((hP1.mono hδ.le).add (hasDecay_const 1)).congr
    (.of_forall fun z => (sub_add_cancel _ _).symm)
  have hQ0 : HasDecay 0 Q := ((hQ1.mono hδ.le).add (hasDecay_const 1)).congr
    (.of_forall fun z => (sub_add_cancel _ _).symm)
  have hA0 : HasDecay 0 A := ((hA.mono hδ.le).add (hasDecay_of_periodic hS.contDiff
    hS.periodic)).congr (.of_forall fun z => (sub_add_cancel _ _).symm)
  -- everything is smooth far out
  have hu : ∀ᶠ z in comap Prod.fst atTop, IsUnit (P z) := by
    have h1 : Tendsto P (comap Prod.fst atTop) (𝓝 1) := by
      simpa using (hP1.tendsto hδ).add_const 1
    exact h1.eventually (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨K, hK0, hK⟩ := hP0.exists_forall_norm_le
  obtain ⟨a₁, ha₁⟩ := hP0.exists_contDiffOn
  obtain ⟨a₂, ha₂⟩ := hQ0.exists_contDiffOn
  obtain ⟨a₃, ha₃⟩ := hA0.exists_contDiffOn
  obtain ⟨a₄, ha₄⟩ := eventually_atTop.1 ((eventually_comap.1 hu).and hK)
  obtain ⟨s₁, h₀, h₁, h₂, h₃, h₄⟩ : ∃ s₁, s₀ ≤ s₁ ∧ a₁ ≤ s₁ ∧ a₂ ≤ s₁ ∧ a₃ ≤ s₁ ∧ a₄ ≤ s₁ :=
    ⟨max s₀ (max a₁ (max a₂ (max a₃ a₄))), by simp⟩
  have hPp : IsPeriodicOn (Ioi s₁) P := ⟨ha₁.mono (lt_fst_subset h₁), fun s t hs => by
    simp only [hP, hcp s t (h₀.trans_lt hs)]⟩
  have hQp : IsPeriodicOn (Ioi s₁) Q := ⟨ha₂.mono (lt_fst_subset h₂), fun s t hs =>
    congrArg Ring.inverse (hPp.map_add_one s t hs)⟩
  have hAp' : IsPeriodicOn (Ioi s₁) A := ⟨ha₃.mono (lt_fst_subset h₃), fun s t hs =>
    hAp s t (h₀.trans_lt hs)⟩
  have hdp' : IsPeriodicOn (Ioi s₁) d := ⟨hd.mono (lt_fst_subset h₀), fun s t hs =>
    hdp s t (h₀.trans_lt hs)⟩
  have hQP : ∀ z, s₁ < z.1 → ∀ v, Q z (P z v) = v := fun z hz v => by
    have h5 : Q z * P z = 1 := Ring.inverse_mul_cancel _ ((ha₄ z.1 (h₄.trans hz.le)).1 z rfl)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h5
  have hPc : ∀ z, s₁ < z.1 → ∀ v, P z (c z v) = I * P z v := fun z hz v => by
    have h5 := hcc z v (h₀.trans_lt hz)
    simp only [hP, hJ, sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, h5, real_smul]
    push_cast
    linear_combination (c z v - 1 / 2 * I * v) * I_mul_I
  -- the equation in this frame
  set D : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun z => fderiv ℝ P z (1, 0) + J.comp (fderiv ℝ P z (0, 1)) with hD
  set A' : ℝ × ℝ → ℂ →L[ℝ] ℂ := fun z => ((P z).comp (A z) - D z).comp (Q z) with hA'
  have hDd : HasDecay δ D := by
    have h1 : HasDecay δ (fderiv ℝ P) := hP1.fderiv.congr (.of_forall fun z =>
      (fderiv_sub_const _).symm)
    exact (h1.clm (.apply ℝ _ (1, 0))).add
      ((h1.clm (.apply ℝ _ (0, 1))).clm (.compL ℝ ℂ ℂ ℂ J))
  have hA'd : HasDecay δ fun z => A' z - S z.2 := by
    have h1 := hP1.bilin (hA0.bilin hQ0 (.compL ℝ ℂ ℂ ℂ)) (.compL ℝ ℂ ℂ ℂ)
    have h2 := hA0.bilin hQ1 (.compL ℝ ℂ ℂ ℂ)
    have h3 := hDd.bilin hQ0 (.compL ℝ ℂ ℂ ℂ)
    rw [add_zero, add_zero] at h1
    rw [zero_add] at h2
    rw [add_zero] at h3
    refine (((h1.add h2).add hA).sub h3).congr (.of_forall fun z => ?_)
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hA', hQ, sub_apply, add_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
    ring
  have hA'p : IsPeriodicOn (Ioi s₁) A' := by
    have hp1 := hPp.fderiv isOpen_Ioi (1, 0)
    have hp2 := hPp.fderiv isOpen_Ioi (0, 1)
    refine ⟨((hPp.contDiffOn.clm_comp hAp'.contDiffOn).sub (hp1.contDiffOn.add
      (contDiffOn_const.clm_comp hp2.contDiffOn))).clm_comp hQp.contDiffOn, fun s t hs => ?_⟩
    simp only [hA', hD, hPp.map_add_one s t hs, hAp'.map_add_one s t hs, hQp.map_add_one s t hs,
      hp1.map_add_one s t hs, hp2.map_add_one s t hs]
  have hfe : ∀ z, s₁ < z.1 → fderiv ℝ (fun z => P z (d z)) z (1, 0) +
      I * fderiv ℝ (fun z => P z (d z)) z (0, 1) + A' z (P z (d z)) = 0 := fun z hz => by
    have h5 := congrArg (P z) (he z (h₀.trans_lt hz))
    rw [map_add, map_add, hPc z hz, map_zero] at h5
    rw [fderiv_clm_apply_eq hPp hdp' hz, fderiv_clm_apply_eq hPp hdp' hz]
    simp only [hA', hD, ContinuousLinearMap.comp_apply, hQP z hz, sub_apply, add_apply, hJ,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    linear_combination h5
  have hfb : ∀ z, s₁ < z.1 → ‖P z (d z)‖ ≤ K * B := fun z hz => by
    refine ((P z).le_opNorm _).trans (mul_le_mul ?_ (hb z (h₀.trans_lt hz)) (norm_nonneg _) hK0)
    simpa using (ha₄ z.1 (h₄.trans hz.le)).2 z.2
  have hdQ : ∀ᶠ z in comap Prod.fst atTop, Q z (P z (d z)) = d z :=
    (eventually_lt_fst s₁).mono fun z hz => hQP z hz _
  rcases exists_leading_term_fixed hS hδ hA'd hA'p (hPp.clm_apply hdp') hfe hfb with
    h5 | ⟨μ, e, ρ, hμ, he0, heμ, hρ, hρδ, h5⟩
  · refine .inl ?_
    filter_upwards [h5, hdQ] with z h6 h7
    rw [← h7, h6]
    exact map_zero _
  · refine .inr ⟨μ, e, ρ, hμ, he0, heμ, hρ, ?_⟩
    have h6 := (hasDecay_exp μ).bilin (hasDecay_of_periodic (contDiff_loop e) (periodic_loop e))
      (.lsmul ℝ ℝ)
    have h7 := hQ0.bilin h5 (.id ℝ (ℂ →L[ℝ] ℂ))
    have h8 := hQ1.bilin h6 (.id ℝ (ℂ →L[ℝ] ℂ))
    rw [zero_add] at h7
    refine (h7.add (h8.mono (by linarith))).congr (hdQ.mono fun z h9 => ?_)
    change _ = Q z (P z (d z) - Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2) +
      (Q z - 1) (Real.exp (μ * z.1) • (e : ℝ → ℂ) z.2)
    rw [map_sub, h9, sub_apply, one_apply_eq_self]
    ring

end EmbeddedContact.Ends
