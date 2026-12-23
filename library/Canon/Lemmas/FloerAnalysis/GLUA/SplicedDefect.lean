/-
The defect of a spliced quasilinear equation at the preglued section.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap

/-!
# The defect at a preglued section

Two quasilinear maps with zeros are spliced: before time `0` the coefficients are those of the
first moved back by `T`, after it those of the second moved on by `T`.  When the terms of order
zero vanish at the zero section on both necks, the value of the spliced map at a section whose
jet is the preglued jet tends to zero in `L^p`, and the section lies in the ball of the spliced
coefficients.
-/

open Filter Set MeasureTheory Metric FloerAnalysis.GLUB
open scoped Topology ENNReal

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {J : Jets (ν.prod (volume : Measure ℝ)) p V W}
  {c₁ c₂ : Coefficients (ν.prod (volume : Measure ℝ)) p V}
  {c : ℝ → Coefficients (ν.prod (volume : Measure ℝ)) p V} {ξ₁ ξ₂ : W} {ξ : ℝ → W}
  {χ₁ χ₂ χ₁' χ₂' : ℝ → ℝ} {M a b R : ℝ}

/-- A section with the preglued values lies in the ball of the spliced coefficients. -/
theorem inBall_preglue (h₁ : c₁.InBall J ξ₁) (h₂ : c₂.InBall J ξ₂) {T : ℝ}
    (hr : c₁.radius ≤ (c T).radius ∧ c₂.radius ≤ (c T).radius)
    (hχ₁ : ∀ t, |χ₁ t| ≤ 1) (hχ₂ : ∀ t, |χ₂ t| ≤ 1)
    (hz₁ : ∀ t, 0 ≤ t → χ₁ t = 0) (hz₂ : ∀ t ≤ 0, χ₂ t = 0)
    (hval : J.val (ξ T) =ᵐ[ν.prod volume] preglue χ₁ χ₂ T (J.val ξ₁) (J.val ξ₂)) :
    (c T).InBall J (ξ T) := by
  filter_upwards [hval, (measurePreserving_timeShift T).quasiMeasurePreserving.ae h₁,
    (measurePreserving_timeShift (-T)).quasiMeasurePreserving.ae h₂] with q e m₁ m₂
  rw [mem_closedBall_zero_iff] at m₁ m₂ ⊢
  rw [e]
  by_cases hq : q.2 ≤ 0
  · simp only [preglue, hz₂ _ hq, zero_smul, add_zero, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _)).trans m₁).trans hr.1
  · simp only [preglue, hz₁ _ (le_of_not_ge hq), zero_smul, zero_add, norm_smul, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (hχ₂ _)).trans m₂).trans hr.2

/-- The value of the spliced map at the preglued section tends to zero. -/
theorem tendsto_op_preglue (hp' : p ≠ ∞) (h₁ : c₁.InBall J ξ₁) (h₂ : c₂.InBall J ξ₂)
    (hop₁ : c₁.op J ξ₁ = 0) (hop₂ : c₂.op J ξ₂ = 0)
    (hb₁ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), R ≤ q.2 → c₁.b q 0 = 0)
    (hb₂ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), q.2 ≤ -R → c₂.b q 0 = 0)
    (hr : ∀ T, c₁.radius ≤ (c T).radius ∧ c₂.radius ≤ (c T).radius)
    (hsplice : ∀ᶠ T in atTop, ∀ᵐ q ∂ν.prod (volume : Measure ℝ),
      (q.2 ≤ 0 → (c T).a q = c₁.a (timeShift T q) ∧ (c T).b q = c₁.b (timeShift T q)) ∧
        (0 < q.2 → (c T).a q = c₂.a (timeShift (-T) q) ∧ (c T).b q = c₂.b (timeShift (-T) q)))
    (hχ₁ : ∀ t, |χ₁ t| ≤ 1 ∧ |χ₁' t| ≤ M) (hχ₂ : ∀ t, |χ₂ t| ≤ 1 ∧ |χ₂' t| ≤ M)
    (ha : ∀ t, t < a → χ₁ t = 1 ∧ χ₁' t = 0) (hb : ∀ t, b < t → χ₂ t = 1 ∧ χ₂' t = 0)
    (hz₁ : ∀ t, 0 ≤ t → χ₁ t = 0 ∧ χ₁' t = 0) (hz₂ : ∀ t ≤ 0, χ₂ t = 0 ∧ χ₂' t = 0)
    (hval : ∀ᶠ T in atTop,
      J.val (ξ T) =ᵐ[ν.prod volume] preglue χ₁ χ₂ T (J.val ξ₁) (J.val ξ₂))
    (hds : ∀ᶠ T in atTop, J.ds (ξ T) =ᵐ[ν.prod volume] preglue χ₁ χ₂ T (J.ds ξ₁) (J.ds ξ₂))
    (hdt : ∀ᶠ T in atTop, J.dt (ξ T) =ᵐ[ν.prod volume] fun q =>
      preglue χ₁ χ₂ T (J.dt ξ₁) (J.dt ξ₂) q + preglue χ₁' χ₂' T (J.val ξ₁) (J.val ξ₂) q) :
    Tendsto (fun T => (c T).op J (ξ T)) atTop (𝓝 0) := by
  have hC₁ := c₁.bound_nonneg
  have hC₂ := c₂.bound_nonneg
  set C := 1 + c₁.bound + c₂.bound with hCdef
  have hzero : ∀ {c' : Coefficients (ν.prod (volume : Measure ℝ)) p V} {w : W}, c'.InBall J w →
      c'.op J w = 0 → ∀ᵐ q ∂ν.prod (volume : Measure ℝ),
        quasilinear (c'.a q) (c'.b q) (J.val w q) (J.ds w q) (J.dt w q) = 0 := by
    intro c' w hw h0
    filter_upwards [c'.coeFn_op J hw, Lp.coeFn_zero V p (ν.prod (volume : Measure ℝ))] with q e e'
    rw [h0, e', Pi.zero_apply] at e
    exact e.symm
  have hneck : ∀ {c' : Coefficients (ν.prod (volume : Measure ℝ)) p V}, c'.bound ≤ C - 1 →
      ∀ᵐ q ∂ν.prod (volume : Measure ℝ),
        c'.b q 0 = 0 → ∀ x g h, ‖x‖ ≤ c'.radius →
          ‖quasilinear (c'.a q) (c'.b q) x g h‖ ≤ C * (‖x‖ + ‖g‖ + ‖h‖) := by
    intro c' hle
    filter_upwards [c'.ae_hasFDeriv_b, c'.ae_bound] with q hB hbd h0 x g h hx
    have := norm_quasilinear_le (convex_closedBall _ _) (fun z hz => (hbd z hz).1) hB
      (fun z hz => (hbd z hz).2.2) (mem_closedBall_self c'.radius_pos.le)
      (mem_closedBall_zero_iff.2 hx) g h
    rw [h0, norm_zero, add_zero] at this
    refine this.trans ?_
    have := c'.bound_nonneg
    nlinarith [norm_nonneg x, norm_nonneg g, norm_nonneg h]
  have key := tendsto_eLpNorm_preglue_defect (Fact.out : 1 ≤ p) hp'
    (N₁ := fun q => quasilinear (c₁.a q) (c₁.b q)) (N₂ := fun q => quasilinear (c₂.a q) (c₂.b q))
    (Lp.memLp (J.val ξ₁)) (Lp.memLp (J.ds ξ₁)) (Lp.memLp (J.dt ξ₁))
    (Lp.memLp (J.val ξ₂)) (Lp.memLp (J.ds ξ₂)) (Lp.memLp (J.dt ξ₂))
    (hzero h₁ hop₁) (hzero h₂ hop₂) (R := R) (r₁ := c₁.radius) (r₂ := c₂.radius) (C := C)
    (by positivity)
    (by
      filter_upwards [hb₁, hneck (c' := c₁) (by rw [hCdef]; linarith)] with q hq hn hR
        x g h hx
      exact hn (hq hR) x g h hx)
    (by
      filter_upwards [hb₂, hneck (c' := c₂) (by rw [hCdef]; linarith)] with q hq hn hR
        x g h hx
      exact hn (hq hR) x g h hx)
    (h₁.mono fun q hq _ => mem_closedBall_zero_iff.1 hq)
    (h₂.mono fun q hq _ => mem_closedBall_zero_iff.1 hq) hχ₁ hχ₂ ha hb hz₁ hz₂
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (((ENNReal.tendsto_toReal (by simp)).comp key).congr' ?_)
  filter_upwards [hsplice, hval, hds, hdt] with T hs ev es et
  have hin : (c T).InBall J (ξ T) := inBall_preglue h₁ h₂ (hr T) (fun t => (hχ₁ t).1)
    (fun t => (hχ₂ t).1) (fun t ht => (hz₁ t ht).1) (fun t ht => (hz₂ t ht).1) ev
  rw [Function.comp_apply, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_).symm
  filter_upwards [(c T).coeFn_op J hin, hs, ev, es, et] with q e hsq e₁ e₂ e₃
  rw [e, Coefficients.opFun, e₁, e₂, e₃]
  by_cases hq : q.2 ≤ 0
  · rw [if_pos hq, (hsq.1 hq).1, (hsq.1 hq).2]
  · rw [if_neg hq, (hsq.2 (lt_of_not_ge hq)).1, (hsq.2 (lt_of_not_ge hq)).2]

end FloerAnalysis.GLUA
