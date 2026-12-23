import Canon.Lemmas.FloerAnalysis.LP.Reflection

/-!
# Reflection of weak solutions with a weak edge condition

Let `g` be `∂ₛu + J ∂ₜu` in the sense of distributions on the open half plane `0 < s`, and let the
defect of this identity for tests reaching the edge be fixed by the real structure `σ`; this is the
weak form of the condition `σ u = u` on the edge.  Then the reflection of `u` solves the equation
weakly on the whole plane, with the reflected right hand side.
-/

open MeasureTheory Filter Set Metric
open scoped Topology NNReal ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The defect of `g = ∂ₛu + J ∂ₜu` on the half plane `0 ≤ s` against the test function `w`. -/
def edgeDefect (J : V →L[ℝ] V) (u g : ℝ × ℝ → V) (w : ℝ × ℝ → ℝ) : V :=
  ∫ x in {z : ℝ × ℝ | 0 ≤ z.1},
    (w x • g x + fderiv ℝ w x (1, 0) • u x + J (fderiv ℝ w x (0, 1) • u x))

/-- A continuous multiplier with compact support makes a map locally integrable on the half plane
integrable there. -/
lemma integrableOn_halfPlane_smul {u : ℝ × ℝ → V}
    (hu : LocallyIntegrableOn u {z : ℝ × ℝ | 0 ≤ z.1}) {c : ℝ × ℝ → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) :
    IntegrableOn (fun x => c x • u x) {z : ℝ × ℝ | 0 ≤ z.1} := by
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.1}
  have hH : IsClosed H := isClosed_le continuous_const continuous_fst
  have h1 : IntegrableOn (fun x => c x • u x) (H ∩ tsupport c) :=
    (hu.integrableOn_compact_subset inter_subset_left
      (hcs.isCompact.inter_left hH)).continuousOn_smul
      hc.continuousOn (hcs.isCompact.inter_left hH)
  refine h1.of_forall_sdiff_eq_zero hH.measurableSet fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (f := c) fun h => hx.2 ⟨hx.1, h⟩, zero_smul]

/-- The integrand of the defect is integrable. -/
lemma integrableOn_edgeDefect (J : V →L[ℝ] V) {u g : ℝ × ℝ → V}
    (hu : LocallyIntegrableOn u {z : ℝ × ℝ | 0 ≤ z.1})
    (hg : LocallyIntegrableOn g {z : ℝ × ℝ | 0 ≤ z.1}) {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) :
    IntegrableOn (fun x => w x • g x + fderiv ℝ w x (1, 0) • u x + J (fderiv ℝ w x (0, 1) • u x))
      {z : ℝ × ℝ | 0 ≤ z.1} := by
  have hd : ∀ e, IntegrableOn (fun x => fderiv ℝ w x e • u x) {z : ℝ × ℝ | 0 ≤ z.1} := fun e =>
    integrableOn_halfPlane_smul hu ((hw.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hwc.fderiv_apply (𝕜 := ℝ) e)
  exact ((integrableOn_halfPlane_smul hg hw.continuous hwc).add (hd _)).add
    (J.integrable_comp (hd _))

/-- Cutoffs that vanish near the edge turn a test function vanishing on the edge into tests of the
open half plane, with converging defects: the defect at such a test function is zero. -/
lemma edgeDefect_eq_zero (J : V →L[ℝ] V) {u g : ℝ × ℝ → V}
    (hu : LocallyIntegrableOn u {z : ℝ × ℝ | 0 ≤ z.1})
    (hg : LocallyIntegrableOn g {z : ℝ × ℝ | 0 ≤ z.1})
    (hint : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ {z | 0 < z.1} →
      edgeDefect J u g w = 0)
    {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (ha0 : ∀ t, a (0, t) = 0) :
    edgeDefect J u g a = 0 := by
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.1} with hH
  have hHc : IsClosed H := isClosed_le continuous_const continuous_fst
  set η : ℝ → ℝ := fun r => Real.smoothTransition (r - 1) with hη
  have hηs : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hη0 : ∀ r, r < 1 → η r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hη1 : ∀ r, 2 < r → η r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hηb : ∀ r, |η r| ≤ 1 := fun r => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hdη : ∀ r, r < 1 ∨ 2 < r → deriv η r = 0 := by
    rintro r (hr | hr)
    · refine (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [Iio_mem_nhds hr] with y hy using hη0 y hy
    · refine (EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_).trans (deriv_const _ _)
      filter_upwards [Ioi_mem_nhds hr] with y hy using hη1 y hy
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, |deriv η r| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 2)
      (hηs.continuous_deriv (by simp)).continuousOn
    refine ⟨max M 0, fun r => ?_⟩
    by_cases hr : r ∈ Icc (1 : ℝ) 2
    · exact (hM r hr).trans (le_max_left _ _)
    · rw [hdη r (by rw [mem_Icc, not_and_or, not_le, not_le] at hr; exact hr), abs_zero]
      exact le_max_right _ _
  have ha' : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  obtain ⟨L, hL⟩ := ha'.lipschitzWith_of_hasCompactSupport hac
    one_ne_zero
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set c : ℕ → ℝ := fun n => n + 1 with hc
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  set b : ℕ → ℝ × ℝ → ℝ := fun n x => η (c n * x.1) * a x with hb
  have hbs : ∀ n, ContDiff ℝ ∞ (b n) := fun n =>
    (hηs.comp (contDiff_const.mul contDiff_fst)).mul ha
  have hbc : ∀ n, HasCompactSupport (b n) := fun n => hac.mul_left
  have hbint : ∀ n, tsupport (b n) ⊆ {z | 0 < z.1} := by
    intro n
    have h1 : tsupport (b n) ⊆ {z : ℝ × ℝ | 1 ≤ c n * z.1} :=
      closure_minimal
        (fun z hz => mem_ofPred_eq ▸ not_lt.1 fun h => hz (by simp [hb, hη0 (c n * z.1) h]))
        (isClosed_le continuous_const (continuous_const.mul continuous_fst))
    intro z hz
    exact pos_of_mul_pos_right (zero_lt_one.trans_le (h1 hz)) (hc0 n).le
  have hd : ∀ n (x e : ℝ × ℝ), fderiv ℝ (b n) x e
      = η (c n * x.1) * fderiv ℝ a x e + a x * (deriv η (c n * x.1) * (c n * e.1)) := by
    intro n x e
    have h1 : HasFDerivAt (fun y : ℝ × ℝ => η (c n * y.1))
        (deriv η (c n * x.1) • (c n • ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
      ((hηs.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_fst.const_mul (c n))
    have h2 := (h1.mul (ha.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [show b n = (fun y : ℝ × ℝ => η (c n * y.1)) * a from rfl, h2]
    simp
  set T := tsupport a
  have hT : IsCompact (H ∩ T) := hac.isCompact.inter_left hHc
  have huT : IntegrableOn u (H ∩ T) := hu.integrableOn_compact_subset inter_subset_left hT
  have hgT : IntegrableOn g (H ∩ T) := hg.integrableOn_compact_subset inter_subset_left hT
  have hda : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := hda.bounded_above_of_compact_support (hac.fderiv ℝ)
  obtain ⟨A, hA⟩ := ha.continuous.bounded_above_of_compact_support hac
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set B : ℝ × ℝ → ℝ := T.indicator fun x => A * ‖g x‖ + (1 + ‖J‖) * (D + L * (2 * M)) * ‖u x‖
    with hB
  have hBi : IntegrableOn B H := by
    rw [IntegrableOn, hB, integrable_indicator_iff hac.isCompact.measurableSet, IntegrableOn,
      Measure.restrict_restrict hac.isCompact.measurableSet, inter_comm]
    exact (hgT.norm.const_mul _).add (huT.norm.const_mul _)
  set F : (ℝ × ℝ → ℝ) → ℝ × ℝ → V := fun w x =>
    w x • g x + fderiv ℝ w x (1, 0) • u x + J (fderiv ℝ w x (0, 1) • u x) with hF
  have hlim : Tendsto (fun n => edgeDefect J u g (b n)) atTop (𝓝 (edgeDefect J u g a)) := by
    refine tendsto_integral_of_dominated_convergence B
      (fun n => (integrableOn_edgeDefect J hu hg (hbs n) (hbc n)).aestronglyMeasurable) hBi
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem hHc.measurableSet] with x hx
      by_cases hxT : x ∈ T
      · have hb1 : |b n x| ≤ A := by
          rw [hb, abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hηb _)).trans (by
            rw [← Real.norm_eq_abs]; exact hA x)
        have hb2 : |a x * (deriv η (c n * x.1) * c n)| ≤ L * (2 * M) := by
          rw [abs_mul, abs_mul, abs_of_pos (hc0 n)]
          by_cases h2 : 2 < c n * x.1
          · simp only [hdη _ (Or.inr h2), abs_zero, zero_mul, mul_zero]
            positivity
          have h1 : |a x| ≤ L * x.1 := by
            have h3 := hL.norm_sub_le x (0, x.2)
            rw [ha0, sub_zero, Real.norm_eq_abs] at h3
            refine h3.trans_eq ?_
            congr 1
            simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, sub_self, norm_zero,
              Real.norm_eq_abs]
            rw [max_eq_left (abs_nonneg _), abs_of_nonneg (show 0 ≤ x.1 from hx)]
          calc |a x| * (|deriv η (c n * x.1)| * c n)
              ≤ (L * x.1) * (M * c n) := by
                have := hc0 n
                exact mul_le_mul h1 (mul_le_mul_of_nonneg_right (hM _) this.le)
                  (by positivity) (mul_nonneg L.coe_nonneg hx)
            _ = L * M * (c n * x.1) := by ring
            _ ≤ L * M * 2 := by
                gcongr
                exact not_lt.1 h2
            _ = L * (2 * M) := by ring
        have hde : ∀ e : ℝ × ℝ, ‖e‖ ≤ 1 → |fderiv ℝ (b n) x e| ≤ D + L * (2 * M) := by
          intro e he
          rw [hd]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _) (hηb _)).trans ?_
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ a x).le_opNorm e).trans
              ((mul_le_of_le_one_right (norm_nonneg _) he).trans (hD x))
          · rw [← mul_assoc (deriv η _), ← mul_assoc, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _)
              ((norm_fst_le e).trans he)).trans hb2
        rw [hB, indicator_of_mem hxT]
        refine (norm_add₃_le ..).trans ?_
        have e1 := hde (1, 0) (by simp)
        have e2 := hde (0, 1) (by simp)
        have hJ : ‖J (fderiv ℝ (b n) x (0, 1) • u x)‖ ≤ ‖J‖ * ((D + L * (2 * M)) * ‖u x‖) :=
          (J.le_opNorm _).trans (by rw [norm_smul, Real.norm_eq_abs]; gcongr)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have e3 := mul_le_mul_of_nonneg_right e1 (norm_nonneg (u x))
        have e4 := mul_le_mul_of_nonneg_right hb1 (norm_nonneg (g x))
        linarith
      · rw [hB, indicator_of_notMem hxT]
        have : x ∉ tsupport (b n) := fun h => hxT (tsupport_mul_subset_right h)
        simp [image_eq_zero_of_notMem_tsupport this, fderiv_of_notMem_tsupport ℝ this]
    · filter_upwards [ae_restrict_mem hHc.measurableSet, ae_restrict_of_ae ae_fst_ne_zero]
        with x hx hx'
      have hpos : 0 < x.1 := lt_of_le_of_ne hx (Ne.symm hx')
      refine tendsto_nhds_of_eventually_eq ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / x.1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have h2 : 2 < c n * x.1 := by
        rw [← div_lt_iff₀ hpos]
        exact hN.trans (lt_of_le_of_lt (Nat.cast_le.2 hn) (lt_add_one _))
      simp only [hd, hdη _ (Or.inr h2)]
      simp [hb, hη1 _ h2]
  exact tendsto_nhds_unique hlim
    (by simp only [hint _ (hbs _) (hbc _) (hbint _)]; exact tendsto_const_nhds)

/-- **Reflection of weak solutions.** If the defect vanishes for tests of the open half plane and is
fixed by `σ` for all tests, the reflection of `u` solves the equation weakly on the plane. -/
theorem integral_reflectEdge_weak_dbar [CompleteSpace V] (J σ : V →L[ℝ] V)
    (hσ : ∀ x, σ (J x) = -J (σ x)) {u g : ℝ × ℝ → V}
    (hu : LocallyIntegrableOn u {z : ℝ × ℝ | 0 ≤ z.1})
    (hg : LocallyIntegrableOn g {z : ℝ × ℝ | 0 ≤ z.1})
    (hint : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ {z | 0 < z.1} →
      edgeDefect J u g w = 0)
    (hedge : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      σ (edgeDefect J u g w) = edgeDefect J u g w)
    {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    ∫ x, w x • reflectEdge (-σ) g x = -∫ x, (fderiv ℝ w x (1, 0) • reflectEdge σ u x
      + J (fderiv ℝ w x (0, 1) • reflectEdge σ u x)) := by
  set H : Set (ℝ × ℝ) := {z | 0 ≤ z.1} with hH
  have hHm : MeasurableSet H := measurableSet_le measurable_const measurable_fst
  let R : ℝ × ℝ → ℝ × ℝ := fun z => (-z.1, z.2)
  set w' : ℝ × ℝ → ℝ := w ∘ R with hw'
  have hRs : ContDiff ℝ ∞ R := contDiff_fst.neg.prodMk contDiff_snd
  have hw's : ContDiff ℝ ∞ w' := hw.comp hRs
  have hw'c : HasCompactSupport w' :=
    hwc.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
  have hwd : ∀ x e, fderiv ℝ w' x e = fderiv ℝ w (R x) (-e.1, e.2) := by
    intro x e
    have h1 := (hw.differentiable (by simp) (R x)).hasFDerivAt.comp x
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).neg.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x)))
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A e) h1.fderiv
  set F : (ℝ × ℝ → ℝ) → ℝ × ℝ → V := fun v x =>
    v x • g x + fderiv ℝ v x (1, 0) • u x + J (fderiv ℝ v x (0, 1) • u x) with hF
  have hFi : ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v → IntegrableOn (F v) H :=
    fun hv hvc => integrableOn_edgeDefect J hu hg hv hvc
  set P : ℝ × ℝ → V := fun x => w x • reflectEdge (-σ) g x +
    (fderiv ℝ w x (1, 0) • reflectEdge σ u x
    + J (fderiv ℝ w x (0, 1) • reflectEdge σ u x)) with hP
  have hPR : ∀ᵐ x : ℝ × ℝ, P x = H.indicator (F w) x + -σ (H.indicator (F w') (R x)) := by
    filter_upwards [ae_fst_ne_zero] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : x ∉ H := h.not_ge
      have h2 : R x ∈ H := neg_nonneg.2 h.le
      have h3 : R (R x) = x := by simp [R]
      rw [indicator_of_notMem h1, indicator_of_mem h2]
      simp only [hP, hF, hwd, reflectEdge, if_neg h.not_ge]
      simp only [hw', Function.comp_apply, h3, map_add, map_smul, hσ, neg_apply, smul_neg]
      rw [neg_zero, show ((-1, 0) : ℝ × ℝ) = -(1, 0) by simp, map_neg, neg_smul]
      simp only [R]
      abel
    · rw [indicator_of_mem (show x ∈ H from le_of_lt h),
        indicator_of_notMem (s := H) (a := R x) (by simp [hH, R, h])]
      simp only [hP, hF, reflectEdge, if_pos h.le, map_zero, neg_zero, add_zero]
      abel
  have hI₁ : Integrable (H.indicator (F w)) := (integrable_indicator_iff hHm).2 (hFi hw hwc)
  have hI₂ : Integrable (H.indicator (F w')) := (integrable_indicator_iff hHm).2 (hFi hw's hw'c)
  have hI₃ : Integrable fun x => H.indicator (F w') (R x) :=
    (measurePreserving_negFst.integrable_comp_emb measurableEmbedding_negFst).2 hI₂
  have hPint : ∫ x, P x = 0 := by
    rw [integral_congr_ae hPR, integral_add (g := fun x => -σ (H.indicator (F w') (R x))) hI₁
      ((σ.integrable_comp hI₃).neg), integral_neg, σ.integral_comp_comm hI₃,
      measurePreserving_negFst.integral_comp measurableEmbedding_negFst (H.indicator (F w')),
      integral_indicator hHm, integral_indicator hHm]
    change edgeDefect J u g w + -σ (edgeDefect J u g w') = 0
    rw [hedge w' hw's hw'c, ← sub_eq_add_neg]
    have hsub : edgeDefect J u g (w - w') = edgeDefect J u g w - edgeDefect J u g w' := by
      rw [edgeDefect, edgeDefect, edgeDefect, ← integral_sub (hFi hw hwc) (hFi hw's hw'c)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [F]
      rw [fderiv_sub (hw.differentiable (by simp) x) (hw's.differentiable (by simp) x)]
      simp only [Pi.sub_apply, sub_apply, sub_smul, map_sub]
      abel
    rw [← hsub]
    exact edgeDefect_eq_zero J hu hg hint (hw.sub hw's)
      (hwc.sub hw'c) fun t => by simp [hw', R]
  have hrl : ∀ τ : V →L[ℝ] V, ∀ {f : ℝ × ℝ → V}, LocallyIntegrableOn f H → ∀ {k : ℝ × ℝ → ℝ},
      Continuous k → HasCompactSupport k → Integrable (fun x => k x • reflectEdge τ f x) := by
    intro τ f hf k hk hkc
    have hk' : HasCompactSupport (k ∘ R) :=
      hkc.comp_homeomorph ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ))
    have i1 : Integrable (H.indicator fun x => k x • f x) :=
      (integrable_indicator_iff hHm).2 (integrableOn_halfPlane_smul hf hk hkc)
    have i2 : Integrable fun x => τ (H.indicator (fun y => (k ∘ R) y • f y) (R x)) :=
      τ.integrable_comp ((measurePreserving_negFst.integrable_comp_emb measurableEmbedding_negFst).2
        ((integrable_indicator_iff hHm).2
          (integrableOn_halfPlane_smul hf (hk.comp hRs.continuous) hk')))
    refine (i1.add i2).congr ?_
    filter_upwards [ae_fst_ne_zero] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [reflectEdge, R, hH, h.not_ge, neg_nonneg.2 h.le]
    · simp [reflectEdge, R, hH, h.le, h]
  have hd : ∀ e, Continuous (fun x => fderiv ℝ w x e) ∧ HasCompactSupport fun x => fderiv ℝ w x e :=
    fun e => ⟨(hw.continuous_fderiv (by simp)).clm_apply continuous_const,
      hwc.fderiv_apply (𝕜 := ℝ) e⟩
  have j1 := hrl (-σ) hg hw.continuous hwc
  have j2 : Integrable fun x => fderiv ℝ w x (1, 0) • reflectEdge σ u x
      + J (fderiv ℝ w x (0, 1) • reflectEdge σ u x) :=
    (hrl σ hu (hd _).1 (hd _).2).add (J.integrable_comp (hrl σ hu (hd _).1 (hd _).2))
  rw [hP, integral_add j1 j2] at hPint
  exact eq_neg_of_add_eq_zero_left hPint

end FloerAnalysis.LP
