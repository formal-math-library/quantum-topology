/-
The polynomials whose roots are the values of a function with several values.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Asymptotics
import Canon.Lemmas.EmbeddedContact.ManyValued.Current
import Canon.Lemmas.EmbeddedContact.ThickCurve.SectionForm
import Canon.Lemmas.SymmetricProduct.Transition
import Mathlib.Analysis.Calculus.LogDeriv
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ManyValued.Asymptotics.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Plane

/-!
# Polynomials with given roots

Let `y x i` be finitely many numbers without order that depend on `x`. They are the roots of a
monic polynomial. If the numbers are the values of a many-valued holomorphic function for the
standard complex structure, then the polynomial is a holomorphic function of two variables. The
closed two-forms of the zeros of its multiples tend to the graph of the roots.

## Main definition

* `EmbeddedContact.rootProduct y`: these polynomials.

## Main results

* `EmbeddedContact.IsManyValued.analyticOnNhd_rootProduct`: they are holomorphic.
* `EmbeddedContact.tendsto_integral_windingForm_rootProduct`: the limit of the forms of the zeros.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {y : ℂ → Fin N → ℂ}

/-- The polynomials with the roots `y x i`. -/
def rootProduct (y : ℂ → Fin N → ℂ) (p : ℂ × ℂ) : ℂ := ∏ i, (p.2 - y p.1 i)

variable {K : ℝ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

open StableMappingClass.Moduli in
/-- The power sums are holomorphic for the standard structure. -/
theorem IsManyValued.differentiableOn_sum_pow (h : IsManyValued K (ball 0 1) g a c y y')
    (hac : ∀ᵐ x, x ∈ ball 0 1 → ∀ i, y' x i I = I * y' x i 1) (k : ℕ) :
    DifferentiableOn ℂ (fun x => ∑ i, y x i ^ k) (ball 0 1) := by
  have hc := h.continuousOn (fun z => z ^ k) (by fun_prop)
  obtain ⟨f, hf, hae⟩ := exists_differentiableOn_ae_eq isOpen_ball
    (hc.locallyIntegrableOn measurableSet_ball) fun φ hφ hφc hφs => by
      obtain ⟨ρ, hρ, hρs⟩ := exists_pos_lt_subset_ball one_pos (isClosed_tsupport φ) hφs
      rw [(h.isWeakDeriv_sum_pow one_pos hρ.2 1 k).integral_mul_wirtingerBar
        (h.isWeakDeriv_sum_pow one_pos hρ.2 I k) hφ hφc hρs, neg_eq_zero]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hac] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · have h1 : ∑ i, k * y x i ^ (k - 1) * y' x i I =
            I * ∑ i, k * y x i ^ (k - 1) * y' x i 1 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hx (hφs hxφ) i]; ring
        rw [h1, ← mul_assoc, I_mul_I]
        simp
      · simp [image_eq_zero_of_notMem_tsupport hxφ]
  exact hf.congr (Measure.eqOn_open_of_ae_eq hae isOpen_ball hc hf.continuousOn)

/-- **The polynomials are holomorphic** for the standard structure. -/
theorem IsManyValued.analyticOnNhd_rootProduct (h : IsManyValued K (ball 0 1) g a c y y')
    (hac : ∀ᵐ x, x ∈ ball 0 1 → ∀ i, y' x i I = I * y' x i 1) :
    AnalyticOnNhd ℂ (rootProduct y) (ball 0 1 ×ˢ univ) := by
  have h1 (k : ℕ) :
      DifferentiableOn ℂ (fun x => (Finset.univ.val.map (y x)).esymm k) (ball 0 1) := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [Multiset.esymm]
      have h2 (x : ℂ) : (Finset.univ.val.map (y x)).esymm k = (k : ℂ)⁻¹ * ((-1) ^ (k + 1) *
          ∑ a ∈ Finset.antidiagonal k with a.1 < k, (-1) ^ a.1 *
            (Finset.univ.val.map (y x)).esymm a.1 * ∑ i, y x i ^ a.2) := by
        rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 hk.ne'), Multiset.mul_esymm_eq_sum]
        simp only [Multiset.map_map, Function.comp_def]
        rfl
      simp only [h2]
      refine (DifferentiableOn.fun_sum fun a ha => ?_).const_mul _ |>.const_mul _
      exact ((ih a.1 (Finset.mem_filter.1 ha).2).const_mul _).mul
        (h.differentiableOn_sum_pow hac a.2)
  have h2 (p : ℂ × ℂ) : rootProduct y p = ∑ j ∈ Finset.range (N + 1),
      (-1) ^ j * ((Finset.univ.val.map (y p.1)).esymm j * p.2 ^ (N - j)) := by
    have h3 := congrArg (Polynomial.eval p.2)
      (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map (y p.1)))
    rw [Multiset.map_map] at h3
    change Polynomial.eval p.2 (∏ i, (Polynomial.X - Polynomial.C (y p.1 i))) = _ at h3
    rw [Polynomial.eval_prod, Polynomial.eval_finsetSum] at h3
    simpa [rootProduct] using h3
  rw [funext h2]
  refine Finset.analyticOnNhd_fun_sum _ fun j _ => analyticOnNhd_const.mul (AnalyticOnNhd.mul ?_
    (analyticOnNhd_snd.pow _))
  exact ((h1 j).analyticOnNhd isOpen_ball).comp analyticOnNhd_fst fun p hp => hp.1

/-- The polynomials are differentiable along the second factor. -/
theorem differentiableAt_rootProduct (y : ℂ → Fin N → ℂ) (x w : ℂ) :
    DifferentiableAt ℂ (fun w => rootProduct y (x, w)) w := by
  change DifferentiableAt ℂ (fun w => ∏ i, (w - y x i)) w
  fun_prop

/-- The derivative along the second factor is complex linear. -/
theorem fderiv_rootProduct {p : ℂ × ℂ} (hF : DifferentiableAt ℝ (rootProduct y) p) (a : ℂ) :
    fderiv ℝ (rootProduct y) p (0, a) = a * deriv (fun w => rootProduct y (p.1, w)) p.2 := by
  have h1 : HasFDerivAt (fun w : ℂ => (p.1, w)) (.inr ℝ ℂ ℂ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h2 := HasFDerivAt.comp (f := fun w : ℂ => (p.1, w)) p.2 hF.hasFDerivAt h1
  have h3 := (differentiableAt_rootProduct y p.1 p.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h4 := DFunLike.congr_fun (h2.unique h3) a
  simpa using h4

/-- The logarithmic derivative along the second factor. -/
theorem fderiv_rootProduct_div {p : ℂ × ℂ} (hF : DifferentiableAt ℝ (rootProduct y) p)
    (h0 : rootProduct y p ≠ 0) :
    fderiv ℝ (rootProduct y) p (0, 1) / rootProduct y p = ∑ i, (p.2 - y p.1 i)⁻¹ := by
  have h1 := Finset.prod_ne_zero_iff.1 h0
  have h2 := logDeriv_prod (s := Finset.univ) (f := fun i w => w - y p.1 i) (x := p.2) h1
    fun i _ => by fun_prop
  rw [fderiv_rootProduct hF, one_mul]
  refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [logDeriv_apply]

/-- The one-form of the phase along the second factor. -/
theorem sectionForm_rootProduct {p : ℂ × ℂ} (hF : DifferentiableAt ℝ (rootProduct y) p) (c a : ℂ) :
    sectionForm (fun q => c * rootProduct y q) 0 p (0, a) =
      Real.smoothTransition (8 * ‖c * rootProduct y p‖ ^ 2 - 5) *
        (a * (fderiv ℝ (rootProduct y) p (0, 1) / rootProduct y p)).im := by
  rw [sectionForm_apply, cutInverse]
  rcases eq_or_ne (c * rootProduct y p) 0 with h0 | h0
  · simp [h0, Real.smoothTransition.zero_of_nonpos]
  have h1 : fderiv ℝ (fun q => c * rootProduct y q) p (0, a) =
      c * (a * fderiv ℝ (rootProduct y) p (0, 1)) := by
    rw [fderiv_const_mul hF, smul_apply, fderiv_rootProduct hF, fderiv_rootProduct hF, one_mul]
    rfl
  have h2 : conj (c * rootProduct y p) * (c * (a * fderiv ℝ (rootProduct y) p (0, 1))) =
      (‖c * rootProduct y p‖ ^ 2 : ℝ) *
        (a * (fderiv ℝ (rootProduct y) p (0, 1) / rootProduct y p)) := by
    rw [ofReal_pow, ← conj_mul']
    have h3 : rootProduct y p ≠ 0 := right_ne_zero_of_mul h0
    field_simp
  rw [covariantDeriv, h1]
  simp only [Pi.zero_apply, zero_apply, ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero]
  rw [h2, im_ofReal_mul, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

/-- Integrals with a simple pole. -/
theorem integrable_mul_inv_sub {k : ℂ → ℂ} (hk : Continuous k) {M r : ℝ} (hM : ∀ w, ‖k w‖ ≤ M)
    (hr : ∀ w, r < ‖w‖ → k w = 0) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    Integrable (fun w => k w * (w - a)⁻¹) ∧
      ∫ w, ‖k w * (w - a)⁻¹‖ ≤ M * ∫ u in closedBall (0 : ℂ) (r + 1), ‖u⁻¹‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : IntegrableOn (fun u : ℂ => ‖u⁻¹‖) (closedBall 0 (r + 1)) :=
    (StableMappingClass.Moduli.locallyIntegrable_inv.integrableOn_isCompact
      (isCompact_closedBall 0 (r + 1))).norm
  have h2 : Integrable ((closedBall (0 : ℂ) (r + 1)).indicator fun u => M * ‖u⁻¹‖) :=
    (integrable_indicator_iff measurableSet_closedBall).2 (h1.const_mul M)
  have h3 (u : ℂ) : ‖k (u + a) * u⁻¹‖ ≤
      (closedBall (0 : ℂ) (r + 1)).indicator (fun u => M * ‖u⁻¹‖) u := by
    by_cases hu : u ∈ closedBall (0 : ℂ) (r + 1)
    · rw [indicator_of_mem hu, norm_mul]
      gcongr
      exact hM _
    · rw [indicator_of_notMem hu, hr _ ?_, zero_mul, norm_zero]
      rw [mem_closedBall_zero_iff, not_le] at hu
      have := norm_sub_le (u + a) a
      rw [add_sub_cancel_right] at this
      linarith
  have h4 : Integrable fun u => k (u + a) * u⁻¹ := h2.mono'
    ((hk.comp (continuous_id.add continuous_const)).aestronglyMeasurable.mul
      measurable_inv.aestronglyMeasurable) (.of_forall h3)
  have e (w : ℂ) : k w * (w - a)⁻¹ = (fun u => k (u + a) * u⁻¹) (w - a) := by simp
  simp only [e]
  refine ⟨h4.comp_sub_right a, ?_⟩
  rw [integral_sub_right_eq_self (fun u => ‖k (u + a) * u⁻¹‖) a]
  refine (integral_mono h4.norm h2 h3).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, integral_const_mul]

open StableMappingClass.Moduli in
/-- The formula of Cauchy and Pompeiu for a real function. -/
theorem integral_mul_inv_sub {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : ℂ) :
    ∫ w, (fderiv ℝ φ w 1 + I * fderiv ℝ φ w I) * (w - a)⁻¹ = -(2 * Real.pi * φ a) := by
  have h0 : ContDiff ℝ 1 fun w => (φ (w + a) : ℂ) :=
    (ofRealCLM.contDiff.comp (hφ.comp (contDiff_id.add contDiff_const))).of_le (by simp)
  have h1 := integral_wirtingerBar_div h0
    ((hc.comp_homeomorph (Homeomorph.addRight a)).comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero)
  have h2 (z : ℂ) : wirtingerBar (fun w => (φ (w + a) : ℂ)) z =
      (fderiv ℝ φ (z + a) 1 + I * fderiv ℝ φ (z + a) I) / 2 := by
    have h3 (v : ℂ) : fderiv ℝ (fun w => (φ (w + a) : ℂ)) z v = fderiv ℝ φ (z + a) v := by
      have h4 := ofRealCLM.hasFDerivAt.comp z
        ((hφ.differentiable (by simp) (z + a)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const a))
      exact DFunLike.congr_fun h4.fderiv v
    rw [wirtingerBar, h3, h3]
  rw [← integral_add_right_eq_self _ a]
  simp only [h2, add_sub_cancel_right, zero_add] at h1 ⊢
  have h5 : ∫ x, (fderiv ℝ φ (x + a) 1 + I * fderiv ℝ φ (x + a) I) * x⁻¹ =
      2 * ∫ x, (fderiv ℝ φ (x + a) 1 + I * fderiv ℝ φ (x + a) I) / 2 / x := by
    rw [← integral_const_mul]
    congr 1 with x
    ring
  rw [h5, h1]
  ring

/-- **The forms of the zeros** of multiples of the polynomial tend to the graph of the roots. -/
theorem tendsto_integral_windingForm_rootProduct (hy : ∀ x i, ‖y x i‖ ≤ 1)
    (hF : ContDiffOn ℝ ∞ (rootProduct y) (ball 0 1 ×ˢ univ)) {f : ℂ × ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ ball 0 1 ×ˢ univ) :
    Tendsto (fun n : ℕ => ∫ p, f p * windingForm (fun q => (n + 1 : ℂ) * rootProduct y q) 0 p
      ![(0, 1), (0, I)]) atTop (𝓝 (∫ x in ball 0 1, ∑ i, f (x, y x i))) := by
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  set L : ℂ × ℂ → ℂ := fun p => fderiv ℝ (rootProduct y) p (0, 1) / rootProduct y p with hL
  set q : ℂ × ℂ → ℂ := fun p => fderiv ℝ f p (0, 1) + I * fderiv ℝ f p (0, I) with hq
  have hf' (a : ℂ × ℂ) : Continuous fun p => fderiv ℝ f p a :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqc : Continuous q := (continuous_ofReal.comp (hf' _)).add
    (continuous_const.mul (continuous_ofReal.comp (hf' _)))
  have hf0 {p : ℂ × ℂ} (hp : p ∉ tsupport f) : fderiv ℝ f p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
  have hq0 {p : ℂ × ℂ} (hp : p ∉ tsupport f) : q p = 0 := by simp [hq, hf0 hp]
  have hqs : HasCompactSupport q := .intro hc.isCompact fun p hp => hq0 hp
  obtain ⟨M, hM⟩ := hqc.bounded_above_of_compact_support hqs
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hqr (p : ℂ × ℂ) (hp : r < ‖p.2‖) : q p = 0 := hq0 fun h =>
    hp.not_ge ((norm_snd_le p).trans (mem_closedBall_zero_iff.1 (hr h)))
  have hFd {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) :
      DifferentiableAt ℝ (rootProduct y) p :=
    (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  -- the logarithmic derivative on a fibre
  have hfib {x : ℂ} (hx : x ∈ ball (0 : ℂ) 1) :
      (fun w => q (x, w) * L (x, w)) =ᵐ[volume] fun w => ∑ i, q (x, w) * (w - y x i)⁻¹ := by
    have h1 : ∀ᵐ w, w ∉ range (y x) :=
      measure_eq_zero_iff_ae_notMem.1 ((finite_range (y x)).measure_zero volume)
    filter_upwards [h1] with w hw
    have h2 : rootProduct y (x, w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ h =>
      hw ⟨i, (sub_eq_zero.1 h).symm⟩
    rw [← Finset.mul_sum, hL]
    exact congrArg _ (fderiv_rootProduct_div (hFd ⟨hx, mem_univ w⟩) h2)
  have hfibi (x : ℂ) (i : Fin N) := integrable_mul_inv_sub (k := fun w => q (x, w))
    (hqc.comp (continuous_const.prodMk continuous_id)) (fun w => hM _) (fun w hw => hqr _ hw)
      (hy x i)
  have hqU (p : ℂ × ℂ) (hp : p ∉ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) : q p = 0 :=
    hq0 fun h => hp (hs h)
  have hqL : Integrable fun p => q p * L p := by
    have h1 : AEStronglyMeasurable (fun p => q p * L p)
        (volume.restrict (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ))) :=
      hqc.aestronglyMeasurable.mul ((((hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
        continuousOn_const).aestronglyMeasurable hU.measurableSet).div₀
          (hF.continuousOn.aestronglyMeasurable hU.measurableSet))
    have h2 : AEStronglyMeasurable (fun p => q p * L p) := by
      have h3 := (aestronglyMeasurable_indicator_iff hU.measurableSet).2 h1
      rwa [indicator_eq_self.2 fun p hp => by_contra fun h => hp (by simp [hqU p h])] at h3
    refine (integrable_prod_iff h2).2 ⟨.of_forall fun x => ?_, ?_⟩
    · by_cases hx : x ∈ ball (0 : ℂ) 1
      · exact (integrable_finsetSum _ fun i _ => (hfibi x i).1).congr (hfib hx).symm
      · simp [hqU (x, _) fun h => hx h.1]
    · set C := N * (M * ∫ u in closedBall (0 : ℂ) (r + 1), ‖u⁻¹‖)
      refine Integrable.mono' (g := (ball (0 : ℂ) 1).indicator fun _ => C)
        ((integrable_indicator_iff measurableSet_ball).2
          (integrableOn_const measure_ball_lt_top.ne))
        h2.norm.integral_prod_right' (.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      by_cases hx : x ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hx]
        refine (integral_congr_ae ((hfib hx).fun_comp norm)).trans_le ?_
        refine (integral_mono (integrable_finsetSum Finset.univ fun i _ => (hfibi x i).1).norm
          (integrable_finsetSum Finset.univ fun i _ => (hfibi x i).1.norm)
            fun w => norm_sum_le _ _).trans ?_
        rw [integral_finsetSum _ fun i _ => (hfibi x i).1.norm]
        refine (Finset.sum_le_sum fun i _ => (hfibi x i).2).trans_eq ?_
        simp [C]
      · simp [indicator_of_notMem hx, hqU (x, _) fun h => hx h.1]
  -- the integral of the limit
  have hlim : ∫ p, (q p * L p).re = -(2 * Real.pi * ∫ x in ball 0 1, ∑ i, f (x, y x i)) := by
    refine (reCLM.integral_comp_comm hqL).trans ?_
    have h1 : ∫ p, q p * L p = ∫ x, (((ball (0 : ℂ) 1).indicator (fun x =>
        -(2 * Real.pi * ∑ i, f (x, y x i))) x : ℝ) : ℂ) := by
      rw [Measure.volume_eq_prod, integral_prod _ hqL]
      congr 1 with x
      by_cases hx : x ∈ ball (0 : ℂ) 1
      · rw [indicator_of_mem hx, integral_congr_ae (hfib hx),
          integral_finsetSum _ fun i _ => (hfibi x i).1]
        have h2 : ContDiff ℝ ∞ fun w => f (x, w) := hf.comp (contDiff_const.prodMk contDiff_id)
        have h3 : HasCompactSupport fun w => f (x, w) :=
          .intro (isCompact_closedBall 0 r) fun w hw => image_eq_zero_of_notMem_tsupport fun h =>
            hw (mem_closedBall_zero_iff.2 ((norm_snd_le (x, w)).trans
              (mem_closedBall_zero_iff.1 (hr h))))
        have h4 (w a : ℂ) : fderiv ℝ (fun w => f (x, w)) w a = fderiv ℝ f (x, w) (0, a) :=
          DFunLike.congr_fun (HasFDerivAt.comp (f := fun w : ℂ => (x, w)) w
            (hf.differentiable (by simp) (x, w)).hasFDerivAt
              ((hasFDerivAt_const x w).prodMk (hasFDerivAt_id w))).fderiv a
        have h5 (i) := integral_mul_inv_sub h2 h3 (y x i)
        simp only [h4] at h5
        rw [Finset.sum_congr rfl fun i _ => h5 i]
        push_cast
        rw [Finset.mul_sum, Finset.sum_neg_distrib]
      · simp [indicator_of_notMem hx, hqU (x, _) fun h => hx h.1]
    rw [h1, integral_complex_ofReal, reCLM_apply, ofReal_re, integral_indicator measurableSet_ball,
      integral_neg, integral_const_mul]
  -- the integrals of the forms
  have hn (n : ℕ) : ∫ p, Real.smoothTransition (8 * ‖(n + 1 : ℂ) * rootProduct y p‖ ^ 2 - 5) *
      (q p * L p).re = -(2 * Real.pi * ∫ p, f p * windingForm (fun q => (n + 1 : ℂ) *
        rootProduct y q) 0 p ![(0, 1), (0, I)]) := by
    set W : ℂ × ℂ → ℂ := fun q => (n + 1 : ℂ) * rootProduct y q
    have hW : ContDiffOn ℝ ∞ W (ball 0 1 ×ˢ univ) := contDiffOn_const.mul hF
    have hβ := contDiffOn_sectionForm hU hW (A := 0) contDiffOn_const
    have hβ' (a : ℂ × ℂ) : ContDiffOn ℝ 1 (fun p => sectionForm W 0 p a) (ball 0 1 ×ˢ univ) :=
      (hβ.of_le (by simp)).clm_apply contDiffOn_const
    obtain ⟨i₁, e₁⟩ := integral_mul_fderiv_add hU (hf.of_le (by simp)) hc hs (hβ' (0, I)) (0, 1)
    obtain ⟨i₂, e₂⟩ := integral_mul_fderiv_add hU (hf.of_le (by simp)) hc hs (hβ' (0, 1)) (0, I)
    have e₃ := integral_sub i₁ i₂
    rw [e₁, e₂, sub_zero] at e₃
    have i₃ : Integrable fun p => f p * windingForm W 0 p ![(0, 1), (0, I)] :=
      integrable_mul_of_tsupport hU hf.continuous hc hs
        ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
          (contDiffOn_windingForm hU hW contDiffOn_const).continuousOn)
    have e₄ := integral_sub (i₁.sub i₂) (i₃.const_mul (2 * Real.pi))
    rw [integral_const_mul] at e₄
    simp only [Pi.sub_apply] at e₄
    rw [e₃, zero_sub] at e₄
    rw [← e₄]
    congr 1 with p
    by_cases hp : p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)
    · have h1 := (hβ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
      have h2 (a b : ℂ × ℂ) : fderiv ℝ (fun p => sectionForm W 0 p a) p b =
          fderiv ℝ (sectionForm W 0) p b a := by
        rw [fderiv_clm_apply h1 (differentiableAt_const _)]
        simp
      have h3 := windingForm_apply h1 (0, 1) (0, I)
      rw [h2, h2, mul_left_comm, h3, sectionForm_rootProduct (hFd hp),
        sectionForm_rootProduct (hFd hp)]
      simp only [hq, one_mul, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    · have h1 : f p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hs h)
      simp [hqU p hp, h1, hf0 fun h => hp (hs h)]
  have key : Tendsto (fun n : ℕ => ∫ p, Real.smoothTransition
      (8 * ‖(n + 1 : ℂ) * rootProduct y p‖ ^ 2 - 5) * (q p * L p).re) atTop
        (𝓝 (∫ p, (q p * L p).re)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖q p * L p‖) (fun n => ?_) hqL.norm
      (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · have h1 : AEStronglyMeasurable (fun p => Real.smoothTransition
          (8 * ‖(n + 1 : ℂ) * rootProduct y p‖ ^ 2 - 5) * (q p * L p).re)
          (volume.restrict (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ))) := by
        refine AEStronglyMeasurable.mul ?_ hqL.re.1.restrict
        exact (Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.mul
          ((continuousOn_const.mul hF.continuousOn).norm.pow 2)).sub
            continuousOn_const)).aestronglyMeasurable hU.measurableSet
      have h3 := (aestronglyMeasurable_indicator_iff hU.measurableSet).2 h1
      rwa [indicator_eq_self.2 fun p hp => by_contra fun h => hp (by simp [hqU p h])] at h3
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (abs_re_le_norm _)
    · rcases eq_or_ne (rootProduct y p) 0 with h0 | h0
      · simp [hL, h0]
      refine tendsto_const_nhds.congr' ?_
      have h1 : Tendsto (fun n : ℕ => ‖(n + 1 : ℂ) * rootProduct y p‖) atTop atTop := by
        have h2 (n : ℕ) : ‖(n + 1 : ℂ) * rootProduct y p‖ = (n + 1) * ‖rootProduct y p‖ := by
          rw [norm_mul]
          congr 1
          exact_mod_cast Complex.norm_natCast (n + 1)
        simp only [h2]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (norm_pos_iff.2 h0)
      filter_upwards [h1.eventually_ge_atTop 1] with n hn
      rw [Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]
  rw [hlim] at key
  simp only [hn] at key
  have h1 := key.neg.const_mul (2 * Real.pi)⁻¹
  simpa only [neg_neg, inv_mul_cancel_left₀ Real.two_pi_pos.ne'] using h1

end EmbeddedContact
