/-
The Poincaré lemma in mean square on a bounded convex set, by cone primitives with a good centre.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Poincaré lemma in mean square on convex sets

Let `U` be a bounded open convex set of a finite-dimensional space of dimension `n`, with
diameter at most `R`.  The cone primitive of a one-form from a centre `a` differs from being a
primitive by an integral of the curl over segments from `a`.  Averaged over the centres in `U`
the square of this error is at most `R² 2ⁿ` times the square of the curl, because for each `s`
one of `x ↦ a + s (x - a)` and `a ↦ a + s (x - a)` shrinks volumes by at most `2⁻ⁿ`.  So some
centre is good.

* `AveragedPoincare.exists_primitive`: a smooth one-form on `U` is within `R 2^(n/2)` times the
  `L²` norm of its curl of an exact form, in `L²`.
* `AveragedPoincare.exists_constant`: a function is within the same multiple of the `L²` norm of
  its differential of a constant.
-/

open Set MeasureTheory Module
open scoped Topology ContDiff ENNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace AveragedPoincare

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The curl of a one-form: the antisymmetrisation of its differential. -/
def curl (β : E → E →L[ℝ] F) (x : E) : E →L[ℝ] E →L[ℝ] F :=
  fderiv ℝ β x - (fderiv ℝ β x).flip

/-- The cone primitive of a one-form with centre `a`. -/
def conePrimitive (β : E → E →L[ℝ] F) (a x : E) : F :=
  ∫ s in (0 : ℝ)..1, β (a + s • (x - a)) (x - a)

/-- Segments between points of a convex set stay in it. -/
theorem segment_mem {V : Set E} (hV : Convex ℝ V) {a x : E} (ha : a ∈ V) (hx : x ∈ V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : a + s • (x - a) ∈ V := by
  have h := hV ha hx (sub_nonneg.2 hs.2) hs.1 (by ring)
  convert h using 1
  module

section Derivative

variable [FiniteDimensional ℝ E]

/-- The cone primitive of a smooth one-form on an open convex set is smooth on it. -/
theorem contDiffOn_conePrimitive {V : Set E} (hVo : IsOpen V) (hVc : Convex ℝ V)
    {β : E → E →L[ℝ] F} (hβ : ContDiffOn ℝ ∞ β V) {a : E} (ha : a ∈ V) :
    ContDiffOn ℝ ∞ (conePrimitive β a) V := by
  have hγ : ContDiff ℝ ∞ fun y : E × ℝ => a + y.2 • (y.1 - a) := by fun_prop
  refine StarConvexPrimitive.contDiffOn_parametric_intervalIntegral hVo
    (hVo.preimage hγ.continuous) (fun x hx s hs => segment_mem hVc ha hx hs)
    (f := fun y : E × ℝ => β (a + y.2 • (y.1 - a)) (y.1 - a)) ?_
  exact (hβ.comp hγ.contDiffOn fun y hy => hy).clm_apply (by fun_prop)

/-- The error of the cone primitive is an integral of the curl along the segment. -/
theorem fderiv_conePrimitive_sub [CompleteSpace F] {V : Set E} (hVo : IsOpen V)
    (hVc : Convex ℝ V) {β : E → E →L[ℝ] F} (hβ : ContDiffOn ℝ ∞ β V) {a x : E} (ha : a ∈ V)
    (hx : x ∈ V) (v : E) :
    fderiv ℝ (conePrimitive β a) x v - β x v =
      ∫ s in (0 : ℝ)..1, s • curl β (a + s • (x - a)) v (x - a) := by
  set f : E × ℝ → F := fun y => β (a + y.2 • (y.1 - a)) (y.1 - a) with hf
  set W : Set (E × ℝ) := (fun y : E × ℝ => a + y.2 • (y.1 - a)) ⁻¹' V with hWdef
  have hγ : ContDiff ℝ ∞ fun y : E × ℝ => a + y.2 • (y.1 - a) := by fun_prop
  have hW : IsOpen W := hVo.preimage hγ.continuous
  have hfW : ContDiffOn ℝ ∞ f W :=
    (hβ.comp hγ.contDiffOn fun y hy => hy).clm_apply (by fun_prop)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (x, s) ∈ W := fun s hs => segment_mem hVc ha hx hs
  have h1 : HasFDerivAt (conePrimitive β a)
      (∫ s in (0 : ℝ)..1, (fderiv ℝ f (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    StarConvexPrimitive.hasFDerivAt_intervalIntegral hW (hfW.of_le (by simp)) hseg
  set y : ℝ → E := fun s => a + s • (x - a) with hy
  set A : ℝ → E →L[ℝ] E →L[ℝ] F := fun s => fderiv ℝ β (y s) with hA
  have hymem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ V := hseg
  have hbc : ContinuousOn (fun s => β (y s)) (Icc 0 1) :=
    hβ.continuousOn.comp (by fun_prop) hymem
  have hAc : ContinuousOn A (Icc 0 1) :=
    (hβ.continuousOn_fderiv_of_isOpen hVo (by simp)).comp (by fun_prop) hymem
  have hβd : ∀ z ∈ V, HasFDerivAt β (fderiv ℝ β z) z := fun z hz =>
    ((hβ.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hz)).hasFDerivAt
  -- the derivative in the point
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, (fderiv ℝ f (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ) v =
      s • A s v (x - a) + β (y s) v := by
    intro s hs
    have hd : HasFDerivAt (fun x' : E => f (x', s))
        ((fderiv ℝ f (x, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
      have hdf : HasFDerivAt f (fderiv ℝ f (x, s)) (x, s) :=
        ((hfW.differentiableOn (by simp)).differentiableAt (hW.mem_nhds (hseg s hs))).hasFDerivAt
      exact hdf.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
    have hin : HasFDerivAt (fun x' : E => a + s • (x' - a)) (s • ContinuousLinearMap.id ℝ E) x :=
      (((hasFDerivAt_id x).sub_const a).const_smul s).const_add a
    have hd' := (((hβd _ (hymem s hs)).comp x hin).clm_apply ((hasFDerivAt_id x).sub_const a))
    rw [hd.unique hd']
    simp [hA, hy, add_comm]
  -- integrability
  have hint : ∀ g : ℝ → F, ContinuousOn g (Icc 0 1) → IntervalIntegrable g volume 0 1 :=
    fun g hg => hg.intervalIntegrable_of_Icc zero_le_one
  have hc1 : ContinuousOn (fun s => s • A s v (x - a) + β (y s) v) (Icc 0 1) :=
    (continuousOn_id.smul ((hAc.clm_apply continuousOn_const).clm_apply continuousOn_const)).add
      (hbc.clm_apply continuousOn_const)
  have hc2 : ContinuousOn (fun s => β (y s) v + s • A s (x - a) v) (Icc 0 1) :=
    (hbc.clm_apply continuousOn_const).add
      (continuousOn_id.smul ((hAc.clm_apply continuousOn_const).clm_apply continuousOn_const))
  -- the fundamental theorem of calculus
  have h3 : ∫ s in (0 : ℝ)..1, (β (y s) v + s • A s (x - a) v) = β x v := by
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s • β (y s) v)
        (β (y s) v + s • A s (x - a) v) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hy' : HasDerivAt y (x - a) s := by
        simpa [hy] using ((hasDerivAt_id s).smul_const (x - a)).const_add a
      have hb := (((hβd _ (hymem s hs)).comp_hasDerivAt s hy').clm_apply (hasDerivAt_const s v))
      simp only [map_zero, add_zero] at hb
      exact ((hasDerivAt_id s).smul hb).congr_deriv (by simp [hA, add_comm])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hint _ hc2)]
    simp [hy]
  have h4 : fderiv ℝ (conePrimitive β a) x v =
      ∫ s in (0 : ℝ)..1, (s • A s v (x - a) + β (y s) v) := by
    rw [h1.fderiv, ContinuousLinearMap.intervalIntegral_apply]
    · refine intervalIntegral.integral_congr fun s hs => h2 s ?_
      rwa [uIcc_of_le zero_le_one] at hs
    · have hc : ContinuousOn (fderiv ℝ f) W := hfW.continuousOn_fderiv_of_isOpen hW (by simp)
      exact ((hc.comp (by fun_prop) fun s hs => hseg s hs).clm_comp
        continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [h4, ← h3, ← intervalIntegral.integral_sub (hint _ hc1) (hint _ hc2)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [curl, hA, hy, sub_apply, ContinuousLinearMap.flip_apply, smul_sub]
  abel

end Derivative

section Averaging

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An affine change of variable with a scalar linear part in a Lebesgue integral. -/
theorem lintegral_comp_add_smul {f : E → ℝ≥0∞} (hf : Measurable f) (c : E) {s : ℝ} (hs : s ≠ 0) :
    ∫⁻ x, f (c + s • x) ∂μ = ENNReal.ofReal |(s ^ finrank ℝ E)⁻¹| * ∫⁻ x, f x ∂μ := by
  calc ∫⁻ x, f (c + s • x) ∂μ
      = ∫⁻ x, f (c + x) ∂(Measure.map (fun x : E => s • x) μ) :=
        (lintegral_map (f := fun x : E => f (c + x)) (hf.comp (measurable_const_add c))
          (measurable_const_smul s)).symm
    _ = _ := by
      rw [Measure.map_addHaar_smul μ hs, lintegral_smul_measure, lintegral_add_left_eq_self,
        smul_eq_mul]

/-- For every `s ∈ [0, 1]` the average over pairs of points of a nonnegative function at the point
dividing them in the ratio `s` is at most `2ⁿ` times its average. -/
theorem lintegral_lintegral_segment_le {U : Set E} (hU : MeasurableSet U) (hUc : Convex ℝ U)
    {h : E → ℝ≥0∞} (hh : Measurable h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫⁻ a in U, ∫⁻ x in U, h (a + s • (x - a)) ∂μ ∂μ ≤
      2 ^ finrank ℝ E * μ U * ∫⁻ y in U, h y ∂μ := by
  have key : ∀ (c : E) (t : ℝ), 1 / 2 ≤ t → (∀ z ∈ U, c + t • z ∈ U) →
      ∫⁻ z in U, h (c + t • z) ∂μ ≤ 2 ^ finrank ℝ E * ∫⁻ y in U, h y ∂μ := by
    intro c t ht hc
    have h0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
    calc ∫⁻ z in U, h (c + t • z) ∂μ
        = ∫⁻ z in U, U.indicator h (c + t • z) ∂μ :=
          setLIntegral_congr_fun hU fun z hz => (indicator_of_mem (hc z hz) h).symm
      _ ≤ ∫⁻ z, U.indicator h (c + t • z) ∂μ := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * ∫⁻ y in U, h y ∂μ := by
        rw [lintegral_comp_add_smul μ (hh.indicator hU) c h0.ne', lintegral_indicator hU]
      _ ≤ _ := by
        gcongr
        rw [abs_of_pos (by positivity), ← inv_pow, ENNReal.ofReal_pow (by positivity)]
        gcongr
        rw [← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_le_comm₀ h0 two_pos]
        simpa using ht
  have hconst : ∀ G : E → ℝ≥0∞, (∀ z ∈ U, G z ≤ 2 ^ finrank ℝ E * ∫⁻ y in U, h y ∂μ) →
      ∫⁻ z in U, G z ∂μ ≤ 2 ^ finrank ℝ E * μ U * ∫⁻ y in U, h y ∂μ := by
    intro G hG
    calc ∫⁻ z in U, G z ∂μ
        ≤ ∫⁻ _ in U, (2 ^ finrank ℝ E * ∫⁻ y in U, h y ∂μ) ∂μ := setLIntegral_mono' hU hG
      _ = _ := by rw [setLIntegral_const]; ring
  rcases le_total (1 / 2 : ℝ) s with h2 | h2
  · refine hconst _ fun a ha => ?_
    have he : ∀ x, a + s • (x - a) = (1 - s) • a + s • x := fun x => by module
    simp only [he]
    exact key _ s h2 fun x hx => by rw [← he]; exact segment_mem hUc ha hx hs
  · rw [lintegral_lintegral_swap (f := fun a x => h (a + s • (x - a)))
      (hh.comp (by fun_prop : Measurable fun p : E × E => p.1 + s • (p.2 - p.1))).aemeasurable]
    refine hconst _ fun x hx => ?_
    have he : ∀ a, a + s • (x - a) = s • x + (1 - s) • a := fun a => by module
    simp only [he]
    exact key _ (1 - s) (by linarith) fun a ha => by rw [← he]; exact segment_mem hUc ha hx hs

/-- Cauchy–Schwarz for a continuous function on the unit interval. -/
theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, g s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, g s ^ 2 := by
  set c := ∫ s in (0 : ℝ)..1, g s
  have h1 : IntervalIntegrable (fun s => g s ^ 2) volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun s => 2 * c * g s - c ^ 2) volume 0 1 :=
    ((continuousOn_const.mul hg).sub continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have h3 := intervalIntegral.integral_mono_on zero_le_one h2 h1 fun s _ => by
    nlinarith [sq_nonneg (g s - c)]
  rw [intervalIntegral.integral_sub ((hg.intervalIntegrable_of_Icc zero_le_one).const_mul _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul] at h3
  simpa [sq, c, two_mul, add_mul] using h3

/-- Among the centres in a bounded open convex set one is good: if `Φ a x` is bounded by `R`
times the integral of `g` over the segment from `a` to `x`, then for some `a` the integral of
`Φ a x ²` is at most `R² 2ⁿ` times that of `g²`. -/
theorem exists_centre {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) (hUc : Convex ℝ U) {g : E → ℝ}
    (hg : ContinuousOn g (closure U)) {R : ℝ} (Φ : E → E → ℝ)
    (h0 : ∀ a ∈ U, ∀ x ∈ U, 0 ≤ Φ a x) (hc : ∀ a ∈ U, ContinuousOn (Φ a) (closure U))
    (hΦ : ∀ a ∈ U, ∀ x ∈ U, Φ a x ≤ R * ∫ s in (0 : ℝ)..1, g (a + s • (x - a))) :
    ∃ a ∈ U, ∫ x in U, Φ a x ^ 2 ∂μ ≤
      R ^ 2 * 2 ^ finrank ℝ E * ∫ x in U, g x ^ 2 ∂μ := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hK : IsCompact (closure U) := hb.isCompact_closure
  have hμ0 : μ U ≠ 0 := (hU.measure_pos μ hne).ne'
  have hμt : μ U ≠ ⊤ := hb.measure_lt_top.ne
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hμt
  have hint : ∀ f : E → ℝ, ContinuousOn f (closure U) → IntegrableOn f U μ := fun f hf =>
    (hf.integrableOn_compact hK).mono_set subset_closure
  set h : E → ℝ≥0∞ := fun y => ENNReal.ofReal ((closure U).indicator (fun z => g z ^ 2) y)
    with hh
  have hhm : Measurable h := by
    have hmeas : Measurable ((closure U).indicator fun z => g z ^ 2) := by
      classical
      rw [← Set.piecewise_eq_indicator]
      exact (hg.pow 2).measurable_piecewise continuousOn_const isClosed_closure.measurableSet
    exact ENNReal.measurable_ofReal.comp hmeas
  set J : E → ℝ≥0∞ := fun a =>
    ∫⁻ x in U, ∫⁻ s in Ioc (0 : ℝ) 1, h (a + s • (x - a)) ∂volume ∂μ with hJ
  have hJm : Measurable J := by
    refine Measurable.lintegral_prod_right' (f := fun p : E × E =>
      ∫⁻ s in Ioc (0 : ℝ) 1, h (p.1 + s • (p.2 - p.1)) ∂volume) ?_
    exact Measurable.lintegral_prod_right'
      (f := fun q : (E × E) × ℝ => h (q.1.1 + q.2 • (q.1.2 - q.1.1))) (hhm.comp (by fun_prop))
  have htot : ∫⁻ a in U, J a ∂μ ≤ 2 ^ finrank ℝ E * μ U * ∫⁻ y in U, h y ∂μ := by
    calc ∫⁻ a in U, J a ∂μ
        = ∫⁻ a in U, (∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in U, h (a + s • (x - a)) ∂μ ∂volume) ∂μ :=
          lintegral_congr fun a => lintegral_lintegral_swap (hhm.comp (by fun_prop)).aemeasurable
      _ = ∫⁻ s in Ioc (0 : ℝ) 1, (∫⁻ a in U, ∫⁻ x in U, h (a + s • (x - a)) ∂μ ∂μ) ∂volume := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact Measurable.lintegral_prod_right'
            (f := fun q : (E × ℝ) × E => h (q.1.1 + q.1.2 • (q.2 - q.1.1)))
            (hhm.comp (by fun_prop))
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (2 ^ finrank ℝ E * μ U * ∫⁻ y in U, h y ∂μ) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun s hs =>
            lintegral_lintegral_segment_le μ hUm hUc hhm (Ioc_subset_Icc_self hs)
      _ = _ := by simp
  obtain ⟨a, ha, haJ⟩ := exists_le_setLAverage hμ0 hμt hJm.aemeasurable
  refine ⟨a, ha, ?_⟩
  have hJle : J a ≤ 2 ^ finrank ℝ E * ∫⁻ y in U, h y ∂μ := by
    refine haJ.trans ?_
    rw [setLAverage_eq]
    refine ENNReal.div_le_of_le_mul (htot.trans_eq ?_)
    ring
  have hg2 : ∫⁻ y in U, h y ∂μ = ENNReal.ofReal (∫ y in U, g y ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint (fun y => g y ^ 2) (hg.pow 2))
      (ae_of_all _ fun y => sq_nonneg (g y))]
    exact setLIntegral_congr_fun hUm fun y hy => by
      simp [hh, indicator_of_mem (subset_closure hy)]
  have hle : ∫⁻ x in U, ENNReal.ofReal (Φ a x ^ 2) ∂μ ≤ ENNReal.ofReal (R ^ 2) * J a := by
    rw [hJ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hUm fun x hx => ?_
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s • (x - a) ∈ closure U := fun s hs =>
      subset_closure (segment_mem hUc ha hx hs)
    have hgc : ContinuousOn (fun s : ℝ => g (a + s • (x - a))) (Icc 0 1) :=
      hg.comp (by fun_prop) hmem
    have hsq : IntegrableOn (fun s : ℝ => g (a + s • (x - a)) ^ 2) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        ((hgc.pow 2).intervalIntegrable_of_Icc zero_le_one)
    calc ENNReal.ofReal (Φ a x ^ 2)
        ≤ ENNReal.ofReal (R ^ 2 * ∫ s in (0 : ℝ)..1, g (a + s • (x - a)) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc Φ a x ^ 2 ≤ (R * ∫ s in (0 : ℝ)..1, g (a + s • (x - a))) ^ 2 :=
                pow_le_pow_left₀ (h0 a ha x hx) (hΦ a ha x hx) 2
            _ ≤ _ := by rw [mul_pow]; gcongr; exact sq_intervalIntegral_le hgc
      _ = _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg R), intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun s => sq_nonneg _)]
          congr 1
          exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
            simp [hh, indicator_of_mem (hmem s (Ioc_subset_Icc_self hs))]
  have hnn : 0 ≤ ∫ x in U, g x ^ 2 ∂μ := setIntegral_nonneg hUm fun x _ => sq_nonneg (g x)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (hint (fun x => Φ a x ^ 2) ((hc a ha).pow 2))
      (ae_of_all _ fun x => sq_nonneg (Φ a x))]
  calc ∫⁻ x in U, ENNReal.ofReal (Φ a x ^ 2) ∂μ
      ≤ ENNReal.ofReal (R ^ 2) * J a := hle
    _ ≤ ENNReal.ofReal (R ^ 2) * (2 ^ finrank ℝ E * ENNReal.ofReal (∫ y in U, g y ^ 2 ∂μ)) := by
        rw [← hg2]; gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat, mul_assoc]

/-- **The Poincaré lemma in mean square.**  A smooth one-form on an open convex neighbourhood
of the closure of a bounded open convex set `U` of diameter at most `R` differs from the
differential of a smooth function by at most `R² 2ⁿ` times its curl, in squared `L²` norm
on `U`. -/
theorem exists_primitive [CompleteSpace F] {V U : Set E} (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hUV : closure U ⊆ V) {R : ℝ} (hR : 0 ≤ R) (hdiam : ∀ a ∈ U, ∀ x ∈ U, ‖x - a‖ ≤ R)
    {β : E → E →L[ℝ] F} (hβ : ContDiffOn ℝ ∞ β V) :
    ∃ γ : E → F, ContDiffOn ℝ ∞ γ V ∧ ∫ x in U, ‖β x - fderiv ℝ γ x‖ ^ 2 ∂μ ≤
      R ^ 2 * 2 ^ finrank ℝ E * ∫ x in U, ‖curl β x‖ ^ 2 ∂μ := by
  have hUV' : U ⊆ V := subset_closure.trans hUV
  have hd : ContinuousOn (fderiv ℝ β) V := hβ.continuousOn_fderiv_of_isOpen hVo (by simp)
  have hflip : ContinuousOn (fun x => (fderiv ℝ β x).flip) V :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E F).continuous.comp_continuousOn hd
  have hcurl : ContinuousOn (curl β) V := hd.sub hflip
  have key : ∀ a ∈ U, ∀ x ∈ U, ‖β x - fderiv ℝ (conePrimitive β a) x‖ ≤
      R * ∫ s in (0 : ℝ)..1, ‖curl β (a + s • (x - a))‖ := by
    intro a ha x hx
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s • (x - a) ∈ V := fun s hs =>
      segment_mem hVc (hUV' ha) (hUV' hx) hs
    have hc : ContinuousOn (fun s : ℝ => ‖curl β (a + s • (x - a))‖) (Icc 0 1) :=
      (hcurl.comp (by fun_prop) hmem).norm
    have hnn : (0 : ℝ) ≤ ∫ s in (0 : ℝ)..1, ‖curl β (a + s • (x - a))‖ :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => norm_nonneg _
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hR hnn) fun v => ?_
    rw [sub_apply, norm_sub_rev,
      fderiv_conePrimitive_sub hVo hVc hβ (hUV' ha) (hUV' hx) v]
    calc ‖∫ s in (0 : ℝ)..1, s • curl β (a + s • (x - a)) v (x - a)‖
        ≤ ∫ s in (0 : ℝ)..1, R * ‖v‖ * ‖curl β (a + s • (x - a))‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (ae_of_all _ fun s hs => ?_)
            ((continuousOn_const.mul hc).intervalIntegrable_of_Icc zero_le_one)
          have h1 : ‖s • curl β (a + s • (x - a)) v (x - a)‖ ≤
              1 * (‖curl β (a + s • (x - a))‖ * ‖v‖ * R) := by
            rw [norm_smul]
            gcongr
            · rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
            · exact ((curl β (a + s • (x - a)) v).le_opNorm _).trans
                (mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hdiam a ha x hx) (norm_nonneg _)
                  (by positivity))
          linarith
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  obtain ⟨a, ha, hle⟩ := exists_centre μ hU hne hb hUc (g := fun x => ‖curl β x‖)
    ((hcurl.mono hUV).norm)
    (fun a x => ‖β x - fderiv ℝ (conePrimitive β a) x‖) (fun _ _ _ _ => norm_nonneg _)
    (fun a ha => ((hβ.continuousOn.sub ((contDiffOn_conePrimitive hVo hVc hβ
      (hUV' ha)).continuousOn_fderiv_of_isOpen hVo (by simp))).mono hUV).norm)
    key
  exact ⟨_, contDiffOn_conePrimitive hVo hVc hβ (hUV' ha), hle⟩

/-- **The Poincaré inequality on a convex set**, with the constant value of the function at a
good point in place of its mean. -/
theorem exists_constant [CompleteSpace F] {V U : Set E} (hVo : IsOpen V) (hU : IsOpen U)
    (hne : U.Nonempty) (hb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hUV : closure U ⊆ V)
    {R : ℝ} (hdiam : ∀ a ∈ U, ∀ x ∈ U, ‖x - a‖ ≤ R) {γ : E → F}
    (hγ : ContDiffOn ℝ 1 γ V) :
    ∃ c : F, ∫ x in U, ‖γ x - c‖ ^ 2 ∂μ ≤
      R ^ 2 * 2 ^ finrank ℝ E * ∫ x in U, ‖fderiv ℝ γ x‖ ^ 2 ∂μ := by
  have hUV' : U ⊆ V := subset_closure.trans hUV
  have hd : ContinuousOn (fderiv ℝ γ) V := hγ.continuousOn_fderiv_of_isOpen hVo le_rfl
  have key : ∀ a ∈ U, ∀ x ∈ U, ‖γ x - γ a‖ ≤
      R * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ γ (a + s • (x - a))‖ := by
    intro a ha x hx
    set y : ℝ → E := fun s => a + s • (x - a) with hy
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ V := fun s hs =>
      hUV' (segment_mem hUc ha hx hs)
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => γ (y s)) (fderiv ℝ γ (y s) (x - a)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      exact ((hγ.differentiableOn one_ne_zero).differentiableAt
        (hVo.mem_nhds (hmem s hs))).hasFDerivAt.comp_hasDerivAt s
          (by simpa [hy] using ((hasDerivAt_id s).smul_const (x - a)).const_add a)
    have hc : ContinuousOn (fun s => fderiv ℝ γ (y s)) (Icc 0 1) := hd.comp (by fun_prop) hmem
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((hc.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one)
    simp only [hy, one_smul, add_sub_cancel, zero_smul, add_zero] at hftc
    simp only [hy] at hc
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun s _ => ?_)
      ((continuousOn_const.mul hc.norm).intervalIntegrable_of_Icc zero_le_one)
    calc _ ≤ ‖fderiv ℝ γ (a + s • (x - a))‖ * ‖x - a‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ R * ‖fderiv ℝ γ (a + s • (x - a))‖ := by
          rw [mul_comm R]; gcongr; exact hdiam a ha x hx
  obtain ⟨a, -, hle⟩ := exists_centre μ hU hne hb hUc ((hd.mono hUV).norm)
    (fun a x => ‖γ x - γ a‖) (fun _ _ _ _ => norm_nonneg _)
    (fun a _ => ((hγ.continuousOn.sub continuousOn_const).mono hUV).norm)
    key
  exact ⟨γ a, hle⟩

end Averaging

end AveragedPoincare
