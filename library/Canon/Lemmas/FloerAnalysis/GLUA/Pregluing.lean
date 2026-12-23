/-
Preglued sections: translated pieces cut off near the middle, and their defect.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Preglued sections

On a product `S × ℝ`, with time the second coordinate, two sections are moved apart by the time
`2 T`, cut off near time `0` and added.  Multiplying a translate of an `L^p` section by a cut-off
whose support is bounded on one side gives something that tends to `0` in `L^p` as the translation
grows.  So the value of a first order equation on the preglued section tends to `0` in `L^p`,
with no rate of decay of the two sections, when its coefficients are those of the two equations
on either side of time `0` and are bounded linearly by the section on the necks.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite ν]

/-- Translation of the time coordinate by `c`. -/
abbrev timeShift (c : ℝ) (q : S × ℝ) : S × ℝ :=
  (q.1, q.2 + c)

/-- Time translation preserves the product of a measure with Lebesgue measure. -/
theorem measurePreserving_timeShift (c : ℝ) :
    MeasurePreserving (timeShift c) (ν.prod (volume : Measure ℝ)) (ν.prod volume) :=
  (MeasurePreserving.id ν).prod (measurePreserving_add_right volume c)

variable {E : Type*} [NormedAddCommGroup E]

/-- Time translation does not change the `L^p` norm. -/
theorem eLpNorm_comp_timeShift {f : S × ℝ → E} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (ν.prod volume)) (c : ℝ) :
    eLpNorm (f ∘ timeShift c) p (ν.prod (volume : Measure ℝ)) = eLpNorm f p (ν.prod volume) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_timeShift c)

/-- Dominated convergence in `L^p`, for the seminorm. -/
theorem tendsto_eLpNorm_zero_of_dominated {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {F : ι → α → E} {g : α → ℝ} (hg : MemLp g p μ)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i) p μ) l (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hfin : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
    (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp hp' hg.eLpNorm_lt_top).ne
  have h : Tendsto (fun i => ∫⁻ x, ‖F i x‖ₑ ^ p.toReal ∂μ) l (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' _ ?_ ?_ hfin ?_
    · filter_upwards [hF] with i hi using hi.enorm.pow_const _
    · filter_upwards [hle] with i hi
      filter_upwards [hi] with x hx
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hx.trans (le_abs_self _))
    · filter_upwards [hlim] with x hx
      simpa [ENNReal.zero_rpow_of_pos hq, Function.comp_def] using
        ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp hx.enorm
  simp only [lintegral_zero] at h
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp']
  simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hq), hq, Function.comp_def] using
    ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h

variable [NormedSpace ℝ E]

/-- An `L^p` section cut off by a bounded function of time that is translated to `+∞` or to `-∞`,
and vanishes eventually at each time, tends to zero in `L^p`. -/
theorem tendsto_eLpNorm_smul_shift {f : S × ℝ → E} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hf : MemLp f p (ν.prod volume)) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ t, |φ t| ≤ M) (σ : ℝ) (hzero : ∀ t, ∀ᶠ T : ℝ in atTop, φ (t - σ * T) = 0) :
    Tendsto (fun T : ℝ => eLpNorm (fun q => φ q.2 • f (timeShift (σ * T) q)) p
      (ν.prod (volume : Measure ℝ))) atTop (𝓝 0) := by
  have hmeas : ∀ c : ℝ, AEStronglyMeasurable (fun q => φ (q.2 - c) • f q) (ν.prod volume) :=
    fun c => (hφ.comp (measurable_snd.sub_const c)).aestronglyMeasurable.smul hf.1
  have h := tendsto_eLpNorm_zero_of_dominated (l := atTop) hp hp' (hf.norm.const_mul M)
    (F := fun T q => φ (q.2 - σ * T) • f q) (.of_forall fun T => hmeas _)
    (.of_forall fun T => .of_forall fun q => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    (.of_forall fun q => tendsto_nhds_of_eventually_eq <| (hzero q.2).mono fun T hT => by
      simp [hT])
  refine h.congr fun T => ?_
  rw [← eLpNorm_comp_timeShift (hmeas (σ * T)) (σ * T)]
  simp [Function.comp_def]

/-- A cut-off vanishing before the time `a`, applied to the translate of an `L^p` section by a
time that grows to `+∞`, tends to zero: only the far tail of the section is seen. -/
theorem tendsto_eLpNorm_smul_shift_atTop {f : S × ℝ → E} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hf : MemLp f p (ν.prod volume)) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ t, |φ t| ≤ M) {a : ℝ} (ha : ∀ t, t < a → φ t = 0) :
    Tendsto (fun T : ℝ => eLpNorm (fun q => φ q.2 • f (timeShift T q)) p
      (ν.prod (volume : Measure ℝ))) atTop (𝓝 0) := by
  simpa using tendsto_eLpNorm_smul_shift hp hp' hf hφ hM 1 fun t =>
    (eventually_gt_atTop (t - a)).mono fun T hT => ha _ (by linarith)

/-- A cut-off vanishing after the time `b`, applied to the translate of an `L^p` section by a
time that grows to `-∞`, tends to zero. -/
theorem tendsto_eLpNorm_smul_shift_neg_atTop {f : S × ℝ → E} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ∞) (hf : MemLp f p (ν.prod volume)) {φ : ℝ → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hM : ∀ t, |φ t| ≤ M) {b : ℝ} (hb : ∀ t, b < t → φ t = 0) :
    Tendsto (fun T : ℝ => eLpNorm (fun q => φ q.2 • f (timeShift (-T) q)) p
      (ν.prod (volume : Measure ℝ))) atTop (𝓝 0) := by
  simpa using tendsto_eLpNorm_smul_shift hp hp' hf hφ hM (-1) fun t =>
    (eventually_gt_atTop (b - t)).mono fun T hT => hb _ (by linarith)

/-- The preglued section: the first section moved back by `T` and cut off by `χ₁`, plus the second
moved on by `T` and cut off by `χ₂`. -/
abbrev preglue (χ₁ χ₂ : ℝ → ℝ) (T : ℝ) (f₁ f₂ : S × ℝ → E) (q : S × ℝ) : E :=
  χ₁ q.2 • f₁ (timeShift T q) + χ₂ q.2 • f₂ (timeShift (-T) q)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value of the glued equation on the preglued section tends to zero in `L^p`.

The sections `f i` have derivatives `g i` in the cross section and `h i` in time and solve the
equations `N i`.  For `q.2 < a` and `b < q.2` the cut-offs are `1`; `χ₂` vanishes up to time `0`
and `χ₁` from time `0` on.  On the necks the equations are bounded linearly in the section and
its derivatives as long as the section is small. -/
theorem tendsto_eLpNorm_preglue_defect {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {N₁ N₂ : S × ℝ → E → F → E → F} {f₁ f₂ h₁ h₂ : S × ℝ → E} {g₁ g₂ : S × ℝ → F}
    (hf₁ : MemLp f₁ p (ν.prod volume)) (hg₁ : MemLp g₁ p (ν.prod volume))
    (hh₁ : MemLp h₁ p (ν.prod volume)) (hf₂ : MemLp f₂ p (ν.prod volume))
    (hg₂ : MemLp g₂ p (ν.prod volume)) (hh₂ : MemLp h₂ p (ν.prod volume))
    (hN₁ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), N₁ q (f₁ q) (g₁ q) (h₁ q) = 0)
    (hN₂ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), N₂ q (f₂ q) (g₂ q) (h₂ q) = 0)
    {R r₁ r₂ C : ℝ} (hC : 0 ≤ C)
    (hb₁ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), R ≤ q.2 → ∀ x g h, ‖x‖ ≤ r₁ →
      ‖N₁ q x g h‖ ≤ C * (‖x‖ + ‖g‖ + ‖h‖))
    (hb₂ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), q.2 ≤ -R → ∀ x g h, ‖x‖ ≤ r₂ →
      ‖N₂ q x g h‖ ≤ C * (‖x‖ + ‖g‖ + ‖h‖))
    (hsmall₁ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), R ≤ q.2 → ‖f₁ q‖ ≤ r₁)
    (hsmall₂ : ∀ᵐ q ∂ν.prod (volume : Measure ℝ), q.2 ≤ -R → ‖f₂ q‖ ≤ r₂)
    {χ₁ χ₂ χ₁' χ₂' : ℝ → ℝ} {M a b : ℝ}
    (hχ₁ : ∀ t, |χ₁ t| ≤ 1 ∧ |χ₁' t| ≤ M) (hχ₂ : ∀ t, |χ₂ t| ≤ 1 ∧ |χ₂' t| ≤ M)
    (ha : ∀ t, t < a → χ₁ t = 1 ∧ χ₁' t = 0) (hb : ∀ t, b < t → χ₂ t = 1 ∧ χ₂' t = 0)
    (hz₁ : ∀ t, 0 ≤ t → χ₁ t = 0 ∧ χ₁' t = 0) (hz₂ : ∀ t ≤ 0, χ₂ t = 0 ∧ χ₂' t = 0) :
    Tendsto (fun T : ℝ => eLpNorm
      (fun q => if q.2 ≤ 0 then
          N₁ (timeShift T q) (preglue χ₁ χ₂ T f₁ f₂ q) (preglue χ₁ χ₂ T g₁ g₂ q)
            (preglue χ₁ χ₂ T h₁ h₂ q + preglue χ₁' χ₂' T f₁ f₂ q)
        else N₂ (timeShift (-T) q) (preglue χ₁ χ₂ T f₁ f₂ q) (preglue χ₁ χ₂ T g₁ g₂ q)
            (preglue χ₁ χ₂ T h₁ h₂ q + preglue χ₁' χ₂' T f₁ f₂ q))
      p (ν.prod (volume : Measure ℝ))) atTop (𝓝 0) := by
  set μ : Measure (S × ℝ) := ν.prod volume
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set u₁ : S × ℝ → ℝ := fun q => C * ((1 + M) * ‖f₁ q‖ + ‖g₁ q‖ + ‖h₁ q‖) with hu₁def
  set u₂ : S × ℝ → ℝ := fun q => C * ((1 + M) * ‖f₂ q‖ + ‖g₂ q‖ + ‖h₂ q‖) with hu₂def
  have hu₁ : MemLp u₁ p μ := (((hf₁.norm.const_mul (1 + M)).add hg₁.norm).add hh₁.norm).const_mul C
  have hu₂ : MemLp u₂ p μ := (((hf₂.norm.const_mul (1 + M)).add hg₂.norm).add hh₂.norm).const_mul C
  set φ : ℝ → ℝ := (Icc a 0).indicator 1
  set ψ : ℝ → ℝ := (Ioc 0 b).indicator 1
  have hφm : Measurable φ := measurable_one.indicator measurableSet_Icc
  have hψm : Measurable ψ := measurable_one.indicator measurableSet_Ioc
  have hφM : ∀ t, |φ t| ≤ 1 := fun t => by by_cases ht : t ∈ Icc a 0 <;> simp [φ, ht]
  have hψM : ∀ t, |ψ t| ≤ 1 := fun t => by by_cases ht : t ∈ Ioc 0 b <;> simp [ψ, ht]
  have hsum := (tendsto_eLpNorm_smul_shift_atTop hp0 hp' hu₁ hφm hφM (a := a)
      fun t ht => by simp [φ, ht]).add
    (tendsto_eLpNorm_smul_shift_neg_atTop hp0 hp' hu₂ hψm hψM (b := b)
      fun t ht => by simp [ψ, ht])
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun T => zero_le) ?_
  filter_upwards [eventually_ge_atTop (max (R - a) (R + b))] with T hT
  have hTa : R - a ≤ T := (le_max_left _ _).trans hT
  have hTb : R + b ≤ T := (le_max_right _ _).trans hT
  refine (eLpNorm_mono_ae_real ?_).trans (eLpNorm_add_le
    ((hφm.comp measurable_snd).aestronglyMeasurable.smul
      (hu₁.comp_measurePreserving (measurePreserving_timeShift T)).1)
    ((hψm.comp measurable_snd).aestronglyMeasurable.smul
      (hu₂.comp_measurePreserving (measurePreserving_timeShift (-T))).1) hp)
  filter_upwards [(measurePreserving_timeShift T).quasiMeasurePreserving.ae hN₁,
    (measurePreserving_timeShift (-T)).quasiMeasurePreserving.ae hN₂,
    (measurePreserving_timeShift T).quasiMeasurePreserving.ae hsmall₁,
    (measurePreserving_timeShift (-T)).quasiMeasurePreserving.ae hsmall₂,
    (measurePreserving_timeShift T).quasiMeasurePreserving.ae hb₁,
    (measurePreserving_timeShift (-T)).quasiMeasurePreserving.ae hb₂] with q e₁ e₂ s₁ s₂ n₁ n₂
  simp only [Pi.add_apply, smul_eq_mul]
  have bound : ∀ {c c' : ℝ} {x h : E} {g : F} {v : F}, |c| ≤ 1 → |c'| ≤ M →
      ‖v‖ ≤ C * (‖c • x‖ + ‖c • g‖ + ‖c • h + c' • x‖) →
      ‖v‖ ≤ C * ((1 + M) * ‖x‖ + ‖g‖ + ‖h‖) := by
    intro c c' x h g v hc hc' hv
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h1 := norm_add_le (c • h) (c' • x)
    simp only [norm_smul, Real.norm_eq_abs] at h1 ⊢
    nlinarith [norm_nonneg x, norm_nonneg g, norm_nonneg h, abs_nonneg c, abs_nonneg c']
  by_cases hq : q.2 ≤ 0
  · have hψ0 : ψ q.2 = 0 := by simp [ψ, hq]
    rw [if_pos hq, hψ0, zero_mul, add_zero]
    simp only [preglue, (hz₂ _ hq).1, (hz₂ _ hq).2, zero_smul, add_zero]
    by_cases hqa : q.2 < a
    · simp only [(ha _ hqa).1, (ha _ hqa).2, one_smul, zero_smul, add_zero, e₁, norm_zero]
      simp [φ, hqa]
    · have hφ1 : φ q.2 = 1 := by simp [φ, hq, not_lt.1 hqa]
      rw [hφ1, one_mul]
      have hR : R ≤ (timeShift T q).2 := by show R ≤ q.2 + T; linarith
      exact bound (hχ₁ _).1 (hχ₁ _).2 (n₁ hR _ _ _ <| by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ _).1).trans (s₁ hR))
  · have hφ0 : φ q.2 = 0 := by simp [φ, hq]
    rw [if_neg hq, hφ0, zero_mul, zero_add]
    push Not at hq
    simp only [preglue, (hz₁ _ hq.le).1, (hz₁ _ hq.le).2, zero_smul, zero_add]
    by_cases hqb : b < q.2
    · simp only [(hb _ hqb).1, (hb _ hqb).2, one_smul, zero_smul, add_zero, e₂, norm_zero]
      simp [ψ, hqb]
    · have hψ1 : ψ q.2 = 1 := by simp [ψ, hq, not_lt.1 hqb]
      rw [hψ1, one_mul]
      have hR : (timeShift (-T) q).2 ≤ -R := by show q.2 + -T ≤ -R; linarith
      exact bound (hχ₂ _).1 (hχ₂ _).2 (n₂ hR _ _ _ <| by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₂ _).1).trans (s₂ hR))

end FloerAnalysis.GLUA
