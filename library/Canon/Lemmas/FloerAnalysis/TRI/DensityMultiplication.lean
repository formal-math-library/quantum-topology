/-
Multiplication between spaces of class `L^p` for two densities.
-/
import Canon.Lemmas.FloerAnalysis.TRI.WeightedSubstitution
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Multiplication between weighted `L^p` spaces

If `|m|^p v ≤ C u` for positive densities `u`, `v`, multiplication by `m` is a bounded operator
from `L^p` of `u` to that of `v`, and its range is dense when `m` vanishes almost nowhere.

## Main results

* `FloerAnalysis.exists_mul_withDensity`: the operator and the density of its range.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m u v : α → ℝ}

omit [NormedSpace ℝ F] in
/-- The power `p` of the norm in `L^p` of a density. -/
theorem lintegral_rpow_withDensity (hu : Measurable u) (f : α → F) (r : ℝ) :
    ∫⁻ x, ‖f x‖ₑ ^ r ∂μ.withDensity (fun x => ENNReal.ofReal (u x)) =
      ∫⁻ x, ENNReal.ofReal (u x) * ‖f x‖ₑ ^ r ∂μ :=
  lintegral_withDensity_eq_lintegral_mul_non_measurable μ hu.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _

/-- **Multiplication between two densities.** -/
theorem exists_mul_withDensity (hp : p ≠ ∞) (hm : Measurable m) (hu : Measurable u)
    (hv : Measurable v) (hu0 : ∀ x, 0 < u x) (hv0 : ∀ x, 0 < v x) {C : ℝ}
    (hb : ∀ᵐ x ∂μ, |m x| ^ p.toReal * v x ≤ C * u x) :
    ∃ T : Lp F p (μ.withDensity fun x => ENNReal.ofReal (u x)) →L[ℝ]
        Lp F p (μ.withDensity fun x => ENNReal.ofReal (v x)),
      (∀ f, T f =ᵐ[μ.withDensity fun x => ENNReal.ofReal (v x)] fun x => m x • f x) ∧
      ((∀ᵐ x ∂μ, m x ≠ 0) → DenseRange T) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set U := μ.withDensity fun x => ENNReal.ofReal (u x) with hU
  set W := μ.withDensity fun x => ENNReal.ofReal (v x) with hW
  have hVμ : W ≪ μ := withDensity_absolutelyContinuous _ _
  have hUμ : μ ≪ U := withDensity_absolutelyContinuous' hu.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.2 (hu0 x)).ne')
  have hac : W ≪ U := hVμ.trans hUμ
  have hbound : ∀ f : α → F, eLpNorm (fun x => m x • f x) p W ≤
      ENNReal.ofReal (max C 0 ^ p.toReal⁻¹) * eLpNorm f p U := fun f => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp,
      one_div, ← ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hW, lintegral_rpow_withDensity hv, hU,
      lintegral_rpow_withDensity hu, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae (hb.mono fun x hx => ?_)) (by positivity)
    rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (le_max_right _ _), Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'.le, ← ENNReal.ofReal_mul (hv0 x).le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [mul_comm]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hu0 x).le)
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toLp (μ := W) (p := p)
    (fun f : Lp F p U => fun x => m x • f x)
    (fun f g => Eventually.mono (hac.ae_le (Lp.coeFn_add f g)) fun x hx => by
      simp only [Pi.add_apply] at hx ⊢
      rw [show ((f + g : Lp F p U) : α → F) x = f x + g x from hx, smul_add])
    (fun r f => Eventually.mono (hac.ae_le (Lp.coeFn_smul r f)) fun x hx => by
      simp [hx, smul_comm r])
    (C := max C 0 ^ p.toReal⁻¹) (Real.rpow_nonneg (le_max_right _ _) _)
    (fun f => hm.aestronglyMeasurable.smul ((Lp.aestronglyMeasurable f).mono_ac hac)) fun f => by
      refine (hbound f).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  refine ⟨T, hT, fun hm0 g => ?_⟩
  set B : ℕ → Set α := fun n => {x | |(m x)⁻¹| ^ p.toReal * u x ≤ n * v x} with hBdef
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_le (((continuous_abs.measurable.comp hm.inv).pow_const _).mul hu)
      (measurable_const.mul hv)
  set f : ℕ → α → F := fun n => (B n).indicator fun x => (m x)⁻¹ • g x
  have hgm : AEStronglyMeasurable (g : α → F) μ :=
    (Lp.aestronglyMeasurable g).mono_ac (withDensity_absolutelyContinuous'
      hv.ennreal_ofReal.aemeasurable (.of_forall fun x => (ENNReal.ofReal_pos.2 (hv0 x)).ne'))
  have hf : ∀ n, MemLp (f n) p U := fun n => by
    refine ⟨((hm.inv.aestronglyMeasurable.smul hgm).indicator (hBm n)).mono_ac
      (withDensity_absolutelyContinuous _ _), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp, hU, lintegral_rpow_withDensity hu]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
      (b := ∫⁻ x, ENNReal.ofReal n * (ENNReal.ofReal (v x) * ‖g x‖ₑ ^ p.toReal) ∂μ) ?_
    · by_cases hx : x ∈ B n
      · simp only [f, indicator_of_mem hx]
        rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← mul_assoc, ← mul_assoc,
          Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'.le,
          ← ENNReal.ofReal_mul (hu0 x).le, ← ENNReal.ofReal_mul n.cast_nonneg]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        rw [mul_comm]
        exact hx
      · simp [f, hx, hp']
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_rpow_withDensity hv]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp).1 (Lp.eLpNorm_lt_top g))
  refine mem_closure_of_tendsto (f := fun n => T ((hf n).toLp _)) (b := atTop) ?_
    (.of_forall fun n => mem_range_self _)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hev : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∈ B n := hm0.mono fun x _ => by
    obtain ⟨N, hN⟩ := exists_nat_ge (|(m x)⁻¹| ^ p.toReal * u x / v x)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hBdef, mem_ofPred_eq, ← div_le_iff₀ (hv0 x)]
    exact hN.trans (Nat.cast_le.2 hn)
  have hdiff : ∀ n, eLpNorm (⇑(T ((hf n).toLp _)) - ⇑g) p W =
      eLpNorm ((B n)ᶜ.indicator g) p W := fun n => by
    rw [← eLpNorm_neg ((B n)ᶜ.indicator g)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hT ((hf n).toLp _), hac.ae_le (hf n).coeFn_toLp, hVμ.ae_le hm0]
      with x h1 h2 h3
    rw [Pi.sub_apply, h1, h2, Pi.neg_apply]
    by_cases hx : x ∈ B n
    · simp [f, hx, smul_smul, h3]
    · simp [f, hx]
  simp only [hdiff, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  have hlim : Tendsto (fun n => ∫⁻ x, ‖(B n)ᶜ.indicator g x‖ₑ ^ p.toReal ∂W) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := W) (f := fun _ => (0 : ℝ≥0∞))
      (F := fun n x => ‖(B n)ᶜ.indicator g x‖ₑ ^ p.toReal) (fun x => ‖g x‖ₑ ^ p.toReal)
      (fun n => (((Lp.aestronglyMeasurable g).indicator (hBm n).compl).enorm.pow_const _))
      (fun n => .of_forall fun x => ENNReal.rpow_le_rpow ?_ hp'.le)
      ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp).1 (Lp.eLpNorm_lt_top g)).ne
      (Eventually.mono (hVμ.ae_le hev) fun x hx =>
        tendsto_nhds_of_eventually_eq (hx.mono fun n hn => ?_))
    · simpa using h
    · by_cases hx : x ∈ B n <;> simp [hx]
    · simp [hn, hp']
  simpa [one_div, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hp')] using
    ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hlim

end FloerAnalysis
