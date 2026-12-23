/-
A strictly increasing continuous function that is not the integral of its derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.CDF
import Mathlib.Topology.Instances.CantorSet

/-!
# A function that is not the integral of its derivative

The Cantor set has length zero and carries a probability measure without atoms.  The mean of the
identity and of the distribution function of this measure is continuous and strictly increasing and
fixes `0` and `1`, but its derivative is one half almost everywhere.  So the derivative of a
homeomorphism of the interval need not have integral one.

## Main results

* `Supplements.volume_cantorSet`: the Cantor set has length zero.
* `Supplements.exists_continuous_strictMono_hasDerivAt_half`: the function.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

namespace Supplements

/-- The Cantor set has length zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have hsc : ∀ a : ℝ, volume (AffineMap.homothety a (1 / 3 : ℝ) '' cantorSet) =
      ENNReal.ofReal (1 / 3) * volume cantorSet := fun a => by
    rw [Measure.addHaar_image_homothety]
    norm_num
  have h0 : (· / 3) '' cantorSet = AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' cantorSet :=
    image_congr fun x _ => by simp [AffineMap.homothety_apply]; ring
  have h1 : (fun x : ℝ => (2 + x) / 3) '' cantorSet =
      AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' cantorSet :=
    image_congr fun x _ => by simp [AffineMap.homothety_apply]; ring
  have hle : volume cantorSet ≤ ENNReal.ofReal (2 / 3) * volume cantorSet := by
    conv_lhs => rw [cantorSet_eq_union_halves, h0, h1]
    refine (measure_union_le _ _).trans_eq ?_
    rw [hsc, hsc, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  by_contra hne
  have h2 := ENNReal.div_le_of_le_mul hle
  rw [ENNReal.div_self hne isCompact_cantorSet.measure_ne_top, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  norm_num at h2

/-- There is a probability measure without atoms on the Cantor set. -/
theorem exists_isProbabilityMeasure_cantorSet :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ μ cantorSetᶜ = 0 := by
  have hmeas : MeasurableSet cantorSet := isClosed_cantorSet.measurableSet
  have : StandardBorelSpace cantorSet := hmeas.standardBorel
  have hC : ¬ Countable cantorSet := fun _ => by
    have := cantorSetEquivNatToBool.symm.injective.countable
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hf fun n => !f n n
    simpa using congrFun hn n
  have hI : ¬ Countable unitInterval := fun h => by
    simpa using (countable_coe_iff.1 h).measure_zero volume
  let e : unitInterval ≃ᵐ cantorSet := PolishSpace.measurableEquivOfNotCountable hI hC
  have he : Measurable fun x => (e x : ℝ) := measurable_subtype_coe.comp e.measurable
  refine ⟨volume.map fun x => (e x : ℝ), Measure.isProbabilityMeasure_map he.aemeasurable,
    ⟨fun x => ?_⟩, ?_⟩
  · rw [Measure.map_apply he (measurableSet_singleton x)]
    exact Set.Subsingleton.measure_zero (fun a ha b hb =>
      e.injective (Subtype.ext (ha.trans hb.symm))) _
  · rw [Measure.map_apply he hmeas.compl, show (fun x => (e x : ℝ)) ⁻¹' cantorSetᶜ = ∅ by ext; simp,
      measure_empty]

/-- **A strictly increasing continuous function of the line with derivative one half almost
everywhere that fixes `0` and `1`.** -/
theorem exists_continuous_strictMono_hasDerivAt_half : ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧
    f 0 = 0 ∧ f 1 = 1 ∧ ∀ᵐ x, HasDerivAt f (1 / 2) x := by
  obtain ⟨μ, hμ, hna, hC⟩ := exists_isProbabilityMeasure_cantorSet
  have hm := measure_cdf μ
  have hcont : Continuous (cdf μ) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim]
    have h1 := (cdf μ).measure_singleton x
    rw [hm, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h1
    rw [StieltjesFunction.rightLim_eq]
    exact ((monotone_cdf μ).leftLim_le le_rfl).antisymm h1
  have h0 : cdf μ 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, measure_mono_null (t := cantorSetᶜ ∪ {0}) _
      (measure_union_null hC (measure_singleton 0)), ENNReal.toReal_zero]
    intro x hx
    by_cases h : x ∈ cantorSet
    · exact Or.inr (le_antisymm hx (cantorSet_subset_unitInterval h).1)
    · exact Or.inl h
  have h1 : cdf μ 1 = 1 := by
    rw [cdf_eq_real, measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1,
      ENNReal.toReal_one]
    exact measure_mono_null (fun x hx h => hx (cantorSet_subset_unitInterval h).2) hC
  refine ⟨fun x => (x + cdf μ x) / 2, by fun_prop, ?_, by simp [h0], by norm_num [h1], ?_⟩
  · intro x y hxy
    have := monotone_cdf μ hxy.le
    simp only
    linarith
  · have hs : μ ⟂ₘ volume :=
      ⟨cantorSetᶜ, isClosed_cantorSet.measurableSet.compl, hC, by rw [compl_compl, volume_cantorSet]⟩
    filter_upwards [(cdf μ).ae_hasDerivAt, hs.rnDeriv_ae_eq_zero] with x hx hx0
    rw [hm, hx0] at hx
    simpa [div_eq_inv_mul] using ((hasDerivAt_id x).add hx).const_mul (2⁻¹ : ℝ)

end Supplements
