/-
The energy of a differential form near a cusp.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspForms.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The energy of a form near a cusp

For the hyperbolic metric `(dx ^ 2 + dy ^ 2) / y ^ 2` the energy of an `i`-form `α` is the integral
of `y ^ (2 i - 2)` times the sum of the squares of its coefficients, over the part of the upper
half-plane with `0 ≤ x < 1`.

## Main definitions

* `ComplementaryLemmas.CuspForms.energy`: the energy.
-/

noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

namespace ComplementaryLemmas.CuspForms

variable {V W : Opens puncturedDisc} {i : ℕ}

/-- The sum of the squares of the coefficients of a form with respect to `1` and `I`, where each
coefficient comes with all its `i!` permutations. -/
def normSqSum (α : ℂ [⋀^Fin i]→L[ℝ] ℂ) : ℝ≥0∞ :=
  ∑ v : Fin i → Fin 2, (‖α fun k => basisOneI (v k)‖₊ : ℝ≥0∞) ^ 2

/-- The energy of a form for the hyperbolic metric. -/
def energy (W : Opens puncturedDisc) (i : ℕ) (α : invariantForms W i) : ℝ≥0∞ :=
  ∫⁻ z in {z | z.re ∈ Ico (0 : ℝ) 1},
    ENNReal.ofReal (z.im ^ (2 * i) / (z.im ^ 2 * i.factorial)) * normSqSum (α.1 z)

theorem normSqSum_zero : normSqSum (0 : ℂ [⋀^Fin i]→L[ℝ] ℂ) = 0 := by
  simp [normSqSum]

theorem normSqSum_smul (c : ℂ) (α : ℂ [⋀^Fin i]→L[ℝ] ℂ) :
    normSqSum (c • α) = (‖c‖₊ : ℝ≥0∞) ^ 2 * normSqSum α := by
  simp [normSqSum, Finset.mul_sum, mul_pow]

theorem normSqSum_add_le (α β : ℂ [⋀^Fin i]→L[ℝ] ℂ) :
    normSqSum (α + β) ≤ 2 * (normSqSum α + normSqSum β) := by
  rw [normSqSum, normSqSum, normSqSum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h (a b : ℂ) : (‖a + b‖₊ : NNReal) ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ (by simp) (nnnorm_add_le a b) 2).trans add_sq_le
  exact_mod_cast h _ _

theorem measurable_normSqSum (α : invariantForms W i) : Measurable fun z => normSqSum (α.1 z) := by
  refine Finset.measurable_fun_sum _ fun v _ => ?_
  have h : Measurable fun z => α.1 z fun k => basisOneI (v k) := by
    classical
    have h1 : ContinuousOn (fun z => α.1 z fun k => basisOneI (v k)) (cover W) := fun z hz =>
      ((ContinuousAlternatingMap.apply ℝ ℂ ℂ fun k => basisOneI (v k)).continuous.continuousAt.comp
        (α.2.2.1.continuousOn.continuousAt
          ((isOpen_cover W).mem_nhds hz))).continuousWithinAt
    have h2 := h1.measurable_piecewise (g := fun _ => 0) continuousOn_const
      (isOpen_cover W).measurableSet
    convert h2 using 1
    funext z
    by_cases hz : z ∈ cover W
    · rw [piecewise_eq_of_mem _ _ _ hz]
    · rw [piecewise_eq_of_notMem _ _ _ hz, α.2.2.2 z hz]
      rfl
  exact (h.nnnorm.coe_nnreal_ennreal).pow_const 2

theorem energy_zero : energy W i 0 = 0 := by
  have h (z : ℂ) : normSqSum ((0 : invariantForms W i).1 z) = 0 := normSqSum_zero
  simp only [energy, h, mul_zero, lintegral_zero]

theorem measurable_weight : Measurable fun z : ℂ =>
    ENNReal.ofReal (z.im ^ (2 * i) / (z.im ^ 2 * i.factorial)) :=
  (((Complex.continuous_im.pow _).measurable).div
    ((Complex.continuous_im.pow 2).mul continuous_const).measurable).ennreal_ofReal

theorem energy_add_le (α β : invariantForms W i) :
    energy W i (α + β) ≤ 2 * (energy W i α + energy W i β) := by
  have h : Measurable fun z : ℂ =>
      ENNReal.ofReal (z.im ^ (2 * i) / (z.im ^ 2 * i.factorial)) * normSqSum (α.1 z) :=
    measurable_weight.mul (measurable_normSqSum α)
  rw [energy, energy, energy, ← lintegral_add_left h, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun z => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_right (normSqSum_add_le _ _) _

theorem energy_smul (c : ℂ) (α : invariantForms W i) :
    energy W i (c • α) = (‖c‖₊ : ℝ≥0∞) ^ 2 * energy W i α := by
  rw [energy, energy, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun z => ?_
  rw [mul_left_comm]
  exact congrArg _ (normSqSum_smul c _)

theorem energy_restrict_le (h : V ≤ W) (α : invariantForms W i) :
    energy V i (restrict h i α) ≤ energy W i α := by
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ cover V
  · rw [restrict_apply h α hz]
  · rw [(restrict h i α).2.2.2 z hz, normSqSum_zero, mul_zero]
    exact zero_le

theorem cover_iSup (V : ℕ → Opens puncturedDisc) : cover (⨆ n, V n) = ⋃ n, cover (V n) := by
  ext z
  simp only [cover, Opens.mem_iSup, mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨q, ⟨n, hn⟩, he⟩ => ⟨n, q, hn, he⟩, fun ⟨n, q, hn, he⟩ => ⟨q, ⟨n, hn⟩, he⟩⟩

theorem disjoint_cover (h : Disjoint V W) : Disjoint (cover V) (cover W) := by
  refine disjoint_left.2 ?_
  rintro z ⟨q, hq, he⟩ ⟨r, hr, he'⟩
  obtain rfl : q = r := Subtype.ext (he.trans he'.symm)
  exact h.le_bot ⟨hq, hr⟩

/-- The energy over a disjoint union is the sum of the energies. -/
theorem energy_iSup (V : ℕ → Opens puncturedDisc) (hV : Pairwise fun m n => Disjoint (V m) (V n))
    (α : invariantForms (⨆ n, V n) i) :
    energy (⨆ n, V n) i α = ∑' n, energy (V n) i (restrict (le_iSup V n) i α) := by
  have hm (n : ℕ) : Measurable fun z : ℂ =>
      ENNReal.ofReal (z.im ^ (2 * i) / (z.im ^ 2 * i.factorial)) *
        normSqSum ((restrict (le_iSup V n) i α).1 z) :=
    measurable_weight.mul (measurable_normSqSum _)
  simp only [energy]
  rw [← lintegral_tsum fun n => (hm n).aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  by_cases hz : z ∈ cover (⨆ n, V n)
  · rw [cover_iSup] at hz
    obtain ⟨n, hn⟩ := mem_iUnion.1 hz
    rw [tsum_eq_single n fun m hm => ?_, restrict_apply _ _ hn]
    rw [(restrict (le_iSup V m) i α).2.2.2 z fun h =>
      disjoint_left.1 (disjoint_cover (hV hm)) h hn, normSqSum_zero]
  · rw [α.2.2.2 z hz, normSqSum_zero]
    refine (ENNReal.tsum_eq_zero.2 fun n => ?_).symm
    rw [(restrict (le_iSup V n) i α).2.2.2 z fun h => hz (cover_mono (le_iSup V n) h),
      normSqSum_zero]

theorem normSqSum_eq_zero {α : ℂ [⋀^Fin i]→L[ℝ] ℂ} : normSqSum α = 0 ↔ α = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ normSqSum_zero⟩
  rw [normSqSum, Finset.sum_eq_zero_iff] at h
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Module.Basis.ext_alternating basisOneI fun v _ => ?_)
  simpa using h v (Finset.mem_univ v)

theorem im_pos_of_mem_cover {z : ℂ} (hz : z ∈ cover W) : 0 < z.im := by
  obtain ⟨q, -, he⟩ := hz
  have h1 := q.2.2
  rw [he, norm_exp, Real.exp_lt_one_iff] at h1
  have h2 : (2 * Real.pi * I * z).re = -(2 * Real.pi * z.im) := by simp [mul_re, mul_im]
  rw [h2] at h1
  have := Real.pi_pos
  nlinarith

/-- Only the zero form has energy zero. -/
theorem energy_eq_zero {α : invariantForms W i} : energy W i α = 0 ↔ α = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ energy_zero⟩
  have hm : Measurable fun z : ℂ =>
      ENNReal.ofReal (z.im ^ (2 * i) / (z.im ^ 2 * i.factorial)) * normSqSum (α.1 z) :=
    measurable_weight.mul (measurable_normSqSum α)
  have h1 := ae_imp_of_ae_restrict ((lintegral_eq_zero_iff hm).1 h)
  have h2 : volume ({z : ℂ | α.1 z ≠ 0} ∩ {z | z.re ∈ Ico (0 : ℝ) 1}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h1)
    rintro z ⟨hz, hs⟩ h0
    have hc : z ∈ cover W := by
      by_contra hc
      exact hz (α.2.2.2 z hc)
    have hy := im_pos_of_mem_cover hc
    have h3 := (mul_eq_zero.1 (h0 hs)).resolve_left (by
      rw [ENNReal.ofReal_eq_zero, not_le]
      positivity)
    exact hz (normSqSum_eq_zero.1 h3)
  have hp : ∀ (n : ℤ) (z : ℂ), α.1 (z + n) = α.1 z := fun n z => by
    have hp : Function.Periodic α.1 1 := α.2.1
    simpa using hp.int_mul n z
  have h3 : volume {z : ℂ | α.1 z ≠ 0} = 0 := by
    refine measure_mono_null (t := ⋃ n : ℤ, (fun z : ℂ => z + n) ⁻¹'
      ({z : ℂ | α.1 z ≠ 0} ∩ {z | z.re ∈ Ico (0 : ℝ) 1})) (fun z hz => ?_)
      (measure_iUnion_null fun n => by rw [measure_preimage_add_right, h2])
    refine mem_iUnion.2 ⟨-⌊z.re⌋, ?_, ?_⟩
    · show α.1 _ ≠ 0
      rw [hp]
      exact hz
    · have h4 : (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re = Int.fract z.re := by
        rw [add_re, intCast_re, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
      show (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re ∈ Ico (0 : ℝ) 1
      rw [h4]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h4 : EqOn α.1 (fun _ => 0) (cover W) := Measure.eqOn_open_of_ae_eq (μ := volume)
    (ae_restrict_of_ae (ae_iff.2 h3)) (isOpen_cover W) α.2.2.1.continuousOn continuousOn_const
  exact ext_cover fun z hz => h4 hz

end ComplementaryLemmas.CuspForms
