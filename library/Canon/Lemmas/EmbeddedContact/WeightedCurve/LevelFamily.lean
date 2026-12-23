/-
Integrals of a family of functions over superlevel sets in the plane.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Families of integrals over superlevel sets

Let `h` be a function on the plane that tends to minus infinity. The integral of a function over the
set where `h > c` depends continuously on the function and on `c`, if the functions vanish on the
boundaries of these sets. So if all these integrals are integers and one of the functions is zero,
then all integrals are zero, and the functions are bounded in the mean by their negative parts.

## Main result

* `EmbeddedContact.lintegral_abs_le_of_forall_exists_int`
-/

open Filter MeasureTheory Metric Set Topology

noncomputable section

namespace EmbeddedContact

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {h : ℂ → ℝ} {c : X → ℝ}
  {φ : X → ℂ → ℝ} (hh : Continuous h) (hinf : Tendsto h (cocompact ℂ) atBot) (hc : Continuous c)
  (hφ : Continuous fun p : X × ℂ => φ p.1 p.2) (h0 : ∀ x w, h w = c x → φ x w = 0)

include hh hinf in
/-- Superlevel sets of a function that tends to minus infinity are compact. -/
theorem isCompact_superlevel (m : ℝ) : IsCompact {w | m ≤ h w} := by
  obtain ⟨K, hK, hKm⟩ := mem_cocompact.1 (hinf.eventually_lt_atBot m)
  refine hK.of_isClosed_subset (isClosed_le continuous_const hh) fun w hw => ?_
  by_contra hwK
  have : h w < m := hKm hwK
  exact this.not_ge hw

include hh hinf hc hφ h0 in
/-- The integral over a superlevel set is continuous if the functions vanish on its boundary. -/
theorem continuous_setIntegral_superlevel : Continuous fun x => ∫ w in {w | c x < h w}, φ x w := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hK := isCompact_superlevel hh hinf (c x₀ - 1)
  set K := {w | c x₀ - 1 ≤ h w}
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := φ x₀)
    (hφ.comp (.prodMk_right x₀)).continuousOn
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ K, ‖φ x w‖ < B + 1 :=
    hK.eventually_forall_of_forall_eventually fun w hw =>
      hφ.norm.continuousAt.eventually_lt_const ((hB w hw).trans_lt (lt_add_one B))
  have h2 : ∀ᶠ x in 𝓝 x₀, c x₀ - 1 < c x :=
    hc.continuousAt.eventually_const_lt (sub_one_lt _)
  have hm (x : X) : MeasurableSet {w | c x < h w} := (isOpen_lt continuous_const hh).measurableSet
  simp only [← integral_indicator (hm _)]
  refine continuousAt_of_dominated (bound := K.indicator fun _ => B + 1)
    (.of_forall fun x => (hφ.comp (.prodMk_right x)).aestronglyMeasurable.indicator (hm x)) ?_
    ((integrable_indicator_iff hK.measurableSet).2 (by simp [hK.measure_lt_top])) ?_
  · filter_upwards [h1, h2] with x hx hx'
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ {w | c x < h w}
    · have hwK : w ∈ K := hx'.le.trans (le_of_lt hw)
      rw [indicator_of_mem hw, indicator_of_mem hwK]
      exact (hx w hwK).le
    · rw [indicator_of_notMem hw, norm_zero]
      exact indicator_nonneg (fun w hw => (norm_nonneg _).trans (hx w hw).le) w
  · refine ae_of_all _ fun w => ?_
    have hw : Continuous fun x => φ x w := hφ.comp (.prodMk_left w)
    rcases lt_trichotomy (c x₀) (h w) with hlt | heq | hgt
    · refine hw.continuousAt.congr ?_
      filter_upwards [hc.continuousAt.eventually_lt_const hlt] with x hx
      exact (indicator_of_mem (s := {w | c x < h w}) hx _).symm
    · have hz := h0 x₀ w heq.symm
      have hz' : ({w | c x₀ < h w}.indicator (φ x₀)) w = 0 := by
        rw [indicator_apply, hz, ite_self]
      rw [ContinuousAt, hz']
      refine squeeze_zero_norm (fun x => norm_indicator_le_norm_self _ _) ?_
      simpa [hz] using hw.norm.tendsto x₀
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hc.continuousAt.eventually_const_lt hgt] with x hx
      exact (indicator_of_notMem (s := {w | c x < h w}) (not_lt_of_gt hx) _).symm

include hh hinf hc hφ h0 in
/-- If the integrals over the superlevel sets are integers and one of the functions vanishes on its
set, then the functions are bounded by their negative parts. -/
theorem lintegral_abs_le_of_forall_exists_int [PreconnectedSpace X]
    (hn : ∀ x, ∃ m : ℤ, ∫ w in {w | c x < h w}, φ x w = m)
    (h1 : ∃ x, ∀ w, c x < h w → φ x w = 0) {ε : ℝ} (hε : |ε| = 1) (x : X) :
    ∫⁻ w in {w | c x ≤ h w}, ENNReal.ofReal |φ x w| ≤
      2 * ∫⁻ w in {w | c x ≤ h w}, ENNReal.ofReal (-(ε * φ x w)) := by
  have hzero : ∫ w in {w | c x < h w}, φ x w = 0 := by
    choose m hm using hn
    have hmc : Continuous m := by
      refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
      simpa only [Function.comp_def, ← hm] using
        continuous_setIntegral_superlevel hh hinf hc hφ h0
    obtain ⟨x₁, hx₁⟩ := h1
    have h2 : ∫ w in {w | c x₁ < h w}, φ x₁ w = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hx₁
    rw [hm, PreconnectedSpace.constant ‹_› hmc (x := x) (y := x₁), ← hm, h2]
  have hsub : {w | c x < h w} ⊆ {w | c x ≤ h w} := fun w (hw : c x < h w) => hw.le
  have hint : IntegrableOn (fun w => ε * φ x w) {w | c x < h w} :=
    (((hφ.comp (.prodMk_right x)).continuousOn.integrableOn_compact
      (isCompact_superlevel hh hinf (c x))).mono_set hsub).const_mul ε
  have hadd (a : ℝ) : ENNReal.ofReal |a| = ENNReal.ofReal (ε * a) + ENNReal.ofReal (-(ε * a)) := by
    rw [← one_mul |a|, ← hε, ← abs_mul]
    rcases le_total 0 (ε * a) with h | h
    · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
    · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
  have heq : ∫⁻ w in {w | c x < h w}, ENNReal.ofReal (ε * φ x w) =
      ∫⁻ w in {w | c x < h w}, ENNReal.ofReal (-(ε * φ x w)) := by
    have h3 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
    rw [integral_const_mul, hzero, mul_zero, eq_comm, sub_eq_zero] at h3
    exact (ENNReal.toReal_eq_toReal_iff' hint.lintegral_lt_top.ne
      hint.neg.lintegral_lt_top.ne).1 h3
  have hle : ∫⁻ w in {w | c x ≤ h w}, ENNReal.ofReal |φ x w| =
      ∫⁻ w in {w | c x < h w}, ENNReal.ofReal |φ x w| := by
    rw [← lintegral_indicator (isClosed_le continuous_const hh).measurableSet,
      ← lintegral_indicator (isOpen_lt continuous_const hh).measurableSet]
    refine lintegral_congr fun w => ?_
    rcases eq_or_ne (h w) (c x) with h3 | h3
    · simp [indicator_apply, h0 x w h3]
    · simp [indicator_apply, h3.symm.le_iff_lt]
  rw [hle]
  simp only [hadd]
  rw [lintegral_add_left' hint.aemeasurable.ennreal_ofReal, heq, ← two_mul]
  gcongr

end EmbeddedContact
