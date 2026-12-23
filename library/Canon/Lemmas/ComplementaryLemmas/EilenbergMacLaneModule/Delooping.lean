import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.Cubes
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A delooping of a normed module

A normed module `H` is the submodule of constant functions in the complete normed module of
integrable functions from an interval of length two to `H`. Cutting functions off contracts the
latter to zero, so the quotient by the constants is a delooping of `H`.

## Main definitions

* `ComplementaryLemmas.EilenbergMacLane.Delooping k H`: the quotient.
* `ComplementaryLemmas.EilenbergMacLane.cut`: the contraction of the integrable functions.
* `ComplementaryLemmas.EilenbergMacLane.loop`: the loop of an element of `H` in the delooping.
-/

universe u

open Set Function Filter Topology MeasureTheory
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- Length on the interval from zero to two. -/
abbrev length : Measure ℝ := volume.restrict (Ioc 0 2)

variable (k : Type u) [NormedCommRing k] (H : Type u) [NormedAddCommGroup H] [Module k H]
  [IsBoundedSMul k H]

/-- The integrable functions on the interval with values in `H`. -/
abbrev Cone : Type u := Lp H 1 length

/-- The constant functions. -/
abbrev constants : H →L[k] Cone H := Lp.constL 1 length k

variable {H} in
theorem norm_constants (h : H) : ‖constants k H h‖ = 2 * ‖h‖ := by
  refine (Lp.norm_const' (p := 1) (μ := length) (c := h) one_ne_zero ENNReal.one_ne_top).trans ?_
  simp [mul_comm]

variable {H} in
/-- The function cut off at twice `s`. -/
def cutOff (s : I) (f : Cone H) : Cone H :=
  ((Lp.memLp f).indicator (measurableSet_Iic (a := 2 * (s : ℝ)))).toLp _

variable {H} in
theorem coeFn_cutOff (s : I) (f : Cone H) :
    cutOff s f =ᵐ[length] (Iic (2 * (s : ℝ))).indicator f :=
  MemLp.coeFn_toLp _

/-- Cutting off, as a linear map. -/
def cut (s : I) : Cone H →ₗ[k] Cone H where
  toFun := cutOff s
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cutOff s (f + g), coeFn_cutOff s f, coeFn_cutOff s g, Lp.coeFn_add f g,
      Lp.coeFn_add (cutOff s f) (cutOff s g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₂, h₃]
    by_cases hx : x ∈ Iic (2 * (s : ℝ))
    · simp only [indicator_of_mem hx, h₄, Pi.add_apply]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' a f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cutOff s (a • f), coeFn_cutOff s f, Lp.coeFn_smul a f,
      Lp.coeFn_smul a (cutOff s f)] with x h₁ h₂ h₃ h₄
    rw [h₁, RingHom.id_apply, h₄, Pi.smul_apply, h₂]
    by_cases hx : x ∈ Iic (2 * (s : ℝ))
    · simp only [indicator_of_mem hx, h₃, Pi.smul_apply]
    · simp only [indicator_of_notMem hx, smul_zero]

variable {k H}

theorem coeFn_cut (s : I) (f : Cone H) : cut k H s f =ᵐ[length] (Iic (2 * (s : ℝ))).indicator f :=
  coeFn_cutOff s f

theorem norm_cut_le (s : I) (f : Cone H) : ‖cut k H s f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_cut (k := k) s f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self f x

theorem cut_zero (f : Cone H) : cut k H 0 f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cut (k := k) 0 f, Lp.coeFn_zero H 1 length,
    ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := 2))] with x h₁ h₂ hx
  rw [h₁, h₂, Pi.zero_apply, indicator_of_notMem]
  simpa using hx.1

theorem cut_one (f : Cone H) : cut k H 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cut (k := k) 1 f,
    ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := 2))] with x h₁ hx
  rw [h₁, indicator_of_mem]
  simpa using hx.2

/-- The size of the part of a function between two places. -/
theorem norm_cut_sub_cut (f : Cone H) {s t : I} (hst : s ≤ t) :
    ‖cut k H t f - cut k H s f‖ = ∫ x in (2 * s : ℝ)..(2 * t), ‖f x‖ ∂length := by
  have h2 : 2 * (s : ℝ) ≤ 2 * t := by
    have : (s : ℝ) ≤ t := hst
    linarith
  rw [intervalIntegral.integral_of_le h2, ← integral_indicator measurableSet_Ioc,
    L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cut (k := k) s f, coeFn_cut (k := k) t f,
    Lp.coeFn_sub (cut k H t f) (cut k H s f)] with x h₁ h₂ h₃
  rw [h₃, Pi.sub_apply, h₁, h₂]
  by_cases hs : x ≤ 2 * (s : ℝ)
  · rw [indicator_of_mem (show x ∈ Iic (2 * (t : ℝ)) from hs.trans h2),
      indicator_of_mem (show x ∈ Iic (2 * (s : ℝ)) from hs), sub_self, norm_zero,
      indicator_of_notMem fun h => (not_lt.2 hs) h.1]
  · rw [indicator_of_notMem (show x ∉ Iic (2 * (s : ℝ)) from hs), sub_zero]
    by_cases ht : x ≤ 2 * (t : ℝ)
    · rw [indicator_of_mem (show x ∈ Iic (2 * (t : ℝ)) from ht),
        indicator_of_mem (show x ∈ Ioc (2 * (s : ℝ)) (2 * t) from ⟨not_le.1 hs, ht⟩)]
    · rw [indicator_of_notMem (show x ∉ Iic (2 * (t : ℝ)) from ht), norm_zero,
        indicator_of_notMem fun h => ht h.2]

theorem intervalIntegrable_norm (f : Cone H) (a b : ℝ) :
    IntervalIntegrable (fun x => ‖f x‖) length a b :=
  (L1.integrable_coeFn f).norm.intervalIntegrable

/-- The parts of a function cut off at different places depend continuously on the place. -/
theorem continuous_cut_left (f : Cone H) : Continuous fun s : I => cut k H s f := by
  let Φ : ℝ → ℝ := fun b => ∫ x in (0 : ℝ)..b, ‖f x‖ ∂length
  have hΦ : Continuous Φ := intervalIntegral.continuous_primitive (intervalIntegrable_norm f) 0
  have key (s t : I) (hst : s ≤ t) : ‖cut k H t f - cut k H s f‖ = Φ (2 * t) - Φ (2 * s) := by
    rw [norm_cut_sub_cut f hst, intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_norm f _ _) (intervalIntegrable_norm f _ _)]
  refine Metric.continuous_iff'.2 fun s ε hε => ?_
  have h1 : Continuous fun t : I => Φ (2 * t) := hΦ.comp (by fun_prop)
  filter_upwards [Metric.continuous_iff'.1 h1 s ε hε] with t ht
  refine lt_of_le_of_lt ?_ ht
  rw [dist_eq_norm, Real.dist_eq]
  rcases le_total s t with h | h
  · rw [key s t h]
    exact le_abs_self _
  · rw [← norm_neg, neg_sub, key t s h, ← neg_sub]
    exact neg_le_abs _

/-- The size of a function is the sum of the sizes of its parts. -/
theorem norm_eq_add (f : Cone H) (s : I) : ‖f‖ = ‖cut k H s f‖ + ‖f - cut k H s f‖ := by
  have h₁ := norm_cut_sub_cut (k := k) f (unitInterval.nonneg' (t := s))
  have h₂ := norm_cut_sub_cut (k := k) f (unitInterval.le_one' (t := s))
  have h₃ := norm_cut_sub_cut (k := k) f (zero_le_one (α := I))
  rw [cut_zero, sub_zero] at h₁ h₃
  rw [cut_one] at h₂ h₃
  rw [h₁, h₂, h₃, intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_norm f _ _)
    (intervalIntegrable_norm f _ _)]

theorem norm_cut_sub_cut_constants (h : H) {s t : I} (hst : s ≤ t) :
    ‖cut k H t (constants k H h) - cut k H s (constants k H h)‖ = 2 * (t - s) * ‖h‖ := by
  have h2 : 2 * (s : ℝ) ≤ 2 * t := by
    have : (s : ℝ) ≤ t := hst
    linarith
  rw [norm_cut_sub_cut _ hst, intervalIntegral.integral_of_le h2]
  have hc : ∀ᵐ x ∂length.restrict (Ioc (2 * (s : ℝ)) (2 * t)), ‖constants k H h x‖ = ‖h‖ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [Lp.coeFn_const 1 length h] with x hx
    exact congrArg norm hx
  rw [integral_congr_ae hc, setIntegral_const, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Ioc (by linarith [s.2.1]) (by linarith [t.2.2])),
    Real.volume_real_Ioc_of_le h2, smul_eq_mul]
  ring

variable (k H) in
/-- Cutting off contracts the integrable functions. -/
def coneContraction : Contraction (Cone H) where
  toFun s := (cut k H s).toAddMonoidHom
  continuous_toFun := continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun s => LipschitzWith.of_dist_le_mul fun f g => by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      exact (congrArg norm (map_sub (cut k H s) f g).symm).trans_le (norm_cut_le s _))
    fun f => continuous_cut_left (k := k) f
  norm_le := norm_cut_le (k := k)
  zero := cut_zero (k := k)
  one := cut_one (k := k)

variable [CompleteSpace H]

variable (k H) in
/-- The constant functions form a closed submodule. -/
instance isClosed_range_constants :
    IsClosed (LinearMap.range (constants k H).toLinearMap : Set (Cone H)) := by
  have h : AntilipschitzWith 1 (constants k H) := AddMonoidHomClass.antilipschitz_of_bound _
    fun x => by
      rw [norm_constants, NNReal.coe_one, one_mul]
      linarith [norm_nonneg x]
  exact h.isClosed_range (constants k H).uniformContinuous

variable (k H) in
/-- The delooping: integrable functions up to constants. -/
abbrev Delooping : Type u := Cone H ⧸ LinearMap.range (constants k H).toLinearMap

variable (k H) in
/-- The projection to the delooping. -/
abbrev proj : Cone H →ₗ[k] Delooping k H := Submodule.mkQ _

theorem norm_proj_le (f : Cone H) : ‖proj k H f‖ ≤ ‖f‖ := Submodule.Quotient.norm_mk_le _ f

omit [CompleteSpace H] in
theorem proj_eq_zero_iff {f : Cone H} : proj k H f = 0 ↔ ∃ h, constants k H h = f :=
  Submodule.Quotient.mk_eq_zero _

theorem exists_proj_eq (x : Delooping k H) : ∃ f, proj k H f = x ∧ ‖f‖ ≤ 2 * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, map_zero _, by simp⟩
  · obtain ⟨f, hf, hfn⟩ := Submodule.Quotient.norm_mk_lt x (norm_pos_iff.2 hx)
    exact ⟨f, hf, by linarith⟩

variable (k H) in
/-- The loop of an element of `H` in the delooping. -/
def loop : H →ₗ[k] C(I, Delooping k H) where
  toFun h := ⟨fun t => proj k H (cut k H t (constants k H h)),
    (AddMonoidHomClass.continuous_of_bound (proj k H) 1 fun f => by
      rw [one_mul]
      exact norm_proj_le f).comp (continuous_cut_left _)⟩
  map_add' h h' := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add]
  map_smul' a h := ContinuousMap.ext fun t => by
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul, RingHom.id_apply]

theorem loop_apply (h : H) (t : I) :
    loop k H h t = proj k H (cut k H t (constants k H h)) := rfl

theorem loop_zero (h : H) : loop k H h 0 = 0 := by rw [loop_apply, cut_zero, map_zero]

theorem loop_one (h : H) : loop k H h 1 = 0 := by
  rw [loop_apply, cut_one]
  exact proj_eq_zero_iff.2 ⟨h, rfl⟩

theorem norm_loop_apply_le (h : H) (t : I) : ‖loop k H h t‖ ≤ ‖h‖ := by
  have h0 := norm_nonneg h
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · refine (norm_proj_le _).trans ?_
    have := norm_cut_sub_cut_constants (k := k) h (unitInterval.nonneg' (t := t))
    rw [cut_zero, sub_zero] at this
    rw [this, Icc.coe_zero, sub_zero]
    nlinarith
  · have h1 : loop k H h t = -proj k H (constants k H h - cut k H t (constants k H h)) := by
      rw [map_sub, proj_eq_zero_iff.2 ⟨h, rfl⟩, zero_sub, neg_neg, loop_apply]
    rw [h1, norm_neg]
    refine (norm_proj_le _).trans ?_
    have := norm_cut_sub_cut_constants (k := k) h (unitInterval.le_one' (t := t))
    rw [cut_one] at this
    rw [this, Icc.coe_one]
    nlinarith

theorem norm_loop_mid (h : H) : ‖loop k H h mid‖ = ‖h‖ := by
  refine le_antisymm (norm_loop_apply_le h mid) (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨f, hf, hfn⟩ := Submodule.Quotient.norm_mk_lt (loop k H h mid) hε
  refine lt_of_le_of_lt ?_ hfn
  have h0 : proj k H (f - cut k H mid (constants k H h)) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 hf
  obtain ⟨g, hg⟩ := proj_eq_zero_iff.1 h0
  obtain rfl : f = cut k H mid (constants k H h) + constants k H g := by
    rw [hg]
    abel
  have hcut : cut k H mid (cut k H mid (constants k H h)) = cut k H mid (constants k H h) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_cut (k := k) mid (cut k H mid (constants k H h)),
      coeFn_cut (k := k) mid (constants k H h)] with x h₁ h₂
    rw [h₁]
    by_cases hx : x ∈ Iic (2 * ((mid : I) : ℝ))
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, h₂, indicator_of_notMem hx]
  have e₁ : cut k H mid (cut k H mid (constants k H h) + constants k H g) =
      cut k H mid (constants k H (h + g)) := by
    rw [map_add, hcut, ← map_add, ← map_add]
  have e₂ : cut k H mid (constants k H h) + constants k H g - cut k H mid (constants k H (h + g)) =
      constants k H g - cut k H mid (constants k H g) := by
    rw [map_add, map_add]
    abel
  have n₁ := norm_cut_sub_cut_constants (k := k) (h + g) (unitInterval.nonneg' (t := mid))
  have n₂ := norm_cut_sub_cut_constants (k := k) g (unitInterval.le_one' (t := mid))
  rw [cut_zero, sub_zero] at n₁
  rw [cut_one] at n₂
  rw [norm_eq_add (k := k) _ mid, e₁, e₂, n₁, n₂]
  have hm : ((mid : I) : ℝ) = 1 / 2 := rfl
  rw [hm, Icc.coe_zero, Icc.coe_one]
  have := norm_sub_le (h + g) g
  rw [add_sub_cancel_right] at this
  linarith

end ComplementaryLemmas.EilenbergMacLane
