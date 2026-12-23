/-
Smooth families of functions of one real variable with non-degenerate critical points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue

/-!
# Families of Morse functions on an interval

A smooth family `h s` of functions on `[0, 1]` that have only non-degenerate critical points, and
their extreme values at the ends, cannot lose or gain its last critical point between the ends.

## Main results

* `NondegenerateCritical.deriv_ne_zero_of_family`: if one function of the family has no critical
  point between the ends, then none has.
-/

open Set Filter Topology
open scoped ContDiff

namespace NondegenerateCritical

variable {h : ℝ → ℝ → ℝ}

/-- The derivative along the second variable of a smooth function is smooth. -/
theorem contDiff_deriv_snd (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (h p.1) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (h p.1) p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => h q.1 q.2) p (0, 1) := by
    funext p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => h q.1 q.2)
        (fderiv ℝ (fun q : ℝ × ℝ => h q.1 q.2) p) (p.1, p.2) :=
      (hh.differentiable (by simp) p).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    exact (h1.comp_hasDerivAt p.2 h2).deriv
  rw [e]
  exact (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- At the right end of an interval, where a function has its maximum, its derivative is not
negative, and if it vanishes the second derivative is not positive. -/
theorem deriv_nonneg_of_forall_lt {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f t < f 1) :
    0 ≤ deriv f 1 ∧ (deriv f 1 = 0 → deriv (deriv f) 1 ≤ 0) := by
  constructor
  · have hm : IsMaxOn f (Ioc 0 1) 1 := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact le_refl (f 1)
      · exact (h t ⟨ht.1, h1⟩).le
    have := hm.localize.hasFDerivWithinAt_nonpos (hf 1).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_openSegment_subset (y := 0) (by
        rw [openSegment_symm, openSegment_eq_Ioo zero_lt_one]
        exact Ioo_subset_Ioc_self))
    simpa [← neg_eq_neg_one_mul] using this
  · refine fun h0 => not_lt.1 fun hlt => ?_
    obtain ⟨ε, hε, hb⟩ :=
      Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_sign_eq_of_deriv_pos hlt h0)
    have hm : max (1 / 2) (1 - ε / 2) < (1 : ℝ) := max_lt (by norm_num) (by linarith)
    have hanti : StrictAntiOn f (Icc (max (1 / 2) (1 - ε / 2)) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have h1 := (le_max_right (1 / 2) (1 - ε / 2)).trans_lt ht.1
      have := hb (y := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])
      rwa [sign_neg (sub_neg.2 ht.2), sign_eq_neg_one_iff] at this
    exact lt_asymm (hanti (left_mem_Icc.2 hm.le) (right_mem_Icc.2 hm.le) hm)
      (h _ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _), hm⟩)

/-- Near an end of the interval at which all functions of a smooth family have their maximum there
is no other critical point, if this end is no degenerate critical point. -/
theorem eventually_deriv_ne_zero_of_lt (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) {s₀ : ℝ}
    (hend : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s t < h s 1)
    (hM : deriv (h s₀) 1 = 0 → deriv (deriv (h s₀)) 1 ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), p.2 ∈ Ioo (0 : ℝ) 1 → deriv (h p.1) p.2 ≠ 0 := by
  have hu := contDiff_deriv_snd hh
  have hv : Continuous fun p : ℝ × ℝ => deriv (deriv (h p.1)) p.2 :=
    (contDiff_deriv_snd (h := fun s => deriv (h s)) hu).continuous
  have hpos : ∀ s, 0 ≤ deriv (h s) 1 ∧ (deriv (h s) 1 = 0 → deriv (deriv (h s)) 1 ≤ 0) := fun s =>
    deriv_nonneg_of_forall_lt
      ((hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) (hend s)
  by_cases h0 : deriv (h s₀) 1 = 0
  · have hneg : deriv (deriv (h s₀)) 1 < 0 := lt_of_le_of_ne ((hpos s₀).2 h0) (hM h0)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hv.tendsto (s₀, 1)).eventually_lt_const hneg)
    refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun p hp hp' => ?_⟩
    have hanti : StrictAntiOn (deriv (h p.1)) (Icc p.2 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hu.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      refine hb (p.1, t) ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
      refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [ht.2]),
        abs_of_nonpos (by linarith [hp'.2])]
      linarith [ht.1]
    exact ((hpos p.1).1.trans_lt (hanti (left_mem_Icc.2 hp'.2.le) (right_mem_Icc.2 hp'.2.le)
      hp'.2)).ne'
  · exact ((hu.continuous.tendsto (s₀, 1)).eventually_ne h0).mono fun p hp _ => hp

/-- If at one time a function of a smooth family has no critical point between the ends, then near
that time none has. -/
theorem eventually_forall_deriv_ne_zero (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) {s₀ : ℝ}
    (h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 0), p.2 ∈ Ioo (0 : ℝ) 1 → deriv (h p.1) p.2 ≠ 0)
    (h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), p.2 ∈ Ioo (0 : ℝ) 1 → deriv (h p.1) p.2 ≠ 0)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (h s₀) t ≠ 0) :
    ∀ᶠ s in 𝓝 s₀, ∀ t ∈ Ioo (0 : ℝ) 1, deriv (h s) t ≠ 0 := by
  have := isCompact_Icc (a := (0 : ℝ)) (b := 1).eventually_forall_of_forall_eventually
    (x₀ := s₀) (P := fun s t => t ∈ Ioo (0 : ℝ) 1 → deriv (h s) t ≠ 0) fun t ht => ?_
  · exact this.mono fun s hs t ht => hs t (Ioo_subset_Icc_self ht) ht
  · rcases eq_or_lt_of_le ht.1 with rfl | h0t
    · exact h0
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact h1
      · exact ((contDiff_deriv_snd hh).continuous.continuousAt.eventually_ne (hs t ⟨h0t, ht1⟩)).mono
          fun p hp _ => hp

/-- A non-degenerate critical point persists. -/
theorem eventually_exists_deriv_eq_zero (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) {s₀ t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (h0 : deriv (h s₀) t₀ = 0) (hM : deriv (deriv (h s₀)) t₀ ≠ 0) :
    ∀ᶠ s in 𝓝 s₀, ∃ t ∈ Ioo (0 : ℝ) 1, deriv (h s) t = 0 := by
  wlog hpos : 0 < deriv (deriv (h s₀)) t₀ generalizing h
  · have hd : ∀ s, deriv (fun t => -h s t) = fun t => -deriv (h s) t := fun s =>
      funext fun t => deriv.fun_neg
    have := this (h := fun s t => -h s t) hh.neg (by simp only [hd, h0, neg_zero])
      (by rw [hd, deriv.fun_neg]; exact neg_ne_zero.2 hM)
      (by rw [hd, deriv.fun_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hM))
    simpa only [hd, neg_eq_zero] using this
  have hu := (contDiff_deriv_snd hh).continuous
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1
    ((eventually_nhdsWithin_sign_eq_of_deriv_pos hpos h0).and (Ioo_mem_nhds ht₀.1 ht₀.2))
  have h1 := hb (y := t₀ - ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h2 := hb (y := t₀ + ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h1' : deriv (h s₀) (t₀ - ε / 2) < 0 := by
    rw [← sign_eq_neg_one_iff, h1.1, sign_eq_neg_one_iff]; linarith
  have h2' : 0 < deriv (h s₀) (t₀ + ε / 2) := by
    rw [← sign_eq_one_iff, h2.1, sign_eq_one_iff]; linarith
  have hc : ∀ t, ContinuousAt (fun s => deriv (h s) t) s₀ := fun t =>
    (hu.comp (continuous_id.prodMk continuous_const)).continuousAt
  filter_upwards [(hc _).eventually_lt_const h1', (hc _).eventually_const_lt h2'] with s hs1 hs2
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith : t₀ - ε / 2 ≤ t₀ + ε / 2)
    ((hu.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc _ _)) ⟨hs1.le, hs2.le⟩
  exact ⟨t, ⟨h1.2.1.trans_le ht.1, ht.2.trans_lt h2.2.2⟩, e⟩

/-- Near an end of the interval at which all functions of a smooth family have an extreme value
there is no other critical point, if this end is no degenerate critical point. -/
theorem eventually_deriv_ne_zero_of_lt_or_gt (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) {s₀ : ℝ}
    (hend : (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s t < h s 1) ∨ ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s 1 < h s t)
    (hM : deriv (h s₀) 1 = 0 → deriv (deriv (h s₀)) 1 ≠ 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (s₀, 1), p.2 ∈ Ioo (0 : ℝ) 1 → deriv (h p.1) p.2 ≠ 0 := by
  rcases hend with hend | hend
  · exact eventually_deriv_ne_zero_of_lt hh hend hM
  · have hd : ∀ s, deriv (fun t => -h s t) = fun t => -deriv (h s) t := fun s =>
      funext fun t => deriv.fun_neg
    have := eventually_deriv_ne_zero_of_lt (h := fun s t => -h s t) (s₀ := s₀) hh.neg
      (fun s t ht => neg_lt_neg (hend s t ht)) (fun e => by
        rw [hd] at e ⊢
        rw [deriv.fun_neg]
        exact neg_ne_zero.2 (hM (neg_eq_zero.1 e)))
    simpa only [hd, ne_eq, neg_eq_zero] using this

/-- **No critical point is born** along a smooth family of functions on an interval that have only
non-degenerate critical points and have their extreme values at the ends. -/
theorem deriv_ne_zero_of_family (hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2)
    (hM : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, deriv (h s) t = 0 → deriv (deriv (h s)) t ≠ 0)
    (h0 : (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s t < h s 0) ∨ ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s 0 < h s t)
    (h1 : (∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s t < h s 1) ∨ ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, h s 1 < h s t)
    {s₀ : ℝ} (hs : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (h s₀) t ≠ 0) (s : ℝ) :
    ∀ t ∈ Ioo (0 : ℝ) 1, deriv (h s) t ≠ 0 := by
  have hd : ∀ s t, deriv (fun t => h s (1 - t)) t = -deriv (h s) (1 - t) := fun s t =>
    deriv_comp_const_sub ..
  have hr : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  suffices h : IsClopen {s | ∀ t ∈ Ioo (0 : ℝ) 1, deriv (h s) t ≠ 0} from
    (h.eq_univ ⟨s₀, hs⟩).symm.subset (mem_univ s)
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_),
    isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
  · simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨t, ht, e⟩ := hs
    filter_upwards [eventually_exists_deriv_eq_zero hh ht e (hM s t (Ioo_subset_Icc_self ht) e)]
      with s' ⟨t', ht', e'⟩ hs'
    exact hs' t' ht' e'
  · refine eventually_forall_deriv_ne_zero hh ?_
      (eventually_deriv_ne_zero_of_lt_or_gt hh h1 (hM s 1 (right_mem_Icc.2 zero_le_one))) hs
    have := eventually_deriv_ne_zero_of_lt_or_gt (h := fun s t => h s (1 - t)) (s₀ := s)
      (hh.comp (g := fun p : ℝ × ℝ => h p.1 p.2)
        (contDiff_fst.prodMk ((contDiff_const (c := (1 : ℝ))).sub contDiff_snd)))
      (by
        simp only [sub_self]
        exact h0.imp (fun h s t ht => h s _ (hr t ht)) fun h s t ht => h s _ (hr t ht))
      (fun e => by
        rw [hd, neg_eq_zero, sub_self] at e
        rw [funext (hd s), deriv.fun_neg, deriv_comp_const_sub (f := deriv (h s)), sub_self,
          neg_neg]
        exact hM s 0 (left_mem_Icc.2 zero_le_one) e)
    have hc : Tendsto (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (𝓝 (s, 0)) (𝓝 (s, 1)) := by
      have : Continuous fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
      simpa using this.tendsto (s, 0)
    filter_upwards [hc.eventually this] with p hp ht
    simpa [hd] using hp (hr _ ht)

end NondegenerateCritical
