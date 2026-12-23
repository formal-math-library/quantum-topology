/-
The growth of functions on a punctured surface against a height.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.FloerApplications.Taubes.Surface.Height

/-!
# Growth against a height

The functions on which the operators on a punctured surface act are those with certain bounds in a
height, a function that differs little from a multiple of the coordinate at each end.

## Main results

* `FarFloer.Taubes.exists_forall_le_of_eventually`: functions with bounds near the punctures.
* `FarFloer.Taubes.mem_surfaceFields_iff`: the functions in terms of a height.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}

/-- A continuous function on a punctured surface is bounded when it is bounded near the punctures.
-/
theorem exists_forall_le_of_eventually [CompactSpace v.Domain] [T1Space v.Domain]
    {F : v.Domain → ℝ} (hF : ContinuousOn F v.interior) {A : Set v.Domain}
    (h : ∀ p ∈ v.punctures, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, z ∈ A → F z ≤ C) :
    ∃ C : ℝ, ∀ z ∈ v.interior, z ∈ A → F z ≤ C := by
  have h1 : ∃ C : ℝ, ∀ z ∈ univ, z ∈ v.interior → z ∈ A → F z ≤ C := by
    refine isCompact_univ.induction_on (p := fun S => ∃ C : ℝ, ∀ z ∈ S, z ∈ v.interior → z ∈ A →
      F z ≤ C) ⟨0, fun _ h => h.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hst hz)⟩)
        (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun z hz h1 h2 => ?_⟩) fun z _ => ?_
    · exact hz.elim (fun hz => (hC z hz h1 h2).trans (le_max_left _ _))
        fun hz => (hD z hz h1 h2).trans (le_max_right _ _)
    · rw [nhdsWithin_univ]
      by_cases hz : z ∈ v.punctures
      · obtain ⟨C, hC⟩ := h z hz
        exact ⟨_, eventually_nhdsWithin_iff.1 hC, C, fun y hy h1 h2 => hy (fun h => h1 (h ▸ hz)) h2⟩
      · have h3 : v.interior ∈ 𝓝 z := v.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
        exact ⟨_, (hF.continuousAt h3).eventually_lt_const (lt_add_one (F z)), F z + 1,
          fun y hy _ _ => le_of_lt hy⟩
  obtain ⟨C, hC⟩ := h1
  exact ⟨C, fun z => hC z (mem_univ z)⟩

/-- Decay against nearly equal numbers. -/
private theorem isBigO_exp_iff_height {ι : Type*} {l : Filter ι} {f : ι → ℂ} {h a r : ι → ℝ}
    {T B c b δ : ℝ} (hδ : 0 ≤ δ) (h1 : ∀ᶠ z in l, |h z - T * r z| ≤ B) (hc : 0 < c)
    (h2 : ∀ᶠ z in l, a z ∈ Icc c b) : (f =O[l] fun z => Real.exp (-(δ * T) * r z)) ↔
      ∃ C : ℝ, ∀ᶠ z in l, ‖f z‖ * a z * Real.exp (δ * h z) ≤ C := by
  refine ⟨fun h3 => ?_, fun ⟨C, h3⟩ => .of_bound (|C| / c * Real.exp (δ * B)) ?_⟩
  · obtain ⟨C, hC, h3⟩ := h3.exists_pos
    refine ⟨C * b * Real.exp (δ * B), ?_⟩
    filter_upwards [h1, h2, h3.bound] with z h1 h2 h3
    rw [Real.norm_eq_abs, Real.abs_exp] at h3
    have h4 : Real.exp (-(δ * T) * r z) * Real.exp (δ * h z) ≤ Real.exp (δ * B) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [(abs_le.1 h1).2]
    calc ‖f z‖ * a z * Real.exp (δ * h z)
        ≤ C * Real.exp (-(δ * T) * r z) * b * Real.exp (δ * h z) := by
          gcongr
          exacts [hc.le.trans h2.1, h2.2]
      _ = C * b * (Real.exp (-(δ * T) * r z) * Real.exp (δ * h z)) := by ring
      _ ≤ C * b * Real.exp (δ * B) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hC.le (hc.le.trans (h2.1.trans h2.2)))
  · filter_upwards [h1, h2, h3] with z h1 h2 h3
    rw [Real.norm_eq_abs, Real.abs_exp]
    have h4 : Real.exp (-(δ * h z)) ≤ Real.exp (δ * B) * Real.exp (-(δ * T) * r z) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [(abs_le.1 h1).1]
    have h5 : ‖f z‖ * c ≤ |C| * Real.exp (-(δ * h z)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      refine le_trans ?_ (h3.trans (le_abs_self C))
      gcongr
      exact h2.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
    exact h5.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg C))

/-- **The functions on which the operators act**, in terms of a height `h` and a size `a`. -/
theorem mem_surfaceFields_iff [CompactSpace v.Domain] [T1Space v.Domain] {h a : v.Domain → ℝ}
    (hh : ContinuousOn h v.interior) (ha : ContinuousOn a v.interior)
    (hT : ∀ p ∈ v.punctures, ∃ T > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p,
      |h z - T * (endCoordinate v p (σ p) z).re| ≤ B)
    (hc : ∀ p ∈ v.punctures, ∃ c > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p, a z ∈ Icc c B)
    {f : v.Domain → ℂ} : f ∈ surfaceFields v σ ↔ (∀ p ∈ v.punctures, f p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ v.interior, 0 ≤ h z → ‖f z‖ * a z ≤ C * Real.exp (-δ * h z)) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ v.interior, h z ≤ 0 → ‖f z‖ * a z ≤ C * Real.exp (-ε * h z) := by
  choose! T hT B hB using hT
  choose! c hc b hb using hc
  have h0 (p : v.Domain) := (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop (B p / T p)
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) (hs : σ p = 1) : ∀ᶠ z in 𝓝[≠] p, 0 < h z := by
    filter_upwards [h0 p, hB p hp] with z h3 h4
    rw [div_lt_iff₀ (hT p hp), hs, Units.val_one, Int.cast_one, one_mul] at h3
    rw [hs] at h4
    linarith [(abs_le.1 h4).1]
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) (hs : σ p = -1) : ∀ᶠ z in 𝓝[≠] p, h z < 0 := by
    filter_upwards [h0 p, hB p hp] with z h3 h4
    rw [div_lt_iff₀ (hT p hp), hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_mul] at h3
    rw [hs] at h4
    linarith [(abs_le.1 h4).2]
  have hF (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) (δ : ℝ) :
      ContinuousOn (fun z => ‖f z‖ * a z * Real.exp (δ * h z)) v.interior :=
    (hf.continuousOn.norm.mul ha).mul (continuousOn_const.mul hh).rexp
  have hE (δ x C y : ℝ) : y ≤ C * Real.exp (-δ * x) ↔ y * Real.exp (δ * x) ≤ C := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine and_congr_right fun hf0 => and_congr_right fun hf => ⟨fun H => ⟨?_, fun ε hε => ?_⟩,
    fun H p hp => ⟨fun hs => ?_, fun hs ε hε => ?_⟩⟩
  · have h3 (p : v.Domain) (hp : p ∈ v.punctures) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ C : ℝ,
        ∀ᶠ z in 𝓝[≠] p, z ∈ {z | 0 ≤ h z} → ‖f z‖ * a z * Real.exp (δ * h z) ≤ C := by
      rcases Int.units_eq_one_or (σ p) with hs | hs
      · obtain ⟨δ, hδ, h3⟩ := (H p hp).1 hs
        filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (hT p hp))] with δ' hδ'
        have h4 : f =O[𝓝[≠] p] fun z =>
            Real.exp (-(δ' * T p) * (endCoordinate v p (σ p) z).re) := by
          refine h3.trans (.of_bound 1 ?_)
          filter_upwards [(tendsto_re_endCoordinate p (σ p)).eventually_ge_atTop 0] with z h4
          rw [hs, Units.val_one, Int.cast_one, one_mul] at h4
          rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, hs]
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ?_) h4)
          exact ((lt_div_iff₀ (hT p hp)).1 hδ'.2).le
        obtain ⟨C, hC⟩ :=
          (isBigO_exp_iff_height hδ'.1.le (hB p hp) (hc p hp) (hb p hp)).1 h4
        exact ⟨C, hC.mono fun z h _ => h⟩
      · exact .of_forall fun δ => ⟨0, (h2 p hp hs).mono fun z h3 h4 => (h3.not_ge h4).elim⟩
    obtain ⟨δ, h4, hδ⟩ := (((Filter.eventually_all_finset _).2 h3).and self_mem_nhdsWithin).exists
    obtain ⟨C, hC⟩ := exists_forall_le_of_eventually (hF hf δ) h4
    exact ⟨δ, hδ, C, fun z hz h => (hE _ _ _ _).2 (hC z hz h)⟩
  · obtain ⟨C, hC⟩ := exists_forall_le_of_eventually (hF hf ε) (A := {z | h z ≤ 0}) fun p hp => by
      rcases Int.units_eq_one_or (σ p) with hs | hs
      · exact ⟨0, (h1 p hp hs).mono fun z h3 h4 => (h3.not_ge h4).elim⟩
      · obtain ⟨C, hC⟩ := (isBigO_exp_iff_height hε.le (hB p hp) (hc p hp) (hb p hp)).1
          ((H p hp).2 hs (ε * T p) (mul_pos hε (hT p hp)))
        exact ⟨C, hC.mono fun z h _ => h⟩
    exact ⟨C, fun z hz h => (hE _ _ _ _).2 (hC z hz h)⟩
  · obtain ⟨δ, hδ, C, hC⟩ := H.1
    refine ⟨δ * T p, mul_pos hδ (hT p hp), (isBigO_exp_iff_height hδ.le (hB p hp) (hc p hp)
      (hb p hp)).2 ⟨C, ?_⟩⟩
    filter_upwards [h1 p hp hs, eventually_mem_interior p] with z h3 h4
    exact (hE _ _ _ _).1 (hC z h4 h3.le)
  · obtain ⟨C, hC⟩ := H.2 (ε / T p) (div_pos hε (hT p hp))
    have h3 := (isBigO_exp_iff_height (f := f) (div_pos hε (hT p hp)).le (hB p hp) (hc p hp)
      (hb p hp)).2 ⟨C, by
        filter_upwards [h2 p hp hs, eventually_mem_interior p] with z h3 h4
        exact (hE _ _ _ _).1 (hC z h4 h3.le)⟩
    rwa [div_mul_cancel₀ _ (hT p hp).ne'] at h3

end FarFloer.Taubes
