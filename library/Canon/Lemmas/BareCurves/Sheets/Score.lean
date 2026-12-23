/-
Scores of points on sheets.
-/
import Canon.Lemmas.BareCurves.Sheets.Clusters
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scores of points on sheets

Let a continuous kernel tell on which sheet a point lies.  The kernel defines distances between
points.  For these distances points with a high score are near to points of the same sheet only, and
the points of a compact set have high scores.

## Main result

* `BareCurves.Sheets.exists_score`
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BareCurves.Sheets

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

private theorem continuous_integral {G : Y → Y → ℝ} (hG : Continuous fun x : Y × Y => G x.1 x.2) :
    Continuous fun y => ∫ z, G y z ∂ν := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact continuous_of_dominated
    (fun y => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun y => .of_forall fun z => hB (y, z) trivial) (integrable_const B)
    (.of_forall fun z => hG.comp (continuous_id.prodMk continuous_const))

/-- **The scores of points on sheets**: points of a compact set have high scores, and only points of
one sheet are near to a point with a high score. -/
theorem exists_score {H : Y → Y → ℝ} (hH : Continuous fun x : Y × Y => H x.1 x.2) {κ : Y → ℝ}
    (hκ : ∀ y, κ y ∈ Icc (0 : ℝ) 1) {D : Type*} {e : Y → D} {Z K : Set Y}
    (h1 : ∀ y ∈ Z, ∀ z, e y = e z → H y z = κ z) (h0 : ∀ y ∈ Z, ∀ z, e y ≠ e z → H y z = 0)
    (hZ : ∀ᵐ y ∂ν, y ∈ Z) (hpos : ∀ᵐ y ∂ν, 0 < ∫ z, H y z ∂ν) (hK : IsCompact K) (hKZ : K ⊆ Z)
    (hKpos : ∀ y ∈ K, 0 < ∫ z, H y z ∂ν) :
    ∃ θ > 0, ∃ c > 0, ∀ M, 0 ≤ M →
      (∀ y ∈ K, 2 * θ ≤ score ν (fun y y' => c * ∫ z, |H y z - H y' z| ∂ν) M y) ∧
      ∀ y ∈ Z, θ ≤ score ν (fun y y' => c * ∫ z, |H y z - H y' z| ∂ν) M y →
        ∀ y' ∈ Z, c * ∫ z, |H y z - H y' z| ∂ν < 1 / 2 → e y = e y' := by
  set f := fun y => ∫ z, H y z ∂ν
  have hf : Continuous f := continuous_integral hH
  have hHi (y : Y) : Integrable (H y) ν :=
    (hH.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 {y} (hy : y ∈ Z) (z : Y) : 0 ≤ H y z := by
    by_cases h : e y = e z
    · exact (h1 y hy z h).symm ▸ (hκ z).1
    · exact (h0 y hy z h).ge
  -- points on one sheet have the distance zero, those on different sheets are far from each other
  have h3 {y y'} (hy : y ∈ Z) (hy' : y' ∈ Z) (h : e y = e y') : H y = H y' := by
    funext z
    by_cases h4 : e y = e z
    · rw [h1 y hy z h4, h1 y' hy' z (h.symm.trans h4)]
    · rw [h0 y hy z h4, h0 y' hy' z fun h5 => h4 (h.trans h5)]
  have h4 {y y'} (hy : y ∈ Z) (hy' : y' ∈ Z) (h : e y ≠ e y') :
      ∫ z, |H y z - H y' z| ∂ν = f y + f y' := by
    rw [← integral_add (hHi y) (hHi y')]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases h5 : e y = e z
    · simp [h0 y' hy' z fun h6 => h (h5.trans h6.symm), abs_of_nonneg (h2 hy z)]
    · simp [h0 y hy z h5, abs_of_nonneg (h2 hy' z)]
  obtain ⟨m, hm, hKm⟩ : ∃ m > 0, ∀ y ∈ K, m ≤ f y := by
    rcases K.eq_empty_or_nonempty with rfl | hK0
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y, hy, h5⟩ := hK.exists_isMinOn hK0 hf.continuousOn
      exact ⟨f y, hKpos y hy, fun z hz => h5 hz⟩
  obtain ⟨δ, hδ, hνδ⟩ : ∃ δ > 0, ν.real {y | f y < δ} < m / 2 := by
    have h5 : Tendsto (ν ∘ fun n : ℕ => {y | f y < 1 / (n + 1)}) atTop
        (𝓝 (ν (⋂ n : ℕ, {y | f y < 1 / (n + 1)}))) := tendsto_measure_iInter_atTop
      (fun n => (isOpen_lt hf continuous_const).measurableSet.nullMeasurableSet)
      (fun n n' hn y hy => (show f y < _ from hy).trans_le (Nat.one_div_le_one_div hn))
      ⟨0, measure_ne_top _ _⟩
    have h6 : ν (⋂ n : ℕ, {y | f y < 1 / (n + 1)}) = 0 := by
      refine measure_mono_null (t := {y | ¬0 < f y}) (fun y hy h6 => ?_) (ae_iff.1 hpos)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h6
      exact (show f y < _ from mem_iInter.1 hy n).not_gt hn
    rw [h6] at h5
    obtain ⟨n, hn⟩ := (h5.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hm))).exists
    exact ⟨1 / (n + 1), by positivity, ENNReal.toReal_lt_of_lt_ofReal hn⟩
  obtain ⟨c, hcm, hcδ⟩ : ∃ c, 3 / 2 ≤ c * m ∧ 3 / 2 ≤ c * δ :=
    ⟨max (3 / 2 / m) (3 / 2 / δ), (div_le_iff₀ hm).1 (le_max_left _ _),
      (div_le_iff₀ hδ).1 (le_max_right _ _)⟩
  have hc : 0 < c := pos_of_mul_pos_left (by linarith) hm.le
  have hf0 {y} (hy : y ∈ Z) : 0 ≤ f y := integral_nonneg (h2 hy)
  refine ⟨m / 2, half_pos hm, c, hc, ?_⟩
  obtain ⟨d, hd⟩ : ∃ d : Y → Y → ℝ, ∀ y y', d y y' = c * ∫ z, |H y z - H y' z| ∂ν :=
    ⟨_, fun _ _ => rfl⟩
  have hdc (y : Y) : Continuous (d y) := by
    rw [funext (hd y)]
    exact continuous_const.mul (continuous_integral (G := fun y' z => |H y z - H y' z|)
      ((hH.comp (continuous_const.prodMk continuous_snd)).sub hH).abs)
  simp only [← hd]
  refine fun M hM => ⟨fun y hy => ?_, fun y hy hs y' hy' h5 => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]
    refine (hKm y hy).trans (integral_mono_ae (hHi y) (integrable_penalty hM (hdc y).measurable) ?_)
    filter_upwards [hZ] with z hz
    have hy' := hKZ hy
    by_cases h5 : e y = e z
    · rw [penalty_eq_one hM (by simp [hd, h3 hy' hz h5]), h1 y hy' z h5]
      exact (hκ z).2
    · rw [penalty_eq_zero hM, h0 y hy' z h5]
      rw [hd, h4 hy' hz h5, mul_add]
      linarith [mul_le_mul_of_nonneg_left (hKm y hy) hc.le, mul_nonneg hc.le (hf0 hz)]
  · by_contra h6
    rw [hd, h4 hy hy' h6, mul_add] at h5
    have h7 : c * f y < c * δ := by linarith [mul_nonneg hc.le (hf0 hy')]
    refine ((hs.trans (score_le hM (hdc y).measurable)).trans (ENNReal.toReal_mono
      (measure_ne_top _ _) (measure_mono_ae ?_))).not_gt hνδ
    filter_upwards [hZ] with z hz (h8 : d y z < 1 / 4)
    refine lt_of_mul_lt_mul_left (a := c) ?_ hc.le
    by_cases h9 : e y = e z
    · exact h7.trans_eq' (by simp only [f, h3 hy hz h9])
    · rw [hd, h4 hy hz h9, mul_add] at h8
      linarith [mul_nonneg hc.le (hf0 hy)]

end BareCurves.Sheets
