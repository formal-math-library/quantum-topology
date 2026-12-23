/-
Images of sets on which a map is flat.
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Images of sets on which a map is flat

If the increments of a map at the points of a set are small compared with the power `k` of the
distance, and the dimension of the source is at most `k` times that of the target, then the image
of the set is a null set. This is the measure-theoretic end of the proof of the Morse–Sard
theorem.
-/

open MeasureTheory Metric Set Filter Topology Module Asymptotics
open scoped ENNReal NNReal

namespace FloerAnalysis.MorseSard

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- If `g y - g x = o(‖y - x‖ ^ k)` as `y` tends to `x`, at every point `x` of `s`, and
`dim E ≤ k * dim F`, then the image of `s` under `g` is a null set, provided that the target is
not the zero space. -/
theorem addHaar_image_eq_zero_of_isLittleO (μ : Measure F) [μ.IsAddHaarMeasure] {g : E → F}
    {s : Set E} {k : ℕ} (hF : 0 < finrank ℝ F) (hk : finrank ℝ E ≤ k * finrank ℝ F)
    (hs : ∀ x ∈ s, (fun y => g y - g x) =o[𝓝 x] fun y => ‖y - x‖ ^ k) : μ (g '' s) = 0 := by
  borelize E
  set ν : Measure E := Measure.addHaar
  set m := finrank ℝ F
  set d := finrank ℝ E
  -- it is enough to treat bounded subsets
  suffices key : ∀ R : ℝ, μ (g '' (s ∩ ball 0 R)) = 0 by
    have hcover : g '' s ⊆ ⋃ n : ℕ, g '' (s ∩ ball 0 n) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨n, x, ⟨hx, by simpa using hn⟩, rfl⟩
    exact measure_mono_null hcover (measure_iUnion_null fun n => key n)
  intro R
  set S := s ∩ ball (0 : E) R
  set a := ν (ball (0 : E) 1)
  set b := μ (ball (0 : F) 1)
  have ha : a ≠ 0 := (measure_ball_pos ν 0 one_pos).ne'
  have ha' : a ≠ ∞ := measure_ball_lt_top.ne
  have hb : b ≠ ∞ := measure_ball_lt_top.ne
  have hS : ν S ≠ ∞ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have key : ∀ ε : ℝ, 0 < ε → μ (g '' S) ≤ ENNReal.ofReal (ε ^ m) * (b * a⁻¹ * (ν S + 1)) := by
    intro ε hε
    obtain ⟨t, r, htc, -, htr, hcov, hsum⟩ :=
      Besicovitch.exists_closedBall_covering_tsum_measure_le ν one_ne_zero
        (fun x => {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ ∀ y ∈ closedBall x r, dist (g y) (g x) ≤ ε * r ^ k}) S
        (by
          intro x hx δ hδ
          obtain ⟨δ₀, hδ₀, hball⟩ :=
            Metric.eventually_nhds_iff.1 (isLittleO_iff.1 (hs x hx.1) hε)
          refine ⟨min (δ₀ / 2) (min (δ / 2) 1), ⟨by positivity,
            (min_le_right _ _).trans (min_le_right _ _), fun y hy => ?_⟩, by positivity, ?_⟩
          · have hy₀ : dist y x < δ₀ :=
              ((mem_closedBall.1 hy).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₀)
            rw [dist_eq_norm]
            refine (hball hy₀).trans ?_
            rw [norm_pow, norm_norm, ← dist_eq_norm]
            gcongr
            exact hy
          · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    have := htc.to_subtype
    have hsub : g '' S ⊆ ⋃ x : t, closedBall (g x) (ε * r x ^ k) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨⟨x, hxt⟩, (htr x hxt).2.2 y hyx⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    calc ∑' x : t, μ (closedBall (g x) (ε * r x ^ k))
        ≤ ∑' x : t, ENNReal.ofReal (ε ^ m) * b * a⁻¹ * ν (closedBall (x : E) (r x)) := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          obtain ⟨h0, h1, -⟩ := htr x x.2
          rw [Measure.addHaar_closedBall μ _ (mul_nonneg hε.le (pow_nonneg h0 k)),
            Measure.addHaar_closedBall ν _ h0, mul_pow, ← pow_mul,
            ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal (ε ^ m) * ENNReal.ofReal (r x ^ (k * m)) * b
              ≤ ENNReal.ofReal (ε ^ m) * ENNReal.ofReal (r x ^ d) * b := by
                exact mul_le_mul' (mul_le_mul_right
                  (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one h0 h1 hk)) _) le_rfl
            _ = ENNReal.ofReal (ε ^ m) * b * a⁻¹ * (ENNReal.ofReal (r x ^ d) * a) := by
                rw [show ENNReal.ofReal (ε ^ m) * b * a⁻¹ * (ENNReal.ofReal (r x ^ d) * a) =
                  ENNReal.ofReal (ε ^ m) * ENNReal.ofReal (r x ^ d) * b * (a⁻¹ * a) by ring,
                  ENNReal.inv_mul_cancel ha ha', mul_one]
      _ ≤ ENNReal.ofReal (ε ^ m) * (b * a⁻¹ * (ν S + 1)) := by
          rw [ENNReal.tsum_mul_left]
          calc ENNReal.ofReal (ε ^ m) * b * a⁻¹ * ∑' x : t, ν (closedBall (x : E) (r x))
              ≤ ENNReal.ofReal (ε ^ m) * b * a⁻¹ * (ν S + 1) := by gcongr
            _ = _ := by ring
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ m) * (b * a⁻¹ * (ν S + 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ m)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun ε : ℝ => ENNReal.ofReal (ε ^ m) :=
        ENNReal.continuous_ofReal.comp (continuous_pow m)
      simpa [zero_pow hF.ne'] using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hb (ENNReal.inv_ne_top.2 ha)) (ENNReal.add_ne_top.2 ⟨hS, by simp⟩)))
  exact le_antisymm (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)) bot_le

end FloerAnalysis.MorseSard
