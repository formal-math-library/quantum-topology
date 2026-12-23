/-
Density points are carried to density points by local diffeomorphisms.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Images of density points

A map with continuous derivative that is invertible at `x` carries a set of density one at `x` to
a set that meets every set of density one at the image of `x` in positive measure: balls about the
image come from comparable balls about `x`, and the map multiplies measures by a bounded factor.

## Main results

* `MeasureTheory.measure_inter_image_pos_of_density_one`
-/

open Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Density points under a local diffeomorphism.** If `A` has density one at `x` and `B` at
`F x`, for `F` continuously differentiable with invertible derivative at `x`, then `B` meets the
image of `A` near `x` in positive measure. -/
theorem measure_inter_image_pos_of_density_one {F : E → E} {x : E} {L : E ≃L[ℝ] E}
    (hF : ContDiffAt ℝ 1 F x) (hL : HasFDerivAt F (L : E →L[ℝ] E) x) {A B U : Set E}
    (hU : U ∈ 𝓝 x) (hA : MeasurableSet A)
    (hdA : Tendsto (fun r => μ (A ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 1))
    (hdB : Tendsto (fun r => μ (B ∩ closedBall (F x) r) / μ (closedBall (F x) r))
      (𝓝[>] 0) (𝓝 1)) :
    0 < μ (B ∩ F '' (A ∩ U)) := by
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  let e := hF.toOpenPartialHomeomorph F hL one_ne_zero
  have hx : x ∈ e.source := hF.mem_toOpenPartialHomeomorph_source hL one_ne_zero
  have hy : F x ∈ e.target := hF.image_mem_toOpenPartialHomeomorph_target hL one_ne_zero
  have hsymm : e.symm (F x) = x := e.left_inv hx
  -- `F` multiplies measures near `x` by at most `m`
  set m : ℝ≥0 := Real.toNNReal |(L : E →L[ℝ] E).det| + 1
  have hm : ENNReal.ofReal |(L : E →L[ℝ] E).det| < m := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe]
    exact lt_add_one _
  obtain ⟨δ, hδ, hδpos⟩ := ((addHaar_image_le_mul_of_det_lt μ (L : E →L[ℝ] E) hm).and
    self_mem_nhdsWithin).exists
  obtain ⟨s, hs, happrox⟩ := (hF.hasStrictFDerivAt' hL one_ne_zero).approximates_deriv_on_nhds
    (c := δ) (Or.inr hδpos)
  -- the inverse is Lipschitz at `F x`
  have hd : HasFDerivAt e.symm (L.symm : E →L[ℝ] E) (F x) :=
    e.hasFDerivAt_symm hy (by rwa [hsymm])
  obtain ⟨K, hK, hKb⟩ := hd.isBigO_sub.exists_pos
  set d := Module.finrank ℝ E
  -- the density of `B` at `F x` is dominated by the density of the complement of `A` at `x`
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ s ∩ U ∧
      closedBall (F x) (r / K) ⊆ e.target ∩
        {y | ‖e.symm y - e.symm (F x)‖ ≤ K * ‖y - F x‖} := by
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hs hU)
    obtain ⟨ρ', hρ', hρt⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (e.open_target.mem_nhds hy) hKb.bound)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ (mul_pos hρ' hK))] with r hr
    exact ⟨(closedBall_subset_closedBall (hr.2.le.trans (min_le_left _ _))).trans hρs,
      (closedBall_subset_closedBall ((div_le_iff₀ hK).2 (hr.2.le.trans (min_le_right _ _)))).trans
        hρt⟩
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (B ∩ closedBall (F x) (r / K)) / μ (closedBall (F x) (r / K)) ≤
        m * ENNReal.ofReal (K ^ d) *
          (1 - μ (A ∩ closedBall x r) / μ (closedBall x r)) := by
    filter_upwards [hnear, self_mem_nhdsWithin] with r ⟨hr, hrK⟩ (hr0 : 0 < r)
    have hsub : B ∩ closedBall (F x) (r / K) ⊆
        B ∩ F '' (A ∩ U) ∪ F '' (closedBall x r \ A) := by
      rintro y ⟨hyB, hyK⟩
      obtain ⟨hyt, hyb⟩ := hrK hyK
      have hxy : e.symm y ∈ closedBall x r := by
        rw [mem_closedBall_iff_norm] at hyK ⊢
        rw [← hsymm]
        refine hyb.trans ?_
        rw [le_div_iff₀ hK] at hyK
        linarith
      have hFy : F (e.symm y) = y := e.right_inv hyt
      by_cases hyA : e.symm y ∈ A
      · exact Or.inl ⟨hyB, _, ⟨hyA, (hr hxy).2⟩, hFy⟩
      · exact Or.inr ⟨_, ⟨hxy, hyA⟩, hFy⟩
    have h1 : μ (B ∩ closedBall (F x) (r / K)) ≤ m * μ (closedBall x r \ A) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hzero, zero_add]
      exact hδ _ _ (happrox.mono_set (sdiff_subset.trans (hr.trans inter_subset_left)))
    have hball : μ (closedBall x r) ≠ 0 := (measure_closedBall_pos μ x hr0).ne'
    have hfin : μ (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have h2 : μ (closedBall x r \ A) =
        (1 - μ (A ∩ closedBall x r) / μ (closedBall x r)) * μ (closedBall x r) := by
      rw [ENNReal.sub_mul (fun _ _ => hfin), one_mul, ENNReal.div_mul_cancel hball hfin,
        inter_comm, ← measure_sdiff inter_subset_left (measurableSet_closedBall.inter hA).nullMeasurableSet
          (measure_ne_top_of_subset inter_subset_left hfin), sdiff_self_inter]
    have h3 : μ (closedBall x r) = ENNReal.ofReal (K ^ d) * μ (closedBall (F x) (r / K)) := by
      rw [Measure.addHaar_closedBall' μ x hr0.le,
        Measure.addHaar_closedBall' μ (F x) (div_pos hr0 hK).le, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ hK.ne']
    rw [ENNReal.div_le_iff ((measure_closedBall_pos μ _ (div_pos hr0 hK)).ne')
      measure_closedBall_lt_top.ne]
    refine h1.trans (le_of_eq ?_)
    rw [h2, h3]
    ring
  have hlim : Tendsto (fun r : ℝ => (m : ℝ≥0∞) * ENNReal.ofReal (K ^ d) *
      (1 - μ (A ∩ closedBall x r) / μ (closedBall x r))) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hdA
      (Or.inl ENNReal.one_ne_top))
    rw [tsub_self] at h
    simpa using ENNReal.Tendsto.const_mul h
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
  have hscale : Tendsto (fun r : ℝ => r / K) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const K).tendsto' 0 0 (zero_div K)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r hr => div_pos hr hK⟩
  exact one_ne_zero (nonpos_iff_eq_zero.1
    (le_of_tendsto_of_tendsto (hdB.comp hscale) hlim hbound))

end MeasureTheory
