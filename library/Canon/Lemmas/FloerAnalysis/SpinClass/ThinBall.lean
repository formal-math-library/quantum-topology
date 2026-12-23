/-
A chart ball about a segment inside any neighbourhood of it.
-/
import Canon.Lemmas.EulerStructure.BallChange
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Manifold.ChartLinearChange
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Thin balls about segments

Let a chart read a set as the segment from `0` to `2 • n` and let `O` be an open set that holds
it.  In the chart an ellipsoid about `n`, long along `n` and thin across it, holds the segment and
lies in `O`; affinely moved to a round ball it is a ball of a chart.

## Main results

* `FloerAnalysis.SpinClass.exists_thin_chartBall`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Metric HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis.SpinClass

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **A thin ball.**  An open set that holds the preimage of a segment in a chart holds a chart
ball with this preimage in a connected open part of it. -/
theorem exists_thin_chartBall {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold (𝓡 3) ∞ M] {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {n : E3} (hn : n ≠ 0)
    (hseg : segment ℝ 0 ((2 : ℝ) • n) ⊆ ψ.target) {O : Set M} (hO : IsOpen O)
    (hsO : ψ.symm '' segment ℝ 0 ((2 : ℝ) • n) ⊆ O) :
    ∃ C N : Set M, IsChartBall C ∧ C ⊆ O ∧ IsOpen N ∧ IsPreconnected N ∧ N ⊆ C ∧
      ψ.symm '' segment ℝ 0 ((2 : ℝ) • n) ⊆ N := by
  set r := ‖n‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hn
  set K := segment ℝ 0 ((2 : ℝ) • n) with hK
  have hKc : IsCompact K := by
    rw [hK, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨d, hd, hdsub⟩ := hKc.exists_cthickening_subset_open
    (ψ.isOpen_inter_preimage_symm hO) fun y hy => ⟨hseg hy, hsO ⟨y, hy, rfl⟩⟩
  set ε := d / r with hε
  have hε0 : 0 < ε := div_pos hd hr0
  -- the part along `n` and the squeezed part across it
  let P : E3 →L[ℝ] E3 := ((r ^ 2)⁻¹ • innerSL ℝ n).smulRight n
  have hPa : ∀ z, P z = ((r ^ 2)⁻¹ * ⟪n, z⟫_ℝ) • n := fun z => by simp [P]
  have hPn : P n = n := by
    rw [hPa, real_inner_self_eq_norm_sq, ← hr, inv_mul_cancel₀ (pow_ne_zero 2 hr0.ne'), one_smul]
  let T : E3 →L[ℝ] E3 := P + ε • ContinuousLinearMap.id ℝ E3
  have hTa : ∀ z, T z = P z + ε • z := fun z => rfl
  have hTinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun z hz => ?_
    have h1 : z = -(ε⁻¹ * ((r ^ 2)⁻¹ * ⟪n, z⟫_ℝ)) • n := by
      rw [hTa, hPa, add_comm, add_eq_zero_iff_eq_neg] at hz
      have h2 := congrArg (fun y => ε⁻¹ • y) hz
      simpa [smul_smul, hε0.ne', neg_smul] using h2
    set c := -(ε⁻¹ * ((r ^ 2)⁻¹ * ⟪n, z⟫_ℝ))
    rw [h1, map_smul, hTa, hPn] at hz
    have h2 : (c * (1 + ε)) • n = 0 := by rw [← hz, ← smul_smul, add_smul, one_smul]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [h1, (mul_eq_zero.1 h3).resolve_right (by linarith), zero_smul]
    · exact absurd h3 hn
  let T' : E3 ≃L[ℝ] E3 :=
    (LinearEquiv.ofBijective T.toLinearMap
      ⟨hTinj, LinearMap.injective_iff_surjective.1 hTinj⟩).toContinuousLinearEquiv
  have hT' : ∀ z, T' z = T z := fun z => rfl
  -- the new chart
  set φ : E3 ≃ₜ E3 := (Homeomorph.addRight (-n)).trans T'.symm.toHomeomorph
  have hφ : ∀ y, φ y = T'.symm (y + -n) := fun y => rfl
  have hφs : ∀ z, φ.symm z = T' z + n := fun z => by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, add_neg_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  set e := ψ.trans φ.toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn
      (((T'.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hψ)).mono fun q hq => hq.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
        (((T'.contDiff.add contDiff_const).contMDiff.contMDiffOn).congr fun z _ => hφs z)
        fun z hz => hz.2)
  have hes : ∀ z, e.symm z = ψ.symm (T' z + n) := fun z => by
    show ψ.symm (φ.symm z) = _
    rw [hφs]
  have hthin : ∀ z ∈ closedBall (0 : E3) r, T' z + n ∈ ψ.target ∧ ψ.symm (T' z + n) ∈ O := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine hdsub ?_
    set c := (r ^ 2)⁻¹ * ⟪n, z⟫_ℝ
    have hc : |c| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹), ← div_eq_inv_mul,
        div_le_one (by positivity)]
      calc |⟪n, z⟫_ℝ| ≤ ‖n‖ * ‖z‖ := abs_real_inner_le_norm n z
        _ ≤ r * r := mul_le_mul_of_nonneg_left hz hr0.le
        _ = r ^ 2 := (pow_two r).symm
    refine mem_cthickening_of_dist_le _ ((c + 1) • n) d K ?_ ?_
    · rw [hK, segment_eq_image']
      refine ⟨(c + 1) / 2, ⟨by linarith [(abs_le.1 hc).1], by linarith [(abs_le.1 hc).2]⟩, ?_⟩
      simp only [sub_zero, zero_add, smul_smul]
      congr 1
      ring
    · rw [dist_eq_norm, hT', hTa, hPa, add_smul, one_smul]
      have : c • n + ε • z + n - (c • n + n) = ε • z := by abel
      rw [this, norm_smul, Real.norm_of_nonneg hε0.le, hε, div_mul_eq_mul_div,
        div_le_iff₀ hr0]
      exact mul_le_mul_of_nonneg_left hz hd.le
  have htgt : closedBall (0 : E3) r ⊆ e.target := fun z hz => by
    refine ⟨trivial, ?_⟩
    show φ.symm z ∈ ψ.target
    rw [hφs]
    exact (hthin z hz).1
  refine ⟨e.symm '' closedBall 0 r, e.symm '' ball 0 r, ⟨e, he, 0, r, hr0, htgt, rfl⟩, ?_,
    e.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans htgt),
    (convex_ball (0 : E3) r).isPreconnected.image _
      (e.continuousOn_symm.mono (ball_subset_closedBall.trans htgt)),
    image_mono ball_subset_closedBall, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hes]
    exact (hthin z hz).2
  · rintro _ ⟨y, hy, rfl⟩
    rw [hK, segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    refine ⟨((2 * θ - 1) / (1 + ε)) • n, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, ← hr]
      refine (mul_lt_iff_lt_one_left hr0).2 ?_
      rw [abs_div, abs_of_pos (show 0 < 1 + ε by linarith), div_lt_one (by linarith)]
      exact lt_of_le_of_lt (b := 1) (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        (by linarith)
    · rw [hes, map_smul, hT', hTa, hPn]
      congr 1
      simp only [sub_zero, zero_add]
      match_scalars
      field_simp
      ring

end FloerAnalysis.SpinClass
