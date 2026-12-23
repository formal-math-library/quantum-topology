/-
A continuous surface curve is smooth across an isolated point of its source.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveLimit
import Canon.Lemmas.FloerAnalysis.REG.Removal.Extension

/-!
# Removable points

A map of a disc to a surface that is continuous at the centre, smooth off it and follows there a
path of positive structures along a holomorphic strip coordinate is smooth at the centre and
follows the path there: in a chart the removal theorem for solutions on the strip applies, the
coefficients being extended to a family on the plane.  On the edge regularity in a half plane
needs nothing at single points.

## Main results

* `BorderedFloer.CurveBootstrap.contMDiffAt_of_continuousAt`.
-/

open Set Metric Filter FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {P : EndomorphismPath 𝓘(ℝ, ℂ) S} {U : ℂ → S} {W : ℂ → ℂ} {z₀ : ℂ}
  {r : ℝ}

/-- **Removable points.**  See the description of the file. -/
theorem contMDiffAt_of_continuousAt (hac : IsAlmostComplexPath 𝓘(ℝ, ℂ) P)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), 0 ≤ area v (P t a v)) (hr : 0 < r)
    (hW : DifferentiableOn ℂ W (ball z₀ r))
    (hW01 : ∀ z ∈ ball z₀ r, (W z).re ∈ Icc (0 : ℝ) 1)
    (hc : ContinuousAt U z₀) (hU : ∀ z ∈ ball z₀ r, z ≠ z₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z)
    (heq : ∀ z ∈ ball z₀ r, z ≠ z₀ → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
      P (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z₀ ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z₀ Complex.I =
      P (W z₀).re (U z₀) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z₀ (1 : ℂ)) := by
  set p := U z₀ with hp
  obtain ⟨L, φ, R, hR, hφ, hsrc, hφv, -, hsub, hdet⟩ :=
    exists_orientedChart (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p)
      (mem_chart_source ℂ p)
  have hps : p ∈ φ.source := hsrc ▸ mem_chart_source ℂ p
  have hp0 : φ p = 0 := by simp [hφv]
  -- a small square about the point stays in the chart
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds
    ((φ.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := R / 2))).mem_nhds
      ⟨hps, show φ p ∈ ball (0 : ℂ) (R / 2) by rw [hp0]; exact mem_ball_self (half_pos hR)⟩))
  obtain ⟨ε, hε, hεδ, hεr⟩ : ∃ ε > 0, 12 * ε ≤ δ ∧ 12 * ε ≤ r :=
    ⟨min δ r / 12, by positivity, by linarith [min_le_left δ r], by linarith [min_le_right δ r]⟩
  obtain ⟨Γ, hΓ⟩ := exists_scaling (b := (ε : ℂ) * Complex.I)
    (mul_ne_zero (by exact_mod_cast hε.ne') Complex.I_ne_zero)
  set a : ℂ := z₀ - (ε / 2 : ℝ) * Complex.I with ha
  set ψ : ℝ × ℝ → ℂ := fun q => a + Γ q with hψ
  set q₀ : ℝ × ℝ := (1 / 2, 0) with hq₀
  have hψ₀ : ψ q₀ = z₀ := by
    apply Complex.ext <;> simp [hψ, ha, hΓ, hq₀]
    ring
  have hψball : MapsTo ψ (Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6) (closedBall z₀ (8 * ε)) := fun q hq => by
    have h1 : |(ψ q - z₀).re| ≤ ε * 6 := by
      rw [show (ψ q - z₀).re = -(ε * q.2) by simp [hψ, ha, hΓ], abs_neg, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (abs_le.2 hq.2) hε.le
    have h2 : |(ψ q - z₀).im| ≤ ε := by
      rw [show (ψ q - z₀).im = ε * (q.1 - 1 / 2) by simp [hψ, ha, hΓ]; ring, abs_mul,
        abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    rw [mem_closedBall, dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hball : closedBall z₀ (8 * ε) ⊆ ball z₀ r := closedBall_subset_ball (by linarith)
  set D : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1 with hD
  have hDR : ∀ q ∈ D, q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6 := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hq₀D : q₀ ∈ D := by simp [hq₀, hD]; norm_num
  set σ : ℝ × ℝ → ℝ := fun q => (W (ψ q)).re with hσ
  have hσ01 : MapsTo σ (Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6) (Icc 0 1) := fun q hq =>
    hW01 _ (hball (hψball hq))
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (10 * ε)).exists_bound_of_continuousOn
    (hW.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hσb : HasUniformDerivBounds ⊤ (fun _ : Unit => σ) (Icc (0 : ℝ) 1 ×ˢ Icc (-6 : ℝ) 6) :=
    hasUniformDerivBounds_re_comp (W := fun _ : Unit => W) (c := z₀) (r := 8 * ε) (ρ := ε)
      (M := M) (by positivity) hε (fun _ => hW.mono (ball_subset_ball (by linarith)))
      (fun _ z hz => hM z (closedBall_subset_closedBall (by linarith) hz)) Γ a
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) hψball
  set A : Unit → (ℝ × ℝ) × ℂ → ℂ →L[ℝ] ℂ := fun _ => chartAlong φ P σ with hA
  have hAb : HasUniformDerivBounds ⊤ A (box 6 R) := by
    have h := hasUniformDerivBounds_chartAlong (κ := Unit) (ι := Unit) (P := fun _ => P)
      continuous_const (fun _ => hac) hφ hR hsub (by norm_num : (0 : ℝ) < 6) hσb (fun _ => hσ01)
      id
    exact h
  obtain ⟨A', N, -, hfam, -, -, hagree⟩ := exists_planarFamily hR hAb
    (fun _ q hq w => chartAlong_sq hac hφ (hsub hq.2) (hσ01 hq.1) w)
    (fun _ q hq w => chartAlong_pos hφ (hsub hq.2) (hdet _ hq.2) (hpos _ (hσ01 hq.1) _) w)
  let J' : Unit → ℝ × ℝ → ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
    fun i z x => A' i (z, x)
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add Γ.contDiff
  have hψd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ψ q := fun q =>
    hψs.contMDiff.mdifferentiableAt (by simp)
  have hval : ∀ q ∈ D, U (ψ q) ∈ φ.source ∧ ‖φ (U (ψ q))‖ < R / 2 := fun q hq => by
    obtain ⟨h1, h2⟩ := hδV (lt_of_le_of_lt (mem_closedBall.1 (hψball (hDR q hq))) (by linarith))
    exact ⟨h1, mem_ball_zero_iff.1 h2⟩
  have hne : ∀ q, q ≠ q₀ → ψ q ≠ z₀ := fun q hq h =>
    hq (Γ.injective (add_left_cancel (h.trans hψ₀.symm)))
  have hUq : ∀ q ∈ D \ {q₀}, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U (ψ q) := fun q hq =>
    hU _ (hball (hψball (hDR q hq.1))) (hne q hq.2)
  set f : ℝ × ℝ → ℂ := φ ∘ U ∘ ψ with hf
  -- the solution off the point
  have hcoeff : ∀ q ∈ D, ∀ y : ℂ, ‖y‖ ≤ R / 2 →
      chartCoeff (chartAt ℂ (0 : ℂ)) (J' ()) (q, y) = chartAlong φ P σ (q, y) := fun q hq y hy => by
    have he := hagree () q ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩ y
      (mem_closedBall_zero_iff.2 hy)
    simp [chartCoeff, chartAt_self_eq, J', A] at he ⊢
    exact he
  have hplane : ∀ q ∈ D \ {q₀}, fderiv ℝ f q (1, 0) +
      chartAlong φ P σ (q, f q) (fderiv ℝ f q (0, 1)) = 0 := fun q hq =>
    planar_equation hac hφ (((hUq q hq).mdifferentiableAt (by simp)).comp q (hψd q))
      (hval q hq.1).1 (hσ01 (hDR q hq.1)) (by
        obtain ⟨e1, e2⟩ := mfderiv_comp_coordinate (a := a) hΓ
          ((hUq q hq).mdifferentiableAt (by simp))
        refine e2.trans (((equation_iff_coordinate (J := P (σ q) (U (ψ q)))
          (fun v => hac.1 _ (hσ01 (hDR q hq.1)) _ v) hε.ne').2
          (heq _ (hball (hψball (hDR q hq.1))) (hne q hq.2))).trans ?_)
        exact congrArg _ e1.symm)
  have hDo : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hfq : ∀ q ∈ D \ {q₀}, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ f q := fun q hq =>
    (contMDiffAt_of_mem_maximalAtlas hφ (hval q hq.1).1).comp q
      ((hUq q hq).comp q hψs.contMDiff.contMDiffAt)
  have hsol : IsStripSolution {z : ℂ | z.im = 0} ∅ (J' ()) (D \ {q₀}) f :=
    { isOpen := hDo.sdiff isClosed_singleton
      contMDiffOn := fun q hq => (hfq q hq.1).contMDiffWithinAt
      equation := fun q hq => by
        have h := hplane q hq.1
        rw [← hcoeff q hq.1.1 (f q) (hval q hq.1.1).2.le] at h
        rw [mfderiv_eq_fderiv]
        simpa [chartCoeff, chartAt_self_eq, J'] using! h
      edge_zero := fun t ht => absurd ht.1.1.1 (lt_irrefl 0)
      edge_one := fun t ht => absurd ht.1.1.2 (lt_irrefl 1) }
  have hfc : ContinuousAt f q₀ := by
    refine ContinuousAt.comp (g := φ) ?_ (hc.comp_of_eq hψs.continuous.continuousAt hψ₀)
    rw [Function.comp_apply, hψ₀]
    exact φ.continuousAt hps
  have hf₀ : f q₀ = 0 := by simp only [hf, Function.comp_apply, hψ₀]; exact hp0
  obtain ⟨hsm, heq₀⟩ := hsol.contDiffAt_update_interior (J := J') hfam hDo hq₀D
    (by simp [hq₀]; norm_num) (hfc.tendsto.mono_left nhdsWithin_le_nhds)
    (IsManifold.chart_mem_maximalAtlas (0 : ℂ)) (by simp [chartAt_self_eq])
  rw [Function.update_eq_self, show ⇑(chartAt ℂ (0 : ℂ)) ∘ f = f by ext; simp [chartAt_self_eq],
    show (chartAt ℂ (0 : ℂ)) (f q₀) = f q₀ by simp [chartAt_self_eq],
    hcoeff q₀ hq₀D (f q₀) (hval q₀ hq₀D).2.le] at heq₀
  rw [Function.update_eq_self, show ⇑(chartAt ℂ (0 : ℂ)) ∘ f = f by ext; simp [chartAt_self_eq]]
    at hsm
  -- back to the coordinate of the source
  set Θ : ℂ → ℝ × ℝ := fun z => Γ.symm (z - a) with hΘ
  have hψΘ : ∀ z, ψ (Θ z) = z := fun z => by simp [hψ, hΘ]
  have hΘ₀ : Θ z₀ = q₀ := by rw [← hψ₀]; simp [hΘ, hψ]
  have hUs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z₀ := by
    have h1 : ContDiffAt ℝ ∞ (f ∘ Θ) z₀ := (hΘ₀ ▸ hsm).comp z₀
      (Γ.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ.symm ∘ (f ∘ Θ)) z₀ := by
      refine ContMDiffAt.comp z₀ ?_ h1.contMDiffAt
      refine (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds ?_)
      rw [Function.comp_apply, hΘ₀, hf₀]
      exact hsub (mem_closedBall_self hR.le)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    simp only [Function.comp_apply, hf, hψΘ]
    exact (φ.left_inv (hδV hz).1).symm
  refine ⟨hUs, ?_⟩
  rw [hp, ← hψ₀]
  have hUd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (ψ q₀) :=
    hψ₀ ▸ hUs.mdifferentiableAt (by simp)
  obtain ⟨e1, e2⟩ := mfderiv_comp_coordinate (a := a) hΓ hUd
  refine (equation_iff_coordinate (J := P (σ q₀) (U (ψ q₀)))
    (fun v => hac.1 _ (hσ01 (hDR q₀ hq₀D)) _ v) hε.ne').1 ?_
  exact e2.symm.trans ((surface_equation hac hφ (hUd.comp q₀ (hψd q₀)) (hval q₀ hq₀D).1
    (hσ01 (hDR q₀ hq₀D)) heq₀).trans (congrArg _ e1))

end BorderedFloer.CurveBootstrap
