/-
Slowing a flow so that an orbit starts at a chosen point.
-/
import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Slowing a flow at a point

Multiplying a field by a function that vanishes at one point only, and is one away from it, makes
that point a rest point.  The orbit just after the point then runs out of it: read in the old
time it solves an equation on the line with a rest point at zero.

## Main results

* `Sutured.EndFlow.exists_slowed`: the factor, with the new backward limit.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Sutured.EndFlow

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- A bounded smooth speed on the line that vanishes at zero only, up to one, makes the solution
through one come out of zero. -/
theorem exists_solution_from_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    (hnn : ∀ s, 0 ≤ g s) (hpos : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < g s) (hsupp : HasCompactSupport g) :
    ∃ σ : ℝ → ℝ, σ 0 = 1 ∧ (∀ t, HasDerivAt σ (g (σ t)) t) ∧ Tendsto σ atBot (𝓝 0) := by
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨Ψ, -, hΨ0, hΨadd, hΨd⟩ := exists_smoothFlow (L := Real.toNNReal C) hK
    (fun p => (hC p).trans (Real.le_coe_toNNReal C)) hg
  have hzero : ∀ t, Ψ t 0 = 0 := fun t => by
    have := ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => univ) (t₀ := 0)
      (K := K) (fun _ => hK.lipschitzOnWith) (f := fun t => Ψ t 0) (g := fun _ => 0)
      (fun t => ⟨hΨd 0 t, mem_univ _⟩)
      (fun t => ⟨by simpa [hg0] using hasDerivAt_const t (0 : ℝ), mem_univ _⟩) (hΨ0 0)
    exact congrFun this t
  set σ := fun t => Ψ t 1
  have hmono : Monotone σ := monotone_of_deriv_nonneg (fun t => (hΨd 1 t).differentiableAt)
    fun t => by rw [(hΨd 1 t).deriv]; exact hnn _
  have hne : ∀ t, σ t ≠ 0 := fun t h0 => by
    have h1 : Ψ (-t) (σ t) = 1 := by simp only [σ]; rw [← hΨadd, neg_add_cancel, hΨ0]
    rw [h0, hzero] at h1
    exact zero_ne_one h1
  have hcont : Continuous σ := continuous_iff_continuousAt.2 fun t => (hΨd 1 t).continuousAt
  have hσpos : ∀ t, 0 < σ t := fun t => by
    by_contra hle
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn
      (show (0 : ℝ) ∈ uIcc (σ t) (σ 0) from
        mem_uIcc.2 (Or.inl ⟨not_lt.1 hle, by simp [σ, hΨ0]⟩))
    exact hne s hs
  refine ⟨σ, hΨ0 1, hΨd 1, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  suffices ∃ t, σ t < ε by
    obtain ⟨t, ht⟩ := this
    filter_upwards [eventually_le_atBot t] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_pos (hσpos s)]
    exact (hmono hs).trans_lt ht
  by_contra hcon
  push Not at hcon
  have hε1 : ε ≤ 1 := (hcon 0).trans_eq (hΨ0 1)
  obtain ⟨c, hc0, hc⟩ := (isCompact_Icc (a := ε) (b := 1)).exists_forall_le'
    hg.continuous.continuousOn fun s hs => hpos s ⟨hε.trans_le hs.1, hs.2⟩
  have hslope : ∀ t ≤ (0 : ℝ), c * (0 - t) ≤ σ 0 - σ t := fun t ht => by
    refine (convex_Iic (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv hcont.continuousOn
      (fun s _ => (hΨd 1 s).differentiableAt.differentiableWithinAt) (fun s hs => ?_) t ht 0
      self_mem_Iic ht
    rw [(hΨd 1 s).deriv]
    rw [interior_Iic] at hs
    exact hc _ ⟨hcon s, (hmono hs.le).trans_eq (hΨ0 1)⟩
  have h1 := hslope (-(1 / c)) (by simp [hc0.le])
  rw [zero_sub, neg_neg, mul_one_div, div_self hc0.ne', show σ 0 = 1 from hΨ0 1] at h1
  linarith [hcon (-(1 / c))]

/-- The field can be slowed near a point off a closed set so that the point becomes a rest point
from which its old orbit runs out. -/
theorem exists_slowed (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) {x₁ : M} (hper : ∀ s, s ≠ 0 → φ s x₁ ≠ x₁) {A : Set M} (hA : IsClosed A)
    (hxA : x₁ ∉ A) :
    ∃ (ρ : M → ℝ) (K : Set M), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ ∧ IsCompact K ∧ Disjoint K A ∧
      (∀ z ∉ K, ρ z = 1) ∧ (∀ z, z ≠ x₁ → 0 < ρ z) ∧ ρ x₁ = 0 ∧
      ∀ ψ, IsFlowOf ψ (fun z => ρ z • X z) →
        Tendsto (fun t => ψ t (φ 1 x₁)) atBot (𝓝 x₁) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₁
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x₁
  set c := e x₁
  have hx₁ : x₁ ∈ e.source := mem_chart_source _ x₁
  obtain ⟨R, hR, hRsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (e.open_target.mem_nhds (e.map_source hx₁))
      ((e.continuousAt_symm (e.map_source hx₁)).preimage_mem_nhds
        (hA.isOpen_compl.mem_nhds (by rwa [e.left_inv hx₁]))))
  let χ : ContDiffBump c := ⟨R / 2, R, by linarith, by linarith⟩
  set r : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 - χ y * (1 + ‖y - c‖ ^ 2)⁻¹
  have hr : ContDiff ℝ ∞ r := contDiff_const.sub (χ.contDiff.mul
    ((contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).inv
      fun y => ne_of_gt (by positivity)))
  have hr1 : ∀ y ∉ Metric.closedBall c R, r y = 1 := fun y hy => by
    simp [r, χ.zero_of_le_dist (le_of_lt (not_le.1 hy))]
  have hr0 : ∀ y, y ≠ c → 0 < r y := fun y hy => by
    have h1 : 1 < 1 + ‖y - c‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hy)
      linarith [pow_pos this 2]
    have h2 : (1 + ‖y - c‖ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have h3 : χ y * (1 + ‖y - c‖ ^ 2)⁻¹ ≤ (1 + ‖y - c‖ ^ 2)⁻¹ :=
      mul_le_of_le_one_left (by positivity) χ.le_one
    simp only [r]
    linarith
  have hrc : r c = 0 := by
    simp [r, χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)]
  classical
  set ρ : M → ℝ := fun z => if z ∈ e.source then r (e z) else 1
  set K : Set M := e.symm '' Metric.closedBall c R
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono fun y hy => (hRsub hy).1)
  have hρ1 : ∀ z ∉ K, ρ z = 1 := fun z hz => by
    by_cases hzs : z ∈ e.source
    · simp only [ρ, if_pos hzs]
      exact hr1 _ fun h => hz ⟨e z, h, e.left_inv hzs⟩
    · exact if_neg hzs
  have hρs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ := fun z => by
    by_cases hzs : z ∈ e.source
    · refine ((hr.contMDiff.contMDiffAt).comp z
        (contMDiffAt_of_mem_maximalAtlas he hzs)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hzs] with w hw
      exact if_pos hw
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun ⟨y, hy, hyz⟩ =>
        hzs (hyz ▸ e.map_target (hRsub hy).1)] with w hw
      exact hρ1 w hw
  have hρ0 : ∀ z, z ≠ x₁ → 0 < ρ z := fun z hz => by
    by_cases hzs : z ∈ e.source
    · simp only [ρ, if_pos hzs]
      exact hr0 _ fun h => hz (e.injOn hzs hx₁ h)
    · simp [ρ, if_neg hzs]
  have hρx : ρ x₁ = 0 := by simp [ρ, if_pos hx₁, hrc, c]
  refine ⟨ρ, K, hρs, hK, disjoint_left.2 fun z hz hzA => ?_, hρ1, hρ0, hρx, fun ψ hψ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hz
    exact (hRsub hy).2 hzA
  -- the old time as a function of the new one
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun s => φ s x₁ :=
    hφ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hnn : ∀ z, 0 ≤ ρ z := fun z => by
    by_cases hz : z = x₁
    · rw [hz, hρx]
    · exact (hρ0 z hz).le
  obtain ⟨σ, hσ0, hσd, hσ⟩ := exists_solution_from_zero (g := fun s => b s * ρ (φ s x₁))
    (b.contDiff.mul (hρs.comp hline).contDiff) (by simp [hφ.map_zero, hρx])
    (fun s => mul_nonneg b.nonneg (hnn _))
    (fun s hs => by
      rw [b.one_of_mem_closedBall (show s ∈ Metric.closedBall (0 : ℝ) 2 by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2]),
        one_mul]
      exact hρ0 _ (hper s hs.1.ne'))
    (b.hasCompactSupport.mul_right)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
    ((hσd 0).continuousAt.preimage_mem_nhds (Iio_mem_nhds (show σ 0 < 2 by rw [hσ0]; norm_num)))
  have hmono : Monotone σ := monotone_of_deriv_nonneg (fun t => (hσd t).differentiableAt)
    fun t => by rw [(hσd t).deriv]; exact mul_nonneg b.nonneg (hnn _)
  have hσpos : ∀ t, 0 ≤ σ t := fun t =>
    le_of_tendsto hσ ((eventually_le_atBot t).mono fun s hs => hmono hs)
  have hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, ρ x • X x⟩ : TangentBundle (𝓡 n) M) := hρs.smul_section hX
  have hlim : Tendsto (fun t => φ (σ t) x₁) atBot (𝓝 x₁) := by
    simpa [hφ.map_zero, Function.comp_def] using (hline.continuous.tendsto 0).comp hσ
  refine hlim.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  refine (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 n)
    (γ := fun s => φ (σ s) x₁) (γ' := fun s => ψ s (φ 1 x₁)) (a := t - 1) (b := ε)
    ⟨by linarith, hε⟩ (hY.of_le (by simp)) (fun s hs => ?_)
    ((hψ.isIntegralCurve (φ 1 x₁)).isMIntegralCurveOn _) (by simp [hσ0, hψ.map_zero]))
    ⟨by linarith, by linarith⟩
  have hs2 : σ s ≤ 2 := by
    rcases le_total s 0 with h | h
    · linarith [hmono h, hσ0.le]
    · exact le_of_lt (hεsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h]
                                exact hs.2))
  have hb : b (σ s) = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (hσpos s)]; exact hs2)
  have h1 := (hφ.isIntegralCurve x₁ (σ s)).comp s (hσd s).hasFDerivAt.hasMFDerivAt
  refine (h1.congr_mfderiv ?_).hasMFDerivWithinAt
  refine ContinuousLinearMap.ext_ring ?_
  show ((1 : ℝ) • (b (σ s) * ρ (φ (σ s) x₁))) • X (φ (σ s) x₁) =
    (1 : ℝ) • (ρ (φ (σ s) x₁) • X (φ (σ s) x₁))
  rw [hb, one_mul, one_smul, one_smul]

end Sutured.EndFlow
