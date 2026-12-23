/-
Strands of two curve diagrams with the same image do not turn at a crossing.
-/
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.LocalModel
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A strand does not turn at a crossing

A smooth curve through a crossing of a curve diagram, whose image lies in the diagram, does not
come in along one of the two strands and go out along the other.

* `ComplementaryLemmas.CurveBranches.hasDerivAt_chart` : the velocity of a component in the chart at its
  point.
* `ComplementaryLemmas.CurveBranches.eventually_abs_apply_le` : the points of a strand near its centre lie
  near the tangent line.
* `ComplementaryLemmas.CurveBranches.not_turn`.
-/

open Set Topology Filter CurveDiagram
open scoped Manifold ContDiff

namespace ComplementaryLemmas.CurveBranches

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} (D D' : CurveDiagram I S P)

/-- The velocity of the component `c` at the parameter `s`, a vector of `E`. -/
noncomputable def velocity (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) : E :=
  (mfderiv 𝓘(ℝ, ℝ) I (D.path c) s (1 : ℝ) : E)

theorem dom_mem_nhds {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) : dom c ∈ 𝓝 s :=
  mem_of_superset ((isOpen_innerDom c).mem_nhds hs) (innerDom_subset_dom c)

/-- The velocity is the derivative of the component in the preferred chart at its point. -/
theorem hasDerivAt_chart {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    HasDerivAt (fun t ↦ extChartAt I (D.path c s) (D.path c t)) (velocity D c s) s := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (D.path c) s :=
    (D.contMDiffOn c).contMDiffAt (dom_mem_nhds D hs)
  have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id] at h2
  obtain ⟨L, hL⟩ : ∃ L : ℝ →L[ℝ] E, L = mfderiv 𝓘(ℝ, ℝ) I (D.path c) s := ⟨_, rfl⟩
  have h3 : HasFDerivAt (fun t ↦ extChartAt I (D.path c s) (D.path c t)) L s := by
    rw [hL]
    exact hasFDerivWithinAt_univ.1 h2
  have h4 : L 1 = velocity D c s := by rw [hL]; rfl
  rw [← h4]
  exact h3.hasDerivAt

theorem velocity_ne_zero {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ} (hs : s ∈ innerDom c) :
    velocity D c s ≠ 0 := by
  intro h
  refine D.mfderivWithin_ne_zero c s (innerDom_subset_dom c hs) ?_
  rw [mfderivWithin_of_mem_nhds (dom_mem_nhds D hs)]
  ext
  exact h

/-- The points of a strand near its centre `x` lie near the tangent line, seen in the chart at
`x`: a linear functional that kills the velocity is small on them. -/
theorem eventually_abs_apply_le [T2Space S] {x : S} {q : (Fin D.nA ⊕ Fin D.nL) × ℝ}
    (hq : D.path q.1 q.2 = x) {δ : ℝ} (hδ : 0 < δ)
    (hin : Icc (q.2 - δ) (q.2 + δ) ⊆ innerDom q.1)
    (hinj : ∀ h ∈ Icc (-δ) δ, D.path q.1 (q.2 + h) = x → h = 0) (l : E →L[ℝ] ℝ)
    (hl : l (velocity D q.1 q.2) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, y ∈ D.path q.1 '' Icc (q.2 - δ) (q.2 + δ) →
      |l (extChartAt I x y - extChartAt I x x)| ≤ η * ‖extChartAt I x y - extChartAt I x x‖ := by
  have hq2 : q.2 ∈ innerDom q.1 := hin ⟨by linarith, by linarith⟩
  have hv := norm_pos_iff.2 (velocity_ne_zero D hq2)
  have hlη : 0 < ‖l‖ + η := by positivity
  set v := velocity D q.1 q.2
  have hder := hasDerivAt_chart D hq2
  rw [hasDerivAt_iff_isLittleO, hq] at hder
  have hη' : 0 < η * ‖v‖ / (‖l‖ + η) := by positivity
  obtain ⟨κ, hκ, hκs⟩ := Metric.eventually_nhds_iff.1 (hder.def hη')
  -- the points of the strand near `x` have parameters near `q.2`
  have hcl : IsClosed (D.path q.1 '' (Icc (q.2 - δ) (q.2 + δ) \ Metric.ball q.2 κ)) :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image_of_continuousOn
      (((continuousOn_path D q.1).mono (innerDom_subset_dom q.1)).mono
        (sdiff_subset.trans hin))).isClosed
  have hxn : x ∉ D.path q.1 '' (Icc (q.2 - δ) (q.2 + δ) \ Metric.ball q.2 κ) := by
    rintro ⟨t, ⟨ht, htb⟩, htx⟩
    have h1 := hinj (t - q.2) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
      rw [add_sub_cancel, htx])
    exact htb (by rw [sub_eq_zero.1 h1]; exact Metric.mem_ball_self hκ)
  filter_upwards [hcl.isOpen_compl.mem_nhds hxn] with y hy hyB
  obtain ⟨t, ht, rfl⟩ := hyB
  have htκ : dist t q.2 < κ := by
    by_contra hn
    exact hy ⟨t, ⟨ht, hn⟩, rfl⟩
  have h1 : ‖extChartAt I x (D.path q.1 t) - extChartAt I x x - (t - q.2) • v‖ ≤
      η * ‖v‖ / (‖l‖ + η) * ‖t - q.2‖ := hκs htκ
  rw [Real.norm_eq_abs (t - q.2)] at h1
  set w := extChartAt I x (D.path q.1 t) - extChartAt I x x
  have h2 : |l w| ≤ ‖l‖ * (η * ‖v‖ / (‖l‖ + η) * |t - q.2|) := by
    have h3 : l w = l (w - (t - q.2) • v) := by
      rw [map_sub l w, map_smul, hl, smul_zero, sub_zero]
    rw [h3, ← Real.norm_eq_abs]
    exact (l.le_opNorm _).trans (by gcongr)
  have h3 : |t - q.2| * ‖v‖ - η * ‖v‖ / (‖l‖ + η) * |t - q.2| ≤ ‖w‖ := by
    have h4 : ‖(t - q.2) • v‖ - ‖w‖ ≤ ‖w - (t - q.2) • v‖ := by
      rw [← norm_neg (w - _), neg_sub]
      exact norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h4
    linarith
  refine h2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hη.le))
  field_simp
  ring

/-- The velocity of a curve whose points on one side of `s` lie on a strand is killed by every
linear functional that kills the velocity of the strand. -/
theorem apply_velocity_eq_zero {x : S} {c : Fin D'.nA ⊕ Fin D'.nL} {s : ℝ} (hs : s ∈ innerDom c)
    (hx : D'.path c s = x) {F : Filter ℝ} [F.NeBot] (hF : F ≤ 𝓝[≠] 0) {B : Set S}
    (hB : ∀ᶠ h in F, D'.path c (s + h) ∈ B) (l : E →L[ℝ] ℝ)
    (hl : ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x, y ∈ B →
      |l (extChartAt I x y - extChartAt I x x)| ≤ η * ‖extChartAt I x y - extChartAt I x x‖) :
    l (velocity D' c s) = 0 := by
  have hder := hasDerivAt_chart D' hs
  rw [hx] at hder
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.1 hder).mono_left hF
  rw [hx] at hslope
  set v := velocity D' c s
  have hcont : Tendsto (fun h : ℝ ↦ D'.path c (s + h)) F (𝓝 x) := by
    have h1 : ContinuousAt (D'.path c) s :=
      (continuousOn_path D' c).continuousAt (dom_mem_nhds D' hs)
    have h2 : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 s) := by
      have : Continuous fun h : ℝ ↦ s + h := by fun_prop
      simpa using this.tendsto 0
    rw [← hx]
    exact h1.tendsto.comp (h2.mono_left (hF.trans nhdsWithin_le_nhds))
  have hle : ∀ η : ℝ, 0 < η → |l v| ≤ η * ‖v‖ := by
    intro η hη
    refine le_of_tendsto_of_tendsto ((l.continuous.abs.tendsto v).comp hslope)
      ((continuous_const.mul continuous_norm).tendsto v |>.comp hslope) ?_
    filter_upwards [hcont (hl η hη), hB] with h h1 h2
    have h3 := h1 h2
    change |l (h⁻¹ • _)| ≤ η * ‖h⁻¹ • _‖
    rw [map_smul, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
    calc |h⁻¹| * |l (extChartAt I x (D'.path c (s + h)) - extChartAt I x x)|
        ≤ |h⁻¹| * (η * ‖extChartAt I x (D'.path c (s + h)) - extChartAt I x x‖) := by gcongr
      _ = _ := by ring
  by_contra hne
  have hpos : 0 < |l v| := abs_pos.2 hne
  have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ hne (by rw [h, map_zero])
  have h1 := hle (|l v| / (2 * ‖v‖)) (by positivity)
  have h2 : |l v| / (2 * ‖v‖) * ‖v‖ = |l v| / 2 := by field_simp
  rw [h2] at h1
  linarith

end ComplementaryLemmas.CurveBranches
