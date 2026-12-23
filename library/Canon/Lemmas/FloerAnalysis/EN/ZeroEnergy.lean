/-
A map of a connected plane domain without energy is constant.
-/
import Canon.FloerAnalysis.Energy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Maps without energy

For a continuously differentiable map of an open set of the plane the density of the energy is
continuous, so it vanishes identically when the energy is zero; then the derivative vanishes, and
the map is constant on a connected domain.

## Main results

* `FloerAnalysis.continuousOn_inner_mfderiv`: the squared length of an image vector is continuous.
* `FloerAnalysis.eq_of_energy_eq_zero`: no energy on a preconnected open set means constant.
-/

open MeasureTheory Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
  {u : ℂ → M} {Ω : Set ℂ}

/-- The squared length of the image of a fixed vector under the derivative of a continuously
differentiable map is continuous. -/
theorem continuousOn_inner_mfderiv (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 u Ω) (ξ : ℂ) :
    ContinuousOn (fun z => G.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ)) Ω := by
  have hsec : Continuous fun z : ℂ => (⟨z, ξ⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have h := (hu.continuousOn_tangentMapWithin le_rfl hΩ.uniqueMDiffOn).comp hsec.continuousOn
    (fun z hz => hz)
  intro z hz
  have hz' : ContinuousAt
      (fun z => (⟨u z, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ⟩ : TangentBundle 𝓘(ℝ, E) M)) z := by
    refine (h.continuousAt (hΩ.mem_nhds hz)).congr ?_
    filter_upwards [hΩ.mem_nhds hz] with y hy
    exact tangentMapWithin_eq_tangentMap (p := (⟨y, ξ⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ))
      (hΩ.uniqueMDiffWithinAt hy)
      (((hu y hy).contMDiffAt (hΩ.mem_nhds hy)).mdifferentiableAt one_ne_zero)
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨G.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  exact (ContinuousAt.inner_bundle (F := E) (E := fun x : M => TangentSpace 𝓘(ℝ, E) x) (b := u)
    (v := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ) (w := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ)
    hz' hz').continuousWithinAt

/-- A map without energy has no derivative. -/
theorem mfderiv_eq_zero_of_energy_eq_zero (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 u Ω) (h : energy G Ω u = 0) {z : ℂ} (hz : z ∈ Ω) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z = 0 := by
  set q : ℂ → ℂ → ℝ := fun ξ z => G.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ) with hq
  have hq0 : ∀ ξ z, 0 ≤ q ξ z := fun ξ z => by
    simp only [hq]
    generalize mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ = v
    rcases eq_or_ne v 0 with rfl | hv
    · exact (map_zero (G.inner (u z) (0 : E))).ge
    · exact (G.pos _ v hv).le
  have hc : ContinuousOn (fun z => ENNReal.ofReal (q 1 z + q Complex.I z)) Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((continuousOn_inner_mfderiv hΩ hu 1).add (continuousOn_inner_mfderiv hΩ hu Complex.I))
  have hint : ∫⁻ z in Ω, ENNReal.ofReal (q 1 z + q Complex.I z) = 0 := by
    rw [energy, mul_eq_zero] at h
    exact h.resolve_left (by simp)
  rw [lintegral_eq_zero_iff' (ContinuousOn.aemeasurable hc hΩ.measurableSet)] at hint
  have hzero := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ≥0∞)) hint hΩ hc
    continuousOn_const hz
  simp only [ENNReal.ofReal_eq_zero] at hzero
  have key : ∀ ξ, q ξ z = 0 → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z ξ = 0 := fun ξ hξ => by
    by_contra hne
    exact (G.pos (u z) _ hne).ne' hξ
  refine ContinuousLinearMap.ext fun ξ : ℂ => ?_
  have h1 := key 1 (le_antisymm (by linarith [hq0 Complex.I z]) (hq0 1 z))
  have hI := key Complex.I (le_antisymm (by linarith [hq0 1 z]) (hq0 Complex.I z))
  have hξ : ξ = ξ.re • (1 : ℂ) + ξ.im • Complex.I := by simp [Complex.real_smul]
  have hlin : ∀ L : ℂ →L[ℝ] E, L 1 = 0 → L Complex.I = 0 → L ξ = 0 := fun L h1 hI => by
    rw [hξ, map_add, map_smul, map_smul, h1, hI, smul_zero, smul_zero, add_zero]
  exact hlin (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) h1 hI

/-- A map of a preconnected open set of the plane without energy is constant. -/
theorem eq_of_energy_eq_zero [T2Space M] (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 u Ω) (h : energy G Ω u = 0) {z z₀ : ℂ} (hz : z ∈ Ω)
    (hz₀ : z₀ ∈ Ω) : u z = u z₀ := by
  have hloc : ∀ y ∈ Ω, ∀ᶠ w in 𝓝 y, u w = u y := by
    intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hΩ.mem_nhds hy)
      ((hu.continuousOn.continuousAt (hΩ.mem_nhds hy)).preimage_mem_nhds
        ((chartAt E (u y)).open_source.mem_nhds (mem_chart_source E (u y)))))
    set ψ := chartAt E (u y) with hψ
    have hd : ∀ w ∈ Metric.ball y ε, HasFDerivAt (fun w => ψ (u w)) (0 : ℂ →L[ℝ] E) w := by
      intro w hw
      have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w :=
        ((hu w (hball hw).1).contMDiffAt (hΩ.mem_nhds (hball hw).1)).mdifferentiableAt one_ne_zero
      have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (u w) :=
        mdifferentiableAt_atlas (chart_mem_atlas E (u y)) (hball hw).2
      have hcomp := hc.hasMFDerivAt.comp w
        (mfderiv_eq_zero_of_energy_eq_zero hΩ hu h (hball hw).1 ▸ hm.hasMFDerivAt)
      rw [ContinuousLinearMap.comp_zero] at hcomp
      exact hasMFDerivAt_iff_hasFDerivAt.1 hcomp
    filter_upwards [Metric.ball_mem_nhds y hε] with w hw
    refine ψ.injOn (hball hw).2 (hball (Metric.mem_ball_self hε)).2 ?_
    exact (convex_ball y ε).is_const_of_fderivWithin_eq_zero
      (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt)
      (fun a ha => by rw [fderivWithin_of_isOpen Metric.isOpen_ball ha, (hd a ha).fderiv])
      hw (Metric.mem_ball_self hε)
  have hopen : IsOpen {w ∈ Ω | u w = u z₀} := isOpen_iff_mem_nhds.2 fun w hw => by
    filter_upwards [hΩ.mem_nhds hw.1, hloc w hw.1] with y hy hy' using ⟨hy, hy'.trans hw.2⟩
  have hopen' : IsOpen {w ∈ Ω | u w ≠ u z₀} := isOpen_iff_mem_nhds.2 fun w hw => by
    filter_upwards [hΩ.mem_nhds hw.1, hloc w hw.1] with y hy hy'
    exact ⟨hy, fun he => hw.2 (hy'.symm.trans he)⟩
  exact ((hΩc.subset_left_of_subset_union hopen hopen'
    (disjoint_left.2 fun _ a b => b.2 a.2)
    (fun w hw => (em (u w = u z₀)).imp (fun e => ⟨hw, e⟩) fun e => ⟨hw, e⟩)
    ⟨z₀, hz₀, hz₀, rfl⟩) hz).2

end FloerAnalysis
