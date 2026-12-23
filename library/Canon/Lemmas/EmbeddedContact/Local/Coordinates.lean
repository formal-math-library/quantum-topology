/-
Holomorphic curves in a symplectisation, read in charts.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Holomorphic curves in coordinates

In charts of the surface and of the three-manifold a holomorphic curve in the symplectisation is a
holomorphic map of a part of the plane to a vector space with an almost complex structure.

## Main definitions

* `EmbeddedContact.Parametrisation.inCharts u z₀ x₀`: the curve `u` in the charts at `z₀` and `x₀`,
  with the domain `EmbeddedContact.Parametrisation.chartDomain u z₀ x₀`.

## Main results

* `EmbeddedContact.Parametrisation.exists_fderiv_inCharts`: the differential in charts.
* `EmbeddedContact.Parametrisation.fderiv_inCharts_eq_zero_iff`: the critical points in charts.
* `EmbeddedContact.Parametrisation.isHolomorphicOn_inCharts`,
  `EmbeddedContact.exists_isHolomorphicOn`: a curve in charts is holomorphic.
-/

open Manifold3 Set HolomorphicCurve FarFloer.Taubes
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The structure of the symplectisation read in a chart is smooth. -/
theorem contDiffOn_structureInChart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (x₀ : M) :
    ContDiffOn ℝ ∞ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀).target :=
  (isTamedStructure_complexStructure hα hJ).contDiffOn x₀

theorem tangentCoordChange_apply_apply {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (v : EuclideanSpace ℝ (Fin 3)) :
    tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x v) = v :=
  (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

private theorem chartStructure_apply_extChartAt {X : M → ℝ × Space →L[ℝ] ℝ × Space} {x₀ x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (w : ℝ × Space) :
    chartStructure X x₀ (extChartAt (𝓡 3) x₀ x) (lineChange x x₀ x w) =
      lineChange x x₀ x (X x w) := by
  have h1 : lineChange x₀ x x (lineChange x x₀ x w) = w :=
    Prod.ext rfl (tangentCoordChange_apply_apply hx w.2)
  rw [chartStructure, (extChartAt (𝓡 3) x₀).left_inv hx]
  exact congrArg (fun v => lineChange x x₀ x (X x v)) h1

private theorem chartStructure_apply_apply {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : IsInvariantStructure X) {x₀ : M} {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × Space) :
    chartStructure X x₀ y (chartStructure X x₀ y w) = -w := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x = y :=
    ⟨_, (extChartAt (𝓡 3) x₀).map_target hy, (extChartAt (𝓡 3) x₀).right_inv hy⟩
  have h1 : lineChange x x₀ x (lineChange x₀ x x w) = w :=
    Prod.ext rfl ((tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩).trans
      (tangentCoordChange_self hx))
  rw [← h1, chartStructure_apply_extChartAt hx, chartStructure_apply_extChartAt hx,
    hX.apply_apply, map_neg]

theorem structureInChart_extChartAt {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    structureInChart α J x₀ (extChartAt (𝓡 3) x₀ x)
        (Prod.map id (tangentCoordChange (𝓡 3) x x₀ x) w) =
      Prod.map id (tangentCoordChange (𝓡 3) x x₀ x) (complexStructure α J x w) :=
  chartStructure_apply_extChartAt (X := complexStructure α J) hx w

/-- The structure of the symplectisation read in a chart squares to minus one. -/
theorem structureInChart_structureInChart (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {x₀ : M} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : ℝ × EuclideanSpace ℝ (Fin 3)) :
    structureInChart α J x₀ y (structureInChart α J x₀ y w) = -w :=
  chartStructure_apply_apply (isTamedStructure_complexStructure hα hJ).toIsInvariantStructure
    hy w

namespace Parametrisation

/-- The curve `u` read in the charts at `z₀` and `x₀`. -/
def inCharts (u : Parametrisation M) (z₀ : u.Domain) (x₀ : M) (ζ : ℂ) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((u.map ((chartAt ℂ z₀).symm ζ)).1, extChartAt (𝓡 3) x₀ (u.map ((chartAt ℂ z₀).symm ζ)).2)

/-- The points of the chart at `z₀` that `u` maps to the chart at `x₀`. -/
def chartDomain (u : Parametrisation M) (z₀ : u.Domain) (x₀ : M) : Set ℂ :=
  {ζ ∈ (chartAt ℂ z₀).target | (chartAt ℂ z₀).symm ζ ∈ u.interior ∧
    (u.map ((chartAt ℂ z₀).symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source}

variable {u u' : Parametrisation M}

omit [IsManifold (𝓡 3) ∞ M] in
theorem mem_chartDomain {z : u.Domain} (hz : z ∈ u.interior) :
    chartAt ℂ z z ∈ u.chartDomain z (u.map z).2 := by
  refine ⟨mem_chart_target ℂ z, ?_⟩
  rw [(chartAt ℂ z).left_inv (mem_chart_source ℂ z)]
  exact ⟨hz, mem_extChartAt_source _⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem mapsTo_inCharts (z₀ : u.Domain) (x₀ : M) :
    MapsTo (u.inCharts z₀ x₀) (u.chartDomain z₀ x₀) (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
  fun _ hζ => ⟨trivial, (extChartAt (𝓡 3) x₀).map_source hζ.2.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
theorem inCharts_congr {z₀ : u.Domain} {z₁ : u'.Domain} {x₀ : M} {ζ ζ' : ℂ}
    (h : u.map ((chartAt ℂ z₀).symm ζ) = u'.map ((chartAt ℂ z₁).symm ζ')) :
    u.inCharts z₀ x₀ ζ = u'.inCharts z₁ x₀ ζ' :=
  congrArg (fun q : ℝ × M => (q.1, extChartAt (𝓡 3) x₀ q.2)) h

/-- The differential of a curve in charts. -/
theorem exists_fderiv_inCharts [IsManifold 𝓘(ℂ) ω u.Domain] {z₀ : u.Domain} {x₀ : M} {ζ : ℂ}
    (hζ : ζ ∈ (chartAt ℂ z₀).target)
    (hx : (u.map ((chartAt ℂ z₀).symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) u.map ((chartAt ℂ z₀).symm ζ)) :
    ∃ d : ℂ, d ≠ 0 ∧ ∀ h, fderiv ℝ (u.inCharts z₀ x₀) ζ h =
      Prod.map id (tangentCoordChange (𝓡 3) (u.map ((chartAt ℂ z₀).symm ζ)).2 x₀
        (u.map ((chartAt ℂ z₀).symm ζ)).2) (curveDeriv u ((chartAt ℂ z₀).symm ζ) (d * h)) := by
  let z := (chartAt ℂ z₀).symm ζ
  have hc : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ z₀).symm ζ _ :=
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) (chart_mem_atlas ℂ z₀) hζ).hasMFDerivAt
  let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ z₀).symm ζ
  have hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm ζ (D.restrictScalars ℝ) :=
    ⟨hc.1, hc.2.restrictScalars ℝ⟩
  have hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (u.map z').1) z (u.heightDeriv z) :=
    (mdifferentiableAt_fst.comp z hu).hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (u.map z').2) z (u.projDeriv z) :=
    (mdifferentiableAt_snd.comp z hu).hasMFDerivAt
  rw [extChartAt_source] at hx
  have hx' := hasMFDerivAt_extChartAt (I := 𝓡 3) hx
  rw [mfderiv_chartAt_eq_tangentCoordChange hx] at hx'
  have h1 := (hasMFDerivAt_iff_hasFDerivAt.1 (hf.comp ζ hD)).prodMk
    (hasMFDerivAt_iff_hasFDerivAt.1 (hx'.comp ζ (hp.comp ζ hD)))
  have hi : Function.Injective D := (mdifferentiable_chart z₀).symm.mfderiv_injective hζ
  refine ⟨D 1, fun h0 => one_ne_zero (hi (h0.trans (map_zero D).symm)), fun h => ?_⟩
  have hDh : D 1 * h = D h := by rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [hDh]
  exact congrArg (fun L => L h) h1.fderiv

omit [IsManifold (𝓡 3) ∞ M] in
theorem isOpen_chartDomain [T1Space u.Domain] (hu : ContinuousOn u.map u.interior) (z₀ : u.Domain)
    (x₀ : M) : IsOpen (u.chartDomain z₀ x₀) :=
  (chartAt ℂ z₀).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ z₀).open_target
    ((continuous_snd.comp_continuousOn hu).isOpen_inter_preimage
      u.punctures.finite_toSet.isClosed.isOpen_compl (isOpen_extChartAt_source x₀))

variable [T1Space u.Domain] [IsManifold 𝓘(ℂ) ω u.Domain]
  (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
include hu

/-- The critical points in charts. -/
theorem fderiv_inCharts_eq_zero_iff {z₀ : u.Domain} {x₀ : M} {ζ : ℂ}
    (hζ : ζ ∈ u.chartDomain z₀ x₀) :
    fderiv ℝ (u.inCharts z₀ x₀) ζ = 0 ↔ curveDeriv u ((chartAt ℂ z₀).symm ζ) = 0 := by
  obtain ⟨d, hd, h⟩ := exists_fderiv_inCharts hζ.1 hζ.2.2 ((hu.contMDiffAt
    (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hζ.2.1)).mdifferentiableAt (by simp))
  refine ⟨fun h0 => ContinuousLinearMap.ext fun w => ?_,
    fun h0 => ContinuousLinearMap.ext fun w => ?_⟩
  · have h1 := h (w / d)
    rw [h0, mul_div_cancel₀ _ hd] at h1
    refine Prod.ext (congrArg Prod.fst h1).symm ?_
    rw [← tangentCoordChange_apply_apply hζ.2.2 (curveDeriv u _ w).2]
    exact (congrArg _ (congrArg Prod.snd h1).symm).trans (map_zero _)
  · rw [h, h0]
    exact Prod.ext rfl (map_zero _)

/-- **A holomorphic curve in charts** is holomorphic. -/
theorem isHolomorphicOn_inCharts {X : M → ℝ × Space →L[ℝ] ℝ × Space} (hh : ∀ z ∈ u.interior, ∀ h,
    curveDeriv u z (Complex.I * h) = X (u.map z).2 (curveDeriv u z h)) (z₀ : u.Domain) (x₀ : M) :
    IsHolomorphicOn (fun p => chartStructure X x₀ p.2) (u.inCharts z₀ x₀)
      (u.chartDomain z₀ x₀) := by
  have hu {z} (hz : z ∈ u.interior) := hu.contMDiffAt
    (u.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · have h1 := (hu hζ.2.1).comp ζ
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_target.mem_nhds hζ.1))
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun ζ => extChartAt (𝓡 3) x₀ (u.map ((chartAt ℂ z₀).symm ζ)).2) ζ :=
      (contMDiffAt_extChartAt' (by simpa using hζ.2.2)).comp ζ (contMDiffAt_snd.comp ζ h1)
    exact ((contMDiffAt_fst.comp ζ h1).contDiffAt.prodMk h2.contDiffAt).contDiffWithinAt
  · obtain ⟨d, -, h⟩ := exists_fderiv_inCharts hζ.1 hζ.2.2
      ((hu hζ.2.1).mdifferentiableAt (by simp))
    have h1 (v : ℂ) : fderiv ℝ (u.inCharts z₀ x₀) ζ v = lineChange _ x₀ _
      (curveDeriv u ((chartAt ℂ z₀).symm ζ) (d * v)) := h v
    rw [h1, h1, inCharts, chartStructure_apply_extChartAt hζ.2.2, ← hh _ hζ.2.1, mul_left_comm,
      Complex.I_mul_I, mul_neg, map_neg, map_neg]
    exact add_neg_cancel _

end Parametrisation

/-- **Holomorphic curves in charts** are holomorphic for a smooth almost complex structure. -/
theorem exists_isHolomorphicOn (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x₀ : M) :
    ∃ K : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ K (univ ×ˢ (extChartAt (𝓡 3) x₀).target) ∧
      (∀ p ∈ univ ×ˢ (extChartAt (𝓡 3) x₀).target, ∀ w, K p (K p w) = -w) ∧
      ∀ (u : Parametrisation M) (z₀ : u.Domain), IsManifold 𝓘(ℂ) ω u.Domain → T1Space u.Domain →
        ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior →
        (∀ z ∈ u.interior, u.IsHolomorphicAt α J z) →
        IsHolomorphicOn K (fun ζ => ((u.map ((chartAt ℂ z₀).symm ζ)).1,
            extChartAt (𝓡 3) x₀ (u.map ((chartAt ℂ z₀).symm ζ)).2))
          {ζ ∈ (chartAt ℂ z₀).target | (chartAt ℂ z₀).symm ζ ∈ u.interior ∧
            (u.map ((chartAt ℂ z₀).symm ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source} :=
  ⟨fun p => structureInChart α J x₀ p.2,
    (contDiffOn_structureInChart hα hJ x₀).comp contDiffOn_snd fun _ hp => hp.2,
    fun _ hp => structureInChart_structureInChart hα hJ hp.2,
    fun _ z₀ _ _ hu hh => Parametrisation.isHolomorphicOn_inCharts hu (fun z hz h =>
      (complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) (hh z hz) h).symm)
        z₀ x₀⟩

end EmbeddedContact
