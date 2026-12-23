/-
A smooth positive density in coordinates into the cube.
-/
import Canon.FieldTheory.BV.Fields
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.CubeChart
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The density in coordinates

Over the source of coordinates into the cube, integrals for a smooth positive density are
integrals over the target against a smooth positive function.

## Main results

* `BVTheory.CubeChart.exists_density`: the function.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **The density in coordinates.** -/
theorem CubeChart.exists_density (e : CubeChart n M) (hμ : IsSmoothPositiveDensity n μ) :
    ∃ w : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ w e.target ∧ (∀ z ∈ e.target, 0 < w z) ∧
      ∀ g : M → ℝ, Continuous g →
        ∫ y in e.source, g y ∂μ = ∫ z in e.target, w z * g (e.param z) := by
  obtain ⟨x₀, v, hsrc, hcoord⟩ := e.exists_chart_eq
  obtain ⟨ρ, hρ, hpos, hmap⟩ := hμ x₀
  set φ := extChartAt (𝓡 n) x₀
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  let τ : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun z => L.symm (z + -v)
  have hτφ : ∀ z ∈ e.target, φ (e.param z) = τ z := fun z hz => by
    have h := hcoord _ (e.param_mem z hz)
    rw [e.coord_param z hz] at h
    conv_rhs => rw [h]
    show φ (e.param z) = L.symm (L (φ (e.param z)) + v + -v)
    rw [add_neg_cancel_right, L.symm_apply_apply]
  have hτT : ∀ z ∈ e.target, τ z ∈ φ.target := fun z hz =>
    hτφ z hz ▸ φ.map_source (hsrc (e.param_mem z hz))
  have hτp : ∀ z ∈ e.target, φ.symm (τ z) = e.param z := fun z hz =>
    hτφ z hz ▸ φ.left_inv (hsrc (e.param_mem z hz))
  have hτs : ContDiff ℝ ∞ τ := L.symm.contDiff.comp (contDiff_id.add contDiff_const)
  refine ⟨fun z => ρ (τ z), hρ.comp hτs.contDiffOn hτT, fun z hz => hpos _ (hτT z hz),
    fun g hg => ?_⟩
  set A := φ.target ∩ φ.symm ⁻¹' e.source
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hA : IsOpen A :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hT e.isOpen_source
  have himage : τ '' e.target = A := by
    ext y
    refine ⟨?_, fun hy => ⟨_, e.coord_mem _ hy.2, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hτT z hz, by rw [mem_preimage, hτp z hz]; exact e.param_mem z hz⟩
    · rw [hcoord _ hy.2, φ.right_inv hy.1]
      show L.symm (L y + v + -v) = y
      rw [add_neg_cancel_right, L.symm_apply_apply]
  have hτmp : MeasurePreserving τ :=
    (PiLp.volume_preserving_toLp (Fin n)).comp (measurePreserving_add_right volume (-v))
  have hτme : MeasurableEmbedding τ :=
    ((Homeomorph.addRight (-v)).trans L.symm.toHomeomorph).measurableEmbedding
  have hρm : AEMeasurable (fun y => ENNReal.ofReal (ρ y)) ((volume.restrict φ.target).restrict A) :=
    (hρ.continuousOn.aemeasurable hT.measurableSet).ennreal_ofReal.restrict
  have hsymm : AEMeasurable φ.symm ((volume.restrict φ.target).withDensity
      fun y => ENNReal.ofReal (ρ y)) :=
    ((continuousOn_extChartAt_symm x₀).aemeasurable hT.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  calc ∫ y in e.source, g y ∂μ
      = ∫ y in e.source, g y ∂(μ.restrict φ.source) := by
        rw [Measure.restrict_restrict e.isOpen_source.measurableSet,
          inter_eq_self_of_subset_left hsrc]
    _ = ∫ y in φ.symm ⁻¹' e.source, g (φ.symm y) ∂((volume.restrict φ.target).withDensity
          fun y => ENNReal.ofReal (ρ y)) := by
        rw [hmap, setIntegral_map e.isOpen_source.measurableSet hg.aestronglyMeasurable hsymm]
    _ = ∫ y in A, g (φ.symm y) ∂((volume.restrict φ.target).withDensity
          fun y => ENNReal.ofReal (ρ y)) := by
        refine setIntegral_congr_set ((ae_restrict_mem hT.measurableSet).filter_mono
          (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun y hy => ?_)
        show (y ∈ φ.symm ⁻¹' e.source) = (y ∈ A)
        simp [A, hy]
    _ = ∫ y in A, (ENNReal.ofReal (ρ y)).toReal • g (φ.symm y) ∂volume := by
        rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρm
          (.of_forall fun y => ENNReal.ofReal_lt_top) _ hA.measurableSet,
          Measure.restrict_restrict hA.measurableSet,
          inter_eq_self_of_subset_left inter_subset_left]
    _ = _ := by
        rw [← himage, hτmp.setIntegral_image_emb hτme]
        refine setIntegral_congr_fun e.isOpen_target.measurableSet fun z hz => ?_
        simp [ENNReal.toReal_ofReal (hpos _ (hτT z hz)).le, hτp z hz]

end BVTheory
