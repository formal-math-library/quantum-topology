/-
The curvature of a connection for which the boundary framing is parallel vanishes near the boundary.
-/
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.Pontryagin.CollarField
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.CollarForm

/-!
# Connections parallel near the boundary are flat near the boundary

Let `W` be a compact four-manifold bounded by a three-manifold with a smooth framing, and take a
smooth connection on the tangent bundle of `W` for which the frame of the outward normal and the
framing is parallel near the boundary.  Its curvature vanishes near the boundary, so its Pontryagin
form has compact support in the interior, and this form is closed for reasons of degree.

## Main results

* `ComparisonTheorems.FramingNumber.eventually_chartCurvature_eq_zero`: the curvature.
* `ComparisonTheorems.FramingNumber.exists_isCompact_pontryaginForm_eq_zero`: the support of the form.
* `ComparisonTheorems.FramingNumber.extDeriv_pontryaginForm`: the form is closed.
-/

open Set Filter Module Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- **The curvature vanishes near the boundary.** -/
theorem eventually_chartCurvature_eq_zero
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hpar : IsParallelNearBoundary W τ cov) :
    ∀ᶠ x in 𝓝ˢ (boundingCorners.boundary W.carrier), chartCurvature cov x = 0 := by
  obtain ⟨δ, hδ, hpar⟩ := hpar
  filter_upwards [(isOpen_collarNhd W δ).mem_nhdsSet.2 (boundary_subset_collarNhd W hδ)]
  rintro _ ⟨p, hp, rfl⟩
  set e := extChartAt boundingCorners (W.collar p)
  have hq : W.collar p ∈ e.source := mem_extChartAt_source (W.collar p)
  have hz : e (W.collar p) ∈ range boundingCorners :=
    extChartAt_target_subset_range _ (e.map_source hq)
  have hb : Function.Bijective (frameCoord W τ (W.collar p) (e.symm (e (W.collar p)))) := by
    rw [e.left_inv hq]
    exact bijective_frameCoord W τ hq (mem_range_self p)
  have hA := differentiableWithinAt_connectionForm hcov hq
  funext u v
  have h := localCurvature_gauge
    (C := fun _ => (0 : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel))
    boundingCorners.uniqueDiffOn hz (boundingCorners.range_subset_closure_interior hz)
    ((contDiffWithinAt_comp_symm W hq (contMDiffAt_frameCoord W hτ hq)).of_le
      (WithTop.coe_le_coe.2 le_top)) hA (differentiableWithinAt_const _) (by
      filter_upwards [eventually_collar_symm W hp] with y ⟨a, ha, hay, has, hey⟩ w
      have h := frameCoord_parallel W hτ hpar ha has w
      rw [hey] at h
      rw [Function.comp_apply, ← hay]
      simpa using h) u v
  have h0 : localCurvature (fun _ => (0 : BoundingModel →L[ℝ] BoundingModel →L[ℝ] BoundingModel))
      (range boundingCorners) (e (W.collar p)) u v = 0 := by
    simp [localCurvature, fderivWithin_fun_const]
  rw [h0, mul_zero] at h
  rw [chartCurvature_eq cov _ hA]
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := hb.2 x
  exact congrArg (fun L : BoundingModel →L[ℝ] BoundingModel => L y) h

/-- **The Pontryagin form has compact support in the interior.** -/
theorem exists_isCompact_pontryaginForm_eq_zero
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hpar : IsParallelNearBoundary W τ cov) :
    ∃ K, IsCompact K ∧ K ⊆ boundingCorners.interior W.carrier ∧
      ∀ x ∉ K, pontryaginForm cov x = 0 := by
  obtain ⟨δ, hδ, hpar⟩ := hpar
  refine ⟨(collarNhd W δ)ᶜ, (isOpen_collarNhd W δ).isClosed_compl.isCompact, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [← ModelWithCorners.compl_boundary]
    exact fun h => hx (boundary_subset_collarNhd W hδ h)
  · obtain ⟨p, hp, rfl⟩ := not_notMem.1 hx
    exact pontryaginForm_eq_zero_of_parallel hcov hτ hpar hp

/-- The Pontryagin form is closed, as its degree is the dimension. -/
theorem extDeriv_pontryaginForm : extDeriv boundingCorners (pontryaginForm cov) = 0 :=
  form_eq_zero_of_finrank_lt (by simp) _

end ComparisonTheorems.FramingNumber
