/-
The index of a vector field in the coordinates of a local diffeomorphism.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Index
import Canon.Lemmas.Manifold.FieldAlongMap
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The index in the coordinates of a local diffeomorphism

A vector field on a manifold may be given, near a point, by its coordinates with respect to a local
diffeomorphism from a normed space.  It is smooth if the coordinates are, and its index at a zero is
the sign of the determinant of the derivative of the coordinates.

## Main results

* `VectorFieldTrace.contMDiffAt_of_isLocalDiffeomorphAt`: smoothness.
* `VectorFieldTrace.index_eq_sign_of_isLocalDiffeomorphAt`: the index.
-/

open Set Filter Bundle
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : F → M} {p : F}
  {w : ∀ x : M, TangentSpace I x} {g : F → F}

/-- A vector field is smooth if its coordinates with respect to a local diffeomorphism are. -/
theorem contMDiffAt_of_isLocalDiffeomorphAt (hV : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ V p)
    (hw : ∀ᶠ q in 𝓝 p, w (V q) = mfderiv 𝓘(ℝ, F) I V q (g q)) (hg : ContDiff ℝ ∞ g) :
    ContMDiffAt I I.tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle I M)) (V p) := by
  have hV' := hV
  obtain ⟨Φ, hp, hΦ⟩ := hV'
  have h1 := (Manifold.contMDiffOn_mfderiv_along Φ.open_source (Φ.contMDiffOn_toFun.congr hΦ)
    (ξ := g) (contMDiffOn_vectorSpace_iff_contDiffOn.2 hg.contDiffOn)).contMDiffAt
      (Φ.open_source.mem_nhds hp)
  have h2 : hV.localInverse (V p) = p := hV.localInverse_left_inv hV.localInverse_mem_target
  have h3 := hV.localInverse_contMDiffAt
  refine (ContMDiffAt.comp_of_eq h1 h3 h2).congr_of_eventuallyEq ?_
  have h4 := h3.continuousAt.tendsto
  rw [h2] at h4
  filter_upwards [h4.eventually hw, hV.localInverse_eventuallyEq_right] with x hx hx'
  rw [Function.comp_apply, id] at hx'
  rw [Function.comp_apply, ← hx, hx']

/-- The derivative of a smooth map to a manifold, read in a chart. -/
theorem hasFDerivAt_extChartAt_comp {c : M} (hV : MDifferentiableAt 𝓘(ℝ, F) I V p)
    (hi : I.IsInteriorPoint (V p)) (hc : V p ∈ (extChartAt I c).source) :
    HasFDerivAt (extChartAt I c ∘ V)
      ((tangentCoordChange I (V p) c (V p)).comp (mfderiv 𝓘(ℝ, F) I V p : F →L[ℝ] E)) p := by
  have h1 : HasFDerivAt (extChartAt I (V p) ∘ V) (mfderiv 𝓘(ℝ, F) I V p : F →L[ℝ] E) p := by
    have := hV.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, Function.comp_id, modelWithCornersSelf_coe, range_id, id] at this
    exact hasFDerivWithinAt_univ.1 this
  have h2 : HasFDerivAt (extChartAt I c ∘ (extChartAt I (V p)).symm)
      (tangentCoordChange I (V p) c (V p)) ((extChartAt I (V p) ∘ V) p) :=
    (hasFDerivWithinAt_tangentCoordChange ⟨mem_extChartAt_source (V p), hc⟩).hasFDerivAt
      (mem_interior_iff_mem_nhds.1 hi)
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [hV.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (V p))]
    with q hq
  simp only [Function.comp_apply]
  rw [(extChartAt I (V p)).left_inv hq]

/-- **The index in local coordinates.**  If the coordinates of a vector field with respect to a
local diffeomorphism `V` are `g`, the index at a zero is the sign of the determinant of the
derivative of `g`. -/
theorem index_eq_sign_of_isLocalDiffeomorphAt
    (hV : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ V p)
    (hw : ∀ᶠ q in 𝓝 p, w (V q) = mfderiv 𝓘(ℝ, F) I V q (g q)) (hg : ContDiff ℝ ∞ g)
    (h0 : g p = 0) : index I w (V p) = SignType.sign (fderiv ℝ g p).det := by
  have hV' := hV
  obtain ⟨Φ, hp, hΦ⟩ := hV'
  have hi : ∀ q ∈ Φ.source, I.IsInteriorPoint (V q) := fun q hq =>
    (IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp) ⟨Φ, hq, hΦ⟩).1
      BoundarylessManifold.isInteriorPoint
  have hd : ∀ q ∈ Φ.source, MDifferentiableAt 𝓘(ℝ, F) I V q := fun q hq =>
    IsLocalDiffeomorphAt.mdifferentiableAt (n := ∞) ⟨Φ, hq, hΦ⟩ (by simp)
  -- the local diffeomorphism in the chart, and its derivative
  obtain ⟨D, hD⟩ : ∃ D : F → F →L[ℝ] E, ∀ q v, D q v =
      tangentCoordChange I (V q) (V p) (V q) (mfderiv 𝓘(ℝ, F) I V q v) :=
    ⟨fun q => (tangentCoordChange I (V q) (V p) (V q)).comp (mfderiv 𝓘(ℝ, F) I V q : F →L[ℝ] E),
      fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : F ≃L[ℝ] E, (A : F →L[ℝ] E) = D p :=
    ⟨hV.mfderivToContinuousLinearEquiv (by simp), ContinuousLinearMap.ext fun v =>
      ((hD p v).trans (tangentCoordChange_self (mem_extChartAt_source (V p)))).symm⟩
  have h1 : ∀ᶠ q in 𝓝 p, V q ∈ (extChartAt I (V p)).source ∧
      HasFDerivAt (extChartAt I (V p) ∘ V) (D q) q := by
    filter_upwards [hV.contMDiffAt.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := I) (V p)), Φ.open_source.mem_nhds hp] with q hq hq'
    exact ⟨hq, (hasFDerivAt_extChartAt_comp (hd q hq') (hi q hq') hq).congr_fderiv
      (ContinuousLinearMap.ext fun v => (hD q v).symm)⟩
  have h2 : ContDiffAt ℝ ∞ (extChartAt I (V p) ∘ V) p :=
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := V p)).comp p hV.contMDiffAt).contDiffAt
  have h3 : HasFDerivAt (fun q => fderiv ℝ (extChartAt I (V p) ∘ V) q (g q))
      ((A : F →L[ℝ] E).comp (fderiv ℝ g p)) p := by
    have := ((h2.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hg.differentiable (by simp) p).hasFDerivAt
    rw [h1.self_of_nhds.2.fderiv, ← hA] at this
    simpa [h0] using this
  have h4 := (((contDiffAt_fieldIn (mem_extChartAt_source (V p)) (hi p hp)
    (contMDiffAt_of_isLocalDiffeomorphAt hV hw hg)).differentiableAt (by simp)).hasFDerivAt.comp p
      (hA ▸ h1.self_of_nhds.2)).unique (h3.congr_of_eventuallyEq (by
    filter_upwards [h1, hw] with q hq hq'
    rw [Function.comp_apply, Function.comp_apply, fieldIn_extChartAt hq.1, hq', hq.2.fderiv, hD]))
  have h5 : w (V p) = 0 := by
    rw [hw.self_of_nhds, h0]
    exact map_zero (mfderiv 𝓘(ℝ, F) I V p)
  have h6 : ((fderiv ℝ (fieldIn I (V p) w) (extChartAt I (V p) (V p)) : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (A.toLinearEquiv : F →ₗ[ℝ] E) ∘ₗ (fderiv ℝ g p : F →ₗ[ℝ] F) ∘ₗ A.toLinearEquiv.symm :=
    LinearMap.ext fun v => by
      have := congrArg (fun L : F →L[ℝ] E => L (A.symm v)) h4
      simpa using this
  rw [index, if_pos h5, ContinuousLinearMap.det, h6, LinearMap.det_conj]

end VectorFieldTrace
