import Canon.Topology.Stratified.Whitney
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tangent planes of submanifolds of a vector space

A submanifold of a finite-dimensional vector space is flattened by a chart near each of its points.
The derivative of the chart is invertible and carries the tangent cone onto a subspace, so the
tangent cone is a subspace, of the codimension of the submanifold.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.exists_flattening`: a flattening chart with its derivatives.
* `ComplementaryLemmas.NormallyNonsingular.tangentPlaneIn_eq_span`: the tangent plane is the span of the
  tangent cone.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.NormallyNonsingular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a vector space the tangent plane of a set is the span of its tangent cone. -/
theorem tangentPlaneIn_eq_span (S : Set E) (x y : E) :
    tangentPlaneIn ℝ (chartAt E x) S y = Submodule.span ℝ (tangentConeAt ℝ S y) := by
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']

/-- The tangent cone of a subspace at one of its points lies in the subspace, if this is closed. -/
theorem tangentConeAt_submodule_subset {F : Submodule ℝ E} (hF : IsClosed (F : Set E)) {x : E}
    (hx : x ∈ F) : tangentConeAt ℝ (F : Set E) x ⊆ F := by
  intro v hv
  obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  refine hF.mem_of_frequently_of_tendsto (Eventually.frequently ?_) hcd
  filter_upwards [hds] with n hn
  exact F.smul_mem _ (by simpa using F.sub_mem hn hx)

/-- A subspace lies in its tangent cone at each of its points. -/
theorem subset_tangentConeAt_submodule {F : Submodule ℝ E} {x : E} (hx : x ∈ F) :
    (F : Set E) ⊆ tangentConeAt ℝ (F : Set E) x := by
  intro v hv
  have h := mem_tangentConeAt_of_segment_subset (s := (F : Set E)) (x := x) (y := x + v)
    (F.convex.segment_subset hx (F.add_mem hx hv))
  rwa [add_sub_cancel_left] at h

/-- Near each of its points a smooth submanifold of codimension `d` of a vector space is flattened
by a local homeomorphism with invertible strict derivative. -/
theorem exists_flattening {S : Set E} {y : E} {d : ℕ} (h : IsSubmanifoldAt ℝ E ∞ d S y) :
    ∃ (e : OpenPartialHomeomorph E E) (D : E ≃L[ℝ] E) (F : Submodule ℝ E), y ∈ e.source ∧
      Module.rank ℝ (E ⧸ F) = d ∧ e '' (e.source ∩ S) = e.target ∩ F ∧
      HasStrictFDerivAt e (D : E →L[ℝ] E) y ∧
      HasStrictFDerivAt e.symm (D.symm : E →L[ℝ] E) (e y) := by
  obtain ⟨e, he, hy, F, hd, hF⟩ := h
  have h1 : HasStrictFDerivAt e (fderiv ℝ e y) y :=
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he)).contDiffAt
      (e.open_source.mem_nhds hy)).hasStrictFDerivAt (by simp)
  have h2 : HasStrictFDerivAt e.symm (fderiv ℝ e.symm (e y)) (e y) :=
    ((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hy))).hasStrictFDerivAt (by simp)
  have h3 : (fderiv ℝ e.symm (e y)).comp (fderiv ℝ e y) = ContinuousLinearMap.id ℝ E :=
    (h2.hasFDerivAt.comp y h1.hasFDerivAt).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (mem_of_superset (e.open_source.mem_nhds hy) fun z hz => e.left_inv hz))
  have h4 : (fderiv ℝ e y).comp (fderiv ℝ e.symm (e y)) = ContinuousLinearMap.id ℝ E := by
    have h1' : HasFDerivAt e (fderiv ℝ e y) (e.symm (e y)) := by
      rw [e.left_inv hy]; exact h1.hasFDerivAt
    exact (h1'.comp (e y) h2.hasFDerivAt).unique ((hasFDerivAt_id (e y)).congr_of_eventuallyEq
      (mem_of_superset (e.open_target.mem_nhds (e.map_source hy)) fun z hz => e.right_inv hz))
  refine ⟨e, ContinuousLinearEquiv.equivOfInverse (fderiv ℝ e y) (fderiv ℝ e.symm (e y))
    (fun v => congrArg (fun L => L v) h3) (fun v => congrArg (fun L => L v) h4), F, hy, hd, hF,
    h1, h2⟩

/-- The derivative of a flattening chart carries the tangent cone of the submanifold into the
subspace. -/
theorem map_mem_of_mem_tangentConeAt [FiniteDimensional ℝ E] {S : Set E} {y : E} (hyS : y ∈ S)
    {e : OpenPartialHomeomorph E E} {D : E →L[ℝ] E} {F : Submodule ℝ E} (hy : y ∈ e.source)
    (hF : e '' (e.source ∩ S) = e.target ∩ F) (hD : HasStrictFDerivAt e D y) {v : E}
    (hv : v ∈ tangentConeAt ℝ S y) : D v ∈ F := by
  rw [← tangentConeAt_inter_nhds (e.open_source.mem_nhds hy), inter_comm] at hv
  have h1 := hD.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv
  rw [hF] at h1
  have h2 : e y ∈ e.target ∩ F := hF ▸ mem_image_of_mem e ⟨hy, hyS⟩
  exact tangentConeAt_submodule_subset F.closed_of_finiteDimensional h2.2
    (tangentConeAt_mono inter_subset_right h1)

/-- The inverse derivative of a flattening chart carries the subspace into the tangent cone of the
submanifold. -/
theorem symm_mem_tangentConeAt {S : Set E} {y : E} (hyS : y ∈ S) {e : OpenPartialHomeomorph E E}
    {D' : E →L[ℝ] E} {F : Submodule ℝ E} (hy : y ∈ e.source)
    (hF : e '' (e.source ∩ S) = e.target ∩ F) (hD : HasStrictFDerivAt e.symm D' (e y)) {v : E}
    (hv : v ∈ F) : D' v ∈ tangentConeAt ℝ S y := by
  have h2 : e y ∈ e.target ∩ F := hF ▸ mem_image_of_mem e ⟨hy, hyS⟩
  have h3 := subset_tangentConeAt_submodule h2.2 hv
  rw [← tangentConeAt_inter_nhds (e.open_target.mem_nhds (e.map_source hy)), inter_comm, ← hF]
    at h3
  have h4 := hD.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h3
  rw [e.left_inv hy] at h4
  refine tangentConeAt_mono ?_ h4
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  rw [e.left_inv hz.1]
  exact hz.2

end ComplementaryLemmas.NormallyNonsingular
