import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Regular maps into the interior are local homeomorphisms

A smooth map of an open set of a finite-dimensional vector space into the interior of a manifold
with boundary, with bijective differential, is a local homeomorphism onto open sets.  Thickened
discs, tubes and tori are read through it as charts of the manifold.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]

/-- A smooth map of an open set into the interior, with bijective differential at a point, agrees
near the point with a homeomorphism between open sets. -/
theorem exists_openPartialHomeomorph {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) J ∞ f U) {p : E} (hp : p ∈ U)
    (hbij : Bijective (mfderiv 𝓘(ℝ, E) J f p)) (hint : f p ∈ J.interior M) :
    ∃ e : OpenPartialHomeomorph E M, p ∈ e.source ∧ e.source ⊆ U ∧ EqOn e f e.source := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hfx : ContMDiffAt 𝓘(ℝ, E) J ∞ f p := hf.contMDiffAt (hU.mem_nhds hp)
  set κ := extChartAt J (f p) with hκ
  set h := κ ∘ f with hh_def
  have hh : ContDiffAt ℝ ∞ h p := by
    have := (contMDiffAt_iff.1 hfx).2
    simpa [hh_def, hκ, chartAt_self_eq, contDiffWithinAt_univ] using this
  have hd : mfderiv 𝓘(ℝ, E) J f p = fderiv ℝ h p := by
    rw [(hfx.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq]
    rfl
  have : FiniteDimensional ℝ EM :=
    Module.Finite.of_surjective (fderiv ℝ h p).toLinearMap
      (by have h := hbij.2; rw [hd] at h; exact h)
  let L : E ≃L[ℝ] EM := (LinearEquiv.ofBijective (fderiv ℝ h p).toLinearMap
    (by have h := hbij; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hL : HasFDerivAt h (L : E →L[ℝ] EM) p := (hh.differentiableAt (by simp)).hasFDerivAt
  let c : OpenPartialHomeomorph EM M :=
    { toFun := κ.symm
      invFun := κ
      source := interior κ.target
      target := κ.source ∩ κ ⁻¹' interior κ.target
      map_source' := fun z hz => ⟨κ.map_target (interior_subset hz), by
        simpa [κ.right_inv (interior_subset hz)] using hz⟩
      map_target' := fun z hz => hz.2
      left_inv' := fun z hz => κ.right_inv (interior_subset hz)
      right_inv' := fun z hz => κ.left_inv hz.1
      open_source := isOpen_interior
      open_target := by
        simpa [hκ, extChartAt_source] using
          isOpen_extChartAt_preimage (I := J) (f p) (isOpen_interior (s := κ.target))
      continuousOn_toFun := (continuousOn_extChartAt_symm (f p)).mono interior_subset
      continuousOn_invFun := (continuousOn_extChartAt (f p)).mono inter_subset_left }
  have hO : IsOpen (U ∩ f ⁻¹' κ.source) :=
    hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source (f p))
  set P := hh.toOpenPartialHomeomorph h hL (by simp)
  refine ⟨(P.restrOpen _ hO).trans c, ?_, ?_, ?_⟩
  · refine ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hh hL (by simp), hp,
      mem_extChartAt_source (f p)⟩, ?_⟩
    exact (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas HM (f p))
      (mem_chart_source HM (f p))).1 hint
  · exact fun q hq => hq.1.2.1
  · exact fun q hq => κ.left_inv hq.1.2.2

end DiscEmbedding
