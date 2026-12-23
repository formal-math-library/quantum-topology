/-
Topological manifolds with corners have atlases in the quadrant.
-/
import Canon.FactorizationHomology.SurfaceExcision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Manifolds with corners by atlases

The models `ℝ≥0 ^ k × ℝ ^ l` of a manifold with corners are open in the quadrant `ℝ≥0 ^ (k + l)`, a
line being an open half-line.  So a manifold with corners is a paracompact Hausdorff space with an
atlas of charts in the quadrant (`FactorizationHomology.isManifoldWithCorners_iff_atlas`).
-/

open Set Topology
open scoped NNReal

namespace FactorizationHomology

/-- The line is an open part of the closed half-line. -/
private theorem exists_isOpenEmbedding_nnreal : ∃ f : ℝ → ℝ≥0, IsOpenEmbedding f := by
  have h : IsOpen {x : ℝ≥0 | 0 < (x : ℝ)} := isOpen_lt continuous_const NNReal.continuous_coe
  let e : {x : ℝ≥0 | 0 < (x : ℝ)} ≃ₜ Ioi (0 : ℝ) :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨⟨x, x.2.le⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨_, h.isOpenEmbedding_subtypeVal.comp
    (Real.expOrderIso.toHomeomorph.trans e.symm).isOpenEmbedding⟩

/-- The quadrant is a product of closed half-lines. -/
private theorem nonempty_quadrant_homeomorph (n : ℕ) :
    Nonempty (EuclideanQuadrant n ≃ₜ (Fin n → ℝ≥0)) :=
  ⟨((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.subtype fun _ => Iff.rfl).trans
    { toEquiv := Equiv.subtypePiEquivPi
      continuous_toFun := continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun i =>
        continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }⟩

/-- **A manifold with corners by atlases**: the topological manifolds with corners of dimension `n`
are the paracompact Hausdorff spaces that have an atlas of charts in the quadrant `ℝ≥0 ^ n`. -/
theorem isManifoldWithCorners_iff_atlas {n : ℕ} {X : Type*} [TopologicalSpace X] :
    IsManifoldWithCorners n X ↔
      T2Space X ∧ ParacompactSpace X ∧ Nonempty (ChartedSpace (EuclideanQuadrant n) X) := by
  obtain ⟨q⟩ := nonempty_quadrant_homeomorph n
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun ⟨h⟩ x =>
    ⟨n, 0, (chartAt (EuclideanQuadrant n) x).transHomeomorph
      (q.trans (Homeomorph.prodUnique _ _).symm), rfl, mem_chart_source _ x⟩⟩
  obtain ⟨f, hf⟩ := exists_isOpenEmbedding_nnreal
  have hc (x : X) : ∃ e : OpenPartialHomeomorph X (EuclideanQuadrant n), x ∈ e.source := by
    obtain ⟨k, l, e, rfl, hx⟩ := h x
    have hg : IsOpenEmbedding fun y : (Fin k → ℝ≥0) × (Fin l → ℝ) =>
        q.symm (Fin.appendHomeomorph k l (y.1, fun i => f (y.2 i))) :=
      (q.symm.isOpenEmbedding.comp (Fin.appendHomeomorph k l).isOpenEmbedding).comp
        (IsOpenEmbedding.id.prodMap (.piMap fun _ => hf))
    exact ⟨e.trans (hg.toOpenPartialHomeomorph _), by simpa using hx⟩
  choose e he using hc
  exact ⟨{ atlas := range e
           chartAt := e
           mem_chart_source := he
           chart_mem_atlas := mem_range_self }⟩

end FactorizationHomology
