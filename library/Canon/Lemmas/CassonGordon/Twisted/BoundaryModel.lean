/-
A manifold with boundary and its boundary are modelled on convex sets.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Convex models of a manifold with boundary and of its boundary

The extended charts of a manifold take values in the range of the model, a convex set, and the
boundary is carried onto the frontier of the range.  So when this frontier is convex, as for a
half space, every point of the manifold and of its boundary lies in the domain of a chart with
values in a convex set.

## Main results

* `Knot.CassonGordon.convexModel_manifold`.
* `Knot.CassonGordon.convexModel_boundary`, `Knot.CassonGordon.convexModel_boundary_halfSpace`.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace Knot.CassonGordon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
include I in
/-- The extended charts make a manifold modelled on the range of the model. -/
theorem convexModel_manifold (x : M) :
    ∃ (C : Set E), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph M C, x ∈ Φ.source :=
  ⟨range I, I.convex_range,
    (chartAt H x).transHomeomorph I.isClosedEmbedding.isEmbedding.toHomeomorph,
    mem_chart_source H x⟩

variable [IsManifold I 1 M]

/-- The boundary is modelled on the frontier of the range of the model when that is convex. -/
theorem convexModel_boundary (hI : Convex ℝ (frontier (range I))) (x : I.boundary M) :
    ∃ (C : Set E), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph (I.boundary M) C, x ∈ Φ.source := by
  classical
  set e := chartAt H (x : M)
  have hiff : ∀ y ∈ e.source, y ∈ I.boundary M ↔ I (e y) ∈ frontier (range I) := by
    intro y hy
    rw [show y ∈ I.boundary M ↔ I.IsBoundaryPoint y from Iff.rfl,
      I.isBoundaryPoint_iff_not_isInteriorPoint,
      I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H (x : M)) hy,
      I.isClosed_range.frontier_eq]
    refine ⟨fun h => ⟨mem_range_self _, fun h' => h (e.mem_interior_extend_target
      (e.map_source hy) h')⟩, fun h h' => h.2 (interior_mono (e.extend_target_subset_range) h')⟩
  have hx : I (e x) ∈ frontier (range I) := (hiff _ (mem_chart_source H _)).1 x.2
  have hsymm : ∀ k : frontier (range I), I.symm (k : E) ∈ e.target →
      e.symm (I.symm (k : E)) ∈ I.boundary M := fun k hk => by
    rw [hiff _ (e.map_target hk), e.right_inv hk, I.right_inv]
    · exact k.2
    · exact I.isClosed_range.frontier_subset k.2
  refine ⟨frontier (range I), hI,
    { toFun := fun y => if h : I (e y) ∈ frontier (range I) then ⟨_, h⟩ else ⟨_, hx⟩
      invFun := fun k => if h : e.symm (I.symm (k : E)) ∈ I.boundary M then ⟨_, h⟩ else x
      source := Subtype.val ⁻¹' e.source
      target := (fun k : frontier (range I) => I.symm (k : E)) ⁻¹' e.target
      map_source' := fun y hy => by
        rw [dif_pos ((hiff _ hy).1 y.2), mem_preimage]
        simpa using e.map_source hy
      map_target' := fun k hk => by
        rw [dif_pos (hsymm k hk)]
        exact e.map_target hk
      left_inv' := fun y hy => by
        rw [dif_pos ((hiff _ hy).1 y.2)]
        have h : e.symm (I.symm (I (e y))) = y := by rw [I.left_inv, e.left_inv hy]
        rw [dif_pos (show e.symm (I.symm (I (e y))) ∈ I.boundary M from h.symm ▸ y.2)]
        exact Subtype.ext h
      right_inv' := fun k hk => by
        rw [dif_pos (hsymm k hk)]
        have h : I (e (e.symm (I.symm (k : E)))) = k := by
          rw [e.right_inv hk, I.right_inv (I.isClosed_range.frontier_subset k.2)]
        rw [dif_pos (show I (e (e.symm (I.symm (k : E)))) ∈ frontier (range I) from h.symm ▸ k.2)]
        exact Subtype.ext h
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := e.open_target.preimage (I.continuous_symm.comp continuous_subtype_val)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }, mem_chart_source H _⟩
  · refine IsInducing.subtypeVal.continuousOn_iff.2
      (((I.continuous.comp_continuousOn (e.continuousOn.comp
        continuous_subtype_val.continuousOn fun y hy => hy))).congr fun y hy => ?_)
    simp [dif_pos ((hiff _ hy).1 y.2)]
  · refine IsInducing.subtypeVal.continuousOn_iff.2
      ((e.continuousOn_symm.comp (I.continuous_symm.comp continuous_subtype_val).continuousOn
        fun k hk => hk).congr fun k hk => ?_)
    simp [dif_pos (hsymm k hk)]

/-- The boundary of a manifold with boundary is modelled on the boundary hyperplane. -/
theorem convexModel_boundary_halfSpace {n : ℕ} [NeZero n]
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W]
    [IsManifold (𝓡∂ n) 1 W] (x : (𝓡∂ n).boundary W) :
    ∃ (C : Set (EuclideanSpace ℝ (Fin n))), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph ((𝓡∂ n).boundary W) C, x ∈ Φ.source := by
  refine convexModel_boundary ?_ x
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [eq_comm (a := (0 : ℝ))]
  exact convex_hyperplane (EuclideanSpace.proj (0 : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).isLinear 0

end Knot.CassonGordon
