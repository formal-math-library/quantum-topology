/-
Ideal triangulations with torus cusps are those of the manifolds bounded by tori.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.TorusHomeomorph
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# Torus cusps and torus boundary

An oriented ideal triangulation of a compact 3-manifold has torus cusps, in the sense of the Euler
characteristics of its cusp triangulations, exactly when the boundary of the manifold is a disjoint
union of tori.

## Main results

* `Checks.TorusCusped.isTorusCusped_iff`: torus cusps and torus boundary.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus

namespace Checks.TorusCusped

/-- **Torus cusps mean torus boundary**: for an ideal triangulation of a compact 3-manifold the
condition on the cusp triangulations says that the boundary consists of tori. -/
theorem isTorusCusped_iff {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : GluedTetrahedra M) :
    T.IsTorusCusped ↔ T.IsOrientedIdeal ∧ ∃ r, Nonempty (Manifold3.BoundaryTori M r) := by
  refine ⟨fun hT => ⟨hT.1, Fintype.card T.Cusp, ?_⟩, fun ⟨hT, _, hM⟩ => hT.isTorusCusped hM⟩
  let k := Fintype.equivFin T.Cusp
  have e (h : T.Cusp) := (Peripheral.nonempty_homeomorph_cuspTorus hT h).some
  have hr (i) : Set.range (fun w => ((e (k.symm i)).symm w : M)) = T.cuspTorus (k.symm i) := by
    rw [Set.range_comp' Subtype.val, (e _).symm.range_coe, Set.image_univ, Subtype.range_coe]
  refine ⟨fun i w => (e (k.symm i)).symm w,
    fun i => Topology.IsEmbedding.subtypeVal.comp (e (k.symm i)).symm.isEmbedding,
    fun i j hij => ?_, ?_⟩
  · simp only [Function.onFun, hr]
    exact Peripheral.pairwise_disjoint_cuspTorus hT.1.1 (k.symm.injective.ne hij)
  · simp only [hr]
    rw [← truncationSurface_eq_boundary T, ← Peripheral.iUnion_cuspTorus hT.1.1]
    exact k.symm.surjective.iUnion_comp _

end Checks.TorusCusped

end
