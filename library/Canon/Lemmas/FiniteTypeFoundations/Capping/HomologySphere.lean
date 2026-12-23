/-
A capped Lagrangian cobordism is an integral homology sphere.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology
import Canon.Manifold3.HomologySphere

/-!
# Capped Lagrangian cobordisms are homology spheres

A Lagrangian cobordism between discs has no first homology, as the disc has none, and neither has
the cube.  The two together generate the first homology of the capped manifold.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLagrangian.subsingleton_firstHomology`: no first homology.
* `FiniteTypeFoundations.Cobordism.IsCappedBy.isIntegralHomologySphere`: the capped manifold is an
  integral homology sphere.
-/

open AlgebraicTopology Set Topology TopManifold SingularHomology
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

/-- A Lagrangian cobordism between discs has no first homology. -/
theorem IsLagrangian.subsingleton_firstHomology {M : Cobordism 0 0} (hM : M.IsLagrangian) :
    Subsingleton (firstHomology M.carrier) := by
  have := subsingleton_firstHomology_surface_zero
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have ha : a ∈ (⊤ : Submodule ℤ (firstHomology M.carrier)) := trivial
  rw [← hM.1, Submodule.mem_sup] at ha
  obtain ⟨y, ⟨u, -, rfl⟩, z, ⟨w, rfl⟩, rfl⟩ := ha
  rw [Subsingleton.elim u 0, Subsingleton.elim w 0, map_zero, map_zero, add_zero]

/-- **A capped Lagrangian cobordism is an integral homology sphere.** -/
theorem IsCappedBy.isIntegralHomologySphere {M : Cobordism 0 0}
    {N : BordismB.ClosedOrientedManifold 3} (h : M.IsCappedBy N) (hM : M.IsLagrangian) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier := by
  obtain ⟨i, j, hi, hj, hu, hb, hs, -⟩ := h
  obtain ⟨J, hJ⟩ := M.exists_isSeamGluing_of_capping hi hj hu hb hs
  have := M.connectedSpace
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    hJ.connectedSpace, subsingleton_of_forall_eq 0 fun x => ?_⟩
  have hA : Subsingleton (integralH1 M.carrier) := hM.subsingleton_firstHomology
  have hB : Subsingleton (integralH1 standardCube) := subsingleton_firstHomology_cube
  obtain ⟨u, v, e⟩ := hJ.exists_add_eq x
  rw [← e, Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, add_zero]

end FiniteTypeFoundations.Cobordism

end
