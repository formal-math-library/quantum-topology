/-
Every cobordism between discs can be capped with a ball.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Capping.Positive
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family

/-!
# Capped cobordisms exist

Gluing a cobordism between discs to the cube along its boundary gives a closed orientable
topological 3-manifold.  By Moise it has a smooth structure, for which it is orientable; one of
the orientations is positive on a patch of the cobordism.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_isCappedBy`: every cobordism between discs can be capped.
-/

open AlgebraicTopology Set Topology TopManifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cobordism

open LocalDegree

/-- The cobordism glued to the cube is homeomorphic to a compact orientable smooth manifold. -/
theorem exists_smoothGluing (M : Cobordism 0 0) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (i : C(M.carrier, N)) (J : C(standardCube, N)),
      Nonempty (Manifold.Orientation (𝓡 3) N) ∧ IsSeamGluing M.param cubeParam i J := by
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  have hside : IsSeamSide cubeParam := cubeCobordism.isSeamSide_param_zero
  obtain ⟨P, _, jA, jB, h⟩ := exists_isSeamGluing M.isSeamSide_param_zero hside
  obtain ⟨hP, hPb⟩ := h.isTopologicalManifold
  have := h.compactSpace
  -- it has no boundary
  have hno : boundary 3 P = ∅ := by
    have hA : boundary 3 M.carrier = range M.param := M.range_param.symm
    have hB : boundary 3 standardCube = range cubeParam := range_cubeParam.symm
    rw [hPb, isTopologicalManifold_modelSurface_zero.2, compl_empty, image_univ, image_univ, hA,
      hB, sdiff_self, sdiff_self]
    simp
  have hch : ∀ x : P, ∃ e : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := by
    intro x
    rcases hP.exists_chart x with hx | ⟨Φ, hΦ, h0⟩
    · exact hx
    · exact absurd (hno.subset ⟨Φ, hΦ, h0⟩) (notMem_empty x)
  -- a smooth structure
  have := hP.t2Space
  have := hP.1
  obtain ⟨F, hF, hFcov, -⟩ := Manifold3.exists_smoothCharts_extend hch (P := ∅)
    (fun _ h => h.elim) (continuous_const (y := (0 : ℝ))) zero_lt_one
    fun _ h => (lt_irrefl _ h).elim
  obtain ⟨_, _, -⟩ := Manifold3.exists_chartedSpace_of_smoothCharts hF hFcov
  obtain ⟨o⟩ := h.nonempty_orientation ⟨M.orientation⟩ nonempty_orientation_standardCube
  have hor : Manifold.IsOrientableB (𝓡 3) P := by
    rw [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin]
    exact ⟨o⟩
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, jA, jB, hor,
    h⟩

/-- **Every cobordism between discs can be capped with a ball.** -/
theorem exists_isCappedBy (M : Cobordism 0 0) :
    ∃ N : BordismB.ClosedOrientedManifold 3, M.IsCappedBy N := by
  obtain ⟨N, _, _, _, _, _, i, J, ⟨o⟩, h⟩ := M.exists_smoothGluing
  obtain ⟨j, hi, hj, hu, hb, hs⟩ := exists_ball_of_isSeamGluing h
  obtain ⟨o', U, ψ, hψ, hpatch⟩ := M.exists_positive_patch o hi.injective
  exact ⟨{ carrier := N, orientation := o' }, i, j, hi, hj, hu, hb, hs, U, ψ, hψ, hpatch⟩

end FiniteTypeFoundations.Cobordism

end
