/-
The charts of the system of a triangulated bordism.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.OriginalTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.PushStep

/-!
# The charts of the system of a triangulated bordism

The chart of a tetrahedron is once differentiable on the closed model tetrahedron, with bijective
differentials, and a velocity read in the model is carried back to the velocity that it reads.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.contMDiffOn_orbifoldChart`: the charts are once differentiable.
* `FieldTheoryResults.Orbifold.Rigidity.bijective_mfderivWithin_orbifoldChart`: their differentials.
* `FieldTheoryResults.Orbifold.Rigidity.mfderiv_orbifoldChart_modelVector`: velocities are carried back.
-/

open Set Filter Function RibbonGraphB BordismB DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold ContDiff Topology
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates (closedTetrahedron)

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The linear part of the coordinates of the model, as an equivalence. -/
def modelVectorEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { modelVector.toLinearMap with
      invFun := revVector
      left_inv := revVector_modelVector
      right_inv := fun v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [revVector, modelVector_apply] <;> ring }

/-- The coordinates at the vertices `1, 2, 3` of a point of the model. -/
def cellOfModel (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  modelVectorEquiv.symm (p - (-1, 0, -1))

/-- The point of the model is read back. -/
theorem modelPoint_cellOfModel (p : ℝ × ℝ × ℝ) : modelPoint (cellOfModel p) = p := by
  show modelVectorEquiv (modelVectorEquiv.symm _) + _ = p
  simp

/-- The coordinates of a point are read back. -/
theorem cellOfModel_modelPoint (c : ℝ × ℝ × ℝ) : cellOfModel (modelPoint c) = c := by
  show modelVectorEquiv.symm (modelVectorEquiv c + _ - _) = c
  simp

/-- The derivative of the coordinates. -/
theorem hasFDerivAt_cellOfModel (p : ℝ × ℝ × ℝ) :
    HasFDerivAt cellOfModel ((modelVectorEquiv.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) p :=
  (modelVectorEquiv.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const _) :)

/-- The coordinates of a point of the closed model are those of a point of the closed cell. -/
theorem mapsTo_cellOfModel : MapsTo cellOfModel closedTetrahedron Dual.closedCell :=
  fun p hp i => by
  rw [← bary_modelPoint, modelPoint_cellOfModel]
  exact hp.1 _

/-- The open model tetrahedron is a neighbourhood of each of its points in space. -/
theorem closedTetrahedron_mem_nhds {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron) :
    closedTetrahedron ∈ 𝓝 p :=
  mem_of_superset (DualModel.isOpen_openTetrahedron.mem_nhds hp)
    fun q hq => ⟨fun i => (hq i).le, DualModel.sum_bary q⟩

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} (k : Fin (orbifoldSystem t).card)

/-- The chart is the parametrisation of the tetrahedron. -/
theorem chart_eq_cellPoint {p : ℝ × ℝ × ℝ} (hp : p ∈ closedTetrahedron) :
    (orbifoldSystem t).chart k p =
      Dual.cellPoint t.toTriangulation (orbifoldTet t k) (cellOfModel p) := by
  have h := chart_modelPoint k (Dual.cellPoint_mem (orbifoldTet t k) (cellOfModel p))
  rwa [Dual.cellCoord_cellPoint _ (mapsTo_cellOfModel hp), modelPoint_cellOfModel] at h

/-- **The charts are once differentiable** on the closed model tetrahedron. -/
theorem contMDiffOn_orbifoldChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 ((orbifoldSystem t).chart k) closedTetrahedron := by
  refine ((Dual.contMDiffOn_cellPoint t.isOfClass (orbifoldTet t k)).1.comp ?_
    mapsTo_cellOfModel).congr fun p hp => chart_eq_cellPoint k hp
  exact (modelVectorEquiv.symm.contDiff.comp
    (contDiff_id.sub contDiff_const)).contMDiff.contMDiffOn

/-- The differential of a chart. -/
theorem hasMFDerivWithinAt_orbifoldChart {p : ℝ × ℝ × ℝ} (hp : p ∈ closedTetrahedron) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((orbifoldSystem t).chart k)
      closedTetrahedron p
      ((Dual.cellFrame t.toTriangulation (orbifoldTet t k) (cellOfModel p)).comp
        (modelVectorEquiv.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) :=
  ((Dual.hasMFDerivWithinAt_cellPoint t.isOfClass (orbifoldTet t k) (mapsTo_cellOfModel hp)).comp p
    (hasFDerivAt_cellOfModel p).hasMFDerivAt.hasMFDerivWithinAt mapsTo_cellOfModel)
      |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hq => chart_eq_cellPoint k hq)
        (chart_eq_cellPoint k hp)

/-- **The differentials of the charts are bijective.** -/
theorem bijective_mfderivWithin_orbifoldChart {p : ℝ × ℝ × ℝ} (hp : p ∈ closedTetrahedron) :
    Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((orbifoldSystem t).chart k)
      closedTetrahedron p) := by
  rw [(hasMFDerivWithinAt_orbifoldChart k hp).mfderivWithin
    (uniqueDiffOn_closedTetrahedron p hp).uniqueMDiffWithinAt]
  exact (Dual.bijective_cellFrame t.isOfClass (orbifoldTet t k) (mapsTo_cellOfModel hp)).comp
    modelVectorEquiv.symm.bijective

/-- **Velocities read in the model are carried back** inside the tetrahedron. -/
theorem mfderiv_orbifoldChart_modelVector {x : W.carrier}
    (hx : x ∈ t.toTriangulation.simplex (orbifoldTet t k).1)
    (hp : modelPoint (Dual.cellCoord t.toTriangulation (orbifoldTet t k) x) ∈
      DualModel.openTetrahedron) (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((orbifoldSystem t).chart k)
      (modelPoint (Dual.cellCoord t.toTriangulation (orbifoldTet t k) x))
      (modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t k) ⟨x, v⟩)) :
        EuclideanSpace ℝ (Fin (2 + 1))) = v := by
  rw [((hasMFDerivWithinAt_orbifoldChart k (mem_of_mem_nhds (closedTetrahedron_mem_nhds hp))
    ).hasMFDerivAt (closedTetrahedron_mem_nhds hp)).mfderiv]
  show Dual.cellFrame _ _ (cellOfModel _)
    (modelVectorEquiv.symm (modelVectorEquiv (Dual.cellVelocity _ _ _))) = v
  rw [cellOfModel_modelPoint, ContinuousLinearEquiv.symm_apply_apply,
    Dual.cellFrame_cellVelocity t.isOfClass _ hx]

end FieldTheoryResults.Orbifold.Rigidity

end
