/-
The part of an encircling picture outside the model cube.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.Export.CGP.TwistWallWitness
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# Encircling pictures outside the cube

Every ribbon graph of space has an image in the standard chart.  An encircling picture has a
point over every point of the graph whose chart is outside the open cube.

## Main results

* `Export.exists_isImageUnder_modelChart`: the image in the standard chart exists.
* `Export.IsEncirclingPicture.exists_strand`: the picture contains the charted points outside.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The standard chart as a linear automorphism of space. -/
def modelChartEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := modelChart
      invFun := fun p => !₂[4 / 3 * p 0, 4 / 3 * p 1, 3 / 2 * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [modelChart, mul_add]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [modelChart, mul_left_comm]
      left_inv := fun p => by ext i; fin_cases i <;> simp [modelChart] <;> ring
      right_inv := fun p => by ext i; fin_cases i <;> simp [modelChart] <;> ring }

/-- The standard chart preserves the orientation of space. -/
theorem preserves_modelChartEquiv :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      modelChartEquiv := by
  rw [Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, modelChartEquiv, modelChart]

/-- Every ribbon graph of space has an image in the standard chart, on the image of its
points. -/
theorem exists_isImageUnder_modelChart
    (T : InManifold C (Manifold.Orientation.euclidean 3)) :
    ∃ T', IsImageUnder modelChart T T' ∧ T'.support = modelChart '' T.support :=
  ⟨T.mapDiffeomorph modelChartEquiv.toDiffeomorph preserves_modelChartEquiv, ⟨rfl, rfl⟩,
    T.mapDiffeomorph_support _ _⟩

variable {o : Bool} {U : C} {s : List (C × Bool)}
  {R S : InManifold C (Manifold.Orientation.euclidean 3)}

/-- Outside the open cube the picture passes through every charted point of a strand. -/
theorem IsEncirclingPicture.exists_strand (h : IsEncirclingPicture o U s R S)
    {z : Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ R.strands) (hout : modelChart z.1 ∉ openModelCube) :
    ∃ z' ∈ S.strands, z'.1 = modelChart z.1 ∧ z'.2.2.2 = z.2.2.2 := by
  obtain ⟨-, ⟨R', hR', hpart⟩, -⟩ := h
  have hmem := hR'.1.ge ⟨z, hz, rfl⟩
  exact ⟨_, ((Set.ext_iff.1 (congrArg Prod.fst hpart) _).2 ⟨hmem, hout⟩).1, rfl, rfl⟩

end Export

end
