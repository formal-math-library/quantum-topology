import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety

namespace HigherDimensionWidening

open scoped Manifold

/-- The vector `e₀ = (1, 0, 0)` of `ℝ³` is not zero. -/
theorem single_zero_one_ne_zero : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
  fun h => by simp at h

/-- In `ℝ³`, modelled on itself, the fibre inclusion at `y` sends `e₀` to a point of the punctured
tangent bundle whose projection is `y`. -/
theorem proj_fibreInclusion (y : EuclideanSpace ℝ (Fin 3)) :
    PuncturedTangentBundle.proj (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (PuncturedTangentBundle.fibreInclusion y ⟨EuclideanSpace.single 0 1,
          single_zero_one_ne_zero⟩) = y :=
  rfl

/-- The punctured tangent bundle of `ℝ³`, modelled on itself, is inhabited. -/
theorem nonempty :
    Nonempty (PuncturedTangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  ⟨PuncturedTangentBundle.fibreInclusion 0 ⟨EuclideanSpace.single 0 1, single_zero_one_ne_zero⟩⟩

/-- The source's standing assumption fails at this instance: the model `ℝ³` does not have dimension
two, so the manifold is not a surface. -/
theorem finrank_ne_two : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 2 := by
  rw [finrank_euclideanSpace_fin]
  decide

/-- The printed case back: in `ℝ²`, modelled on itself (a surface, model of dimension two), the
fibre inclusion at `y` of `e₀` lies over `y`. -/
theorem printed_case (y : EuclideanSpace ℝ (Fin 2)) :
    PuncturedTangentBundle.proj (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (PuncturedTangentBundle.fibreInclusion y ⟨EuclideanSpace.single 0 1,
          fun h => by simp at h⟩) = y ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
  ⟨rfl, finrank_euclideanSpace_fin⟩

end HigherDimensionWidening
