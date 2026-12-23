/-
Criteria for FC type.
-/
import Canon.Coxeter.ArtinTypes

/-!
# Criteria for FC type

A Coxeter matrix with finite Coxeter group is of FC type, and a set of generators with finite
entries whose images in some quotient generate an infinite subgroup shows that a matrix is not
of FC type.

## Main results

* `CoxeterMatrix.isOfFCType_of_finite`: spherical type implies FC type.
* `CoxeterMatrix.not_isOfFCType_of_infinite_image`: the test for failing FC type on any subset.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- A Coxeter matrix with a finite Coxeter group is of FC type. -/
theorem isOfFCType_of_finite [Finite M.Group] : M.IsOfFCType := fun _ _ => inferInstance

/-- A set of generators with finite entries which generates an infinite subgroup of some group in
which the relations hold shows that the matrix is not of FC type. -/
theorem not_isOfFCType_of_infinite_image {G : Type*} [Group G] {f : B → G}
    (hf : M.IsLiftable f) {T : Set B} (hT : ∀ s ∈ T, ∀ t ∈ T, M s t ≠ 0)
    (hinf : Infinite (Subgroup.closure (f '' T))) : ¬ M.IsOfFCType := fun h => by
  have := h T hT
  have hmap : (M.toCoxeterSystem.parabolicSubgroup T).map (M.toCoxeterSystem.lift ⟨f, hf⟩) =
      Subgroup.closure (f '' T) := by
    rw [CoxeterSystem.parabolicSubgroup, MonoidHom.map_closure, Set.image_image]
    simp only [CoxeterSystem.lift_apply_simple]
  have hfin : Finite ((M.toCoxeterSystem.parabolicSubgroup T).map
      (M.toCoxeterSystem.lift ⟨f, hf⟩)) :=
    Finite.of_surjective _ ((M.toCoxeterSystem.lift ⟨f, hf⟩).subgroupMap_surjective
      (M.toCoxeterSystem.parabolicSubgroup T))
  rw [hmap] at hfin
  exact not_finite (Subgroup.closure (f '' T))

end CoxeterMatrix
