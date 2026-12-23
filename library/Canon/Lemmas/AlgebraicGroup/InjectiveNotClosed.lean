/-
Morphisms of affine group schemes over the integers that are injective on points and are not closed
embeddings.
-/
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.PuncturedMuTwo

/-!
# Injective on points and not a closed embedding

Over the integers the group of the solutions `y` of `2y² = y` maps to the units by `y ↦ 1 - 4y`.
The map is injective on the points over every ring. It is not a closed embedding, since the unit
`-1` of `ℤ` is in its image over `ℚ` and not over `ℤ`.

* `AlgebraicGroup.PuncturedMuTwo.not_isClosedEmbedding_toUnitsHom`: the map to the units.
* `AlgebraicGroup.PuncturedMuTwo.not_isFaithful_scalarHom`: the representation on `ℤ` that it gives.
-/

namespace AlgebraicGroup.PuncturedMuTwo

open CategoryTheory AlgebraicGeometry.AffineGroupScheme

/-- The map `y ↦ 1 - 4y` from the solutions of `2y² = y` to the units is injective over every ring,
and it is not a closed embedding. -/
theorem not_isClosedEmbedding_toUnitsHom :
    (∀ R : CommAlgCat.{0} ℤ, Function.Injective (toUnitsHom.app R).hom) ∧
      ¬ IsClosedEmbedding toUnitsHom := by
  refine ⟨fun R => toUnits_injective, fun h => ?_⟩
  have hm : (-1 : ℚ) = ((-1 : ℤ) : ℚ) := by norm_num
  obtain ⟨x, hx⟩ := h.exists_app_eq
    (CommAlgCat.ofHom (Algebra.ofId ℤ ℚ) : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ ℚ)
    Int.cast_injective (-1 : ℤˣ) half (toUnits_half.trans (Units.ext hm))
  obtain rfl : x = 1 := eq_one_of_int x
  exact absurd ((map_one toUnits).symm.trans hx) (by decide)

/-- The representation on `ℤ` through `y ↦ 1 - 4y` of the group of the solutions of `2y² = y` is
injective on the points over every ring, and it is not faithful. -/
theorem not_isFaithful_scalarHom
    [(Module.generalLinearGroupFunctor ℤ ℤ ⋙ forget GrpCat).IsCorepresentable] :
    (∀ R : CommAlgCat.{0} ℤ, Function.Injective (scalarHom.app R).hom) ∧
      ¬ Representation.IsFaithful (G := functor) scalarHom := by
  refine ⟨injective_scalarHom_app, fun h => ?_⟩
  obtain ⟨x, hx⟩ := IsClosedEmbedding.exists_app_eq h
    (CommAlgCat.ofHom (Algebra.ofId ℤ ℚ) : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ ℚ)
    Int.cast_injective (Module.GeneralLinearBasis.homothety ℤ ℤ (-1)) half scalarHom_app_half
  obtain rfl : x = 1 := eq_one_of_int x
  have h1 : (1 : ℤˣ) = -1 := Module.GeneralLinearBasis.homothety_injective ℤ
    ((map_one (Module.GeneralLinearBasis.homothety ℤ ℤ)).trans ((map_one _).symm.trans hx))
  exact absurd h1 (by decide)

end AlgebraicGroup.PuncturedMuTwo
