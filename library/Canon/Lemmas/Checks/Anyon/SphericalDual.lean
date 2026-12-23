/-
The unitary duals of a simple object are its duals for the spherical structure.
-/
import Canon.Lemmas.Checks.UnitaryDual
import Canon.Lemmas.StringNet.UnitaryDimension
import Canon.TensorCat.UnitarySpherical

/-!
# Unitary duals and the spherical structure

kong-anyon-condensation-tensor p. 42 takes a right dual of an object of a unitary fusion category,
with evaluation `d` and coevaluation `b`, and makes it a left dual by the adjoints of `b` and `d`;
the category has one spherical structure, for which the dimensions are positive.

* `Checks.SphericalDual.sphericalDual`: such a dual of a simple object is a unitary dual, and its
  dimension is the one of the spherical structure (`dim_sphericalDual`).
* `Checks.SphericalDual.exists_iso`: every unitary dual is this one, up to a unitary isomorphism.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon

namespace Checks.SphericalDual

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitarySphericalFusion C]

/-- **The dual of the spherical structure.**  The right dual of a simple object, with the adjoints
of its evaluation and coevaluation as a left dual, is a unitary dual. -/
noncomputable def sphericalDual (a : C) [Simple a] : UnitaryDual a where
  dual := aᘁ
  coev := η_ a (aᘁ : C)
  coev' := dagger (ε_ a (aᘁ : C))
  zigzag := by
    rw [dagger_dagger]
    exact ExactPairing.evaluation_coevaluation a (aᘁ : C)
  zigzag_dual := by
    rw [dagger_dagger]
    exact ExactPairing.coevaluation_evaluation a (aᘁ : C)
  balanced := by
    have h := IsSpherical.leftTrace_eq_rightTrace (𝟙 a)
    rw [PivotalCategoryB.leftTrace, PivotalCategoryB.rightTrace, Category.comp_id,
      Category.id_comp, ← IsUnitarySphericalFusion.dagger_coevaluation] at h
    rw [← h, dagger_dagger, StringNet.dagger_evaluation IsUnitarySphericalFusion.isUnitaryPivotal]
    exact (Category.assoc _ _ _).symm

/-- Its dimension is the dimension of the spherical structure. -/
theorem dim_sphericalDual (a : C) [Simple a] :
    ((sphericalDual a).dim : ℂ) = PivotalCategoryB.scalarDim ℂ a := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  rw [← UnitaryDual.coev_comp_dagger, comp_dagger_eq_daggerInner_smul,
    StringNet.scalarDim_eq_daggerInner IsUnitarySphericalFusion.isUnitaryPivotal]
  rfl

/-- **Every unitary dual is the one of the spherical structure**, up to a unitary isomorphism. -/
theorem exists_iso {a : C} [Simple a] (p : UnitaryDual a) :
    ∃ u : (aᘁ : C) ≅ p.dual, dagger u.hom = u.inv ∧ η_ a (aᘁ : C) ≫ a ◁ u.hom = p.coev ∧
      dagger (ε_ a (aᘁ : C)) ≫ u.hom ▷ a = p.coev' := by
  obtain ⟨u, hu, h, h'⟩ := Checks.UnitaryDual.exists_iso (sphericalDual a) p
  exact ⟨u, hu, (h' u.hom).2 rfl, h⟩

end Checks.SphericalDual
