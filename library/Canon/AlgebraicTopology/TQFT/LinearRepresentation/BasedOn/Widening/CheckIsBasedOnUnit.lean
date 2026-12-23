import Canon.AlgebraicTopology.TQFT.LinearRepresentation.BasedOn


noncomputable section

universe v u₁ v₁

namespace CategoryTheory.LinearRepresentation

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

variable {K : Type v} [Field K] {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
  [SymmetricCategory V]

theorem isBasedOn_unit (Z : LinearRepresentation K V) :
    IsBasedOn Z (λ_ (𝟙_ V)).hom (𝟙 (𝟙_ V)) (𝟙 (𝟙_ V)) K LinearMap.id := by
  have key : μ Z.toFunctor (𝟙_ V) (𝟙_ V) ≫ Z.toFunctor.map (λ_ (𝟙_ V)).hom ≫ η Z.toFunctor =
      (η Z.toFunctor ⊗ₘ η Z.toFunctor) ≫ (λ_ (𝟙_ (ModuleCat.{v} K))).hom := by
    rw [Functor.Monoidal.map_leftUnitor]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← leftUnitor_naturality, tensorHom_def, Category.assoc]
  refine ⟨(Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv, fun x y => ?_, ?_,
    fun x => ?_⟩
  · change ((μ Z.toFunctor _ _ ≫ Z.toFunctor.map (λ_ (𝟙_ V)).hom) ≫ η Z.toFunctor).hom
      (x ⊗ₜ[K] y) = (η Z.toFunctor).hom x * (η Z.toFunctor).hom y
    rw [Category.assoc, key]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
  · change ((ε Z.toFunctor ≫ Z.toFunctor.map (𝟙 (𝟙_ V))) ≫ η Z.toFunctor).hom (1 : K) = 1
    rw [Functor.map_id, Category.comp_id, Functor.Monoidal.ε_η]
    rfl
  · change (η Z.toFunctor).hom x = (Z.toFunctor.map (𝟙 (𝟙_ V)) ≫ η Z.toFunctor).hom x
    rw [Functor.map_id, Category.id_comp]

end CategoryTheory.LinearRepresentation
