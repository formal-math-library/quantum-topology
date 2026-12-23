import Canon.Lemmas.Checks.ModuleCategory
import Canon.Lemmas.Checks.TensorCat.CStarUnitAction
import Canon.Lemmas.TensorCat.UnitaryRestrict

/-!
# Semisimple C*-categories with finitely many simple objects, and actions on them

In a semisimple C*-category an object is simple in the sense of subobjects exactly when its
endomorphisms are the scalars. If there are finitely many such objects up to isomorphism, the
category is a finite abelian category, and a bilinear action of a C*-fusion category that respects
the daggers and has a unitary associativity constraint makes it a C*-module category.

## Main results

* `ComparisonTheorems.CStarModule.simple_iff_bijective_algebraMap_end`: the two meanings of simple.
* `ComparisonTheorems.CStarModule.isFiniteAbelian_of_isSemisimpleCStarCategory`: the finite abelian
  category beneath a semisimple C*-category with finitely many simple objects.
* `ComparisonTheorems.CStarModule.isCStarModuleCategory_of_isSemisimpleCStarCategory`: the C*-module
  category.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
  DaggerCategory

namespace ComparisonTheorems.CStarModule

section Category

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
  [IsSemisimpleCStarCategory M]

/-- In a semisimple C*-category a non-zero morphism between objects whose endomorphisms are the
scalars is an isomorphism. -/
theorem isIso_of_scalar_end {S T : M} (hS : Function.Bijective (algebraMap ℂ (End S)))
    (hT : Function.Bijective (algebraMap ℂ (End T))) (f : S ⟶ T) (hf : f ≠ 0) : IsIso f :=
  isIso_of_ne_zero_of_scalar_end
    (fun _ _ g hg => IsCStarCategory.eq_zero_of_dagger_comp_self M g hg) hS hT f hf

/-- In a semisimple C*-category an object has exactly two subobjects, zero and itself, if and only
if its endomorphisms are the multiples of its identity and form a line. -/
theorem simple_iff_bijective_algebraMap_end (X : M) :
    Simple X ↔ Function.Bijective (algebraMap ℂ (End X)) := by
  have : IsLocallyFinite ℂ M := IsSemisimpleCStarCategory.isLocallyFinite M
  refine ⟨fun _ => IsLocallyFinite.bijective_algebraMap_end ℂ X, fun hX => ?_⟩
  refine SemisimpleAbelian.simple_of_schur
    (fun S : M => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_scalar_end hS hT f hf)
    (SemisimpleAbelian.exists_cover_of_forall_bicone
      (fun S : M => Function.Bijective (algebraMap ℂ (End S)))
      IsSemisimpleCStarCategory.exists_simples_biproduct) hX fun h0 => ?_
  exact id_ne_zero_of_bijective_algebraMap hX ((IsZero.iff_id_eq_zero X).1 h0)

variable (M) in
/-- A semisimple C*-category with finitely many simple objects up to isomorphism is a finite
abelian category. -/
theorem isFiniteAbelian_of_isSemisimpleCStarCategory {n : ℕ} (R : Fin n → M)
    (hR : ∀ X : M, Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ R i)) :
    IsFiniteAbelian ℂ M := by
  have h := IsSemisimpleCStarCategory.isLocallyFinite M
  have := IsSemisimpleCStarCategory.hasFiniteBiproducts (C := M)
  exact SemisimpleAbelian.isFiniteAbelian_of_schur ℂ
    (fun S : M => Function.Bijective (algebraMap ℂ (End S)))
    (fun hS hT f hf => isIso_of_scalar_end hS hT f hf) (fun S T _ _ => h.finite_hom S T)
    IsSemisimpleCStarCategory.exists_simples_biproduct R fun X hX => Or.inr (hR X hX)

end Category

section Module

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] [Preadditive M] [Linear ℂ M] [DaggerCategory M]

/-- A bilinear action of a C*-fusion category on a semisimple C*-category with finitely many simple
objects is a C*-module category as soon as it respects the daggers and has a unitary associativity
constraint. Neither exactness nor unitarity of the unit constraint has to be asked. -/
theorem isCStarModuleCategory_of_isSemisimpleCStarCategory [ActionLinear ℂ C M]
    [h : IsSemisimpleCStarCategory M] {n : ℕ} (R : Fin n → M)
    (hR : ∀ X : M, Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ R i))
    (hdagger : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g)
    (hassoc : ∀ (c c' : C) (m : M), dagger (αₗ c c' m).hom = (αₗ c c' m).inv) :
    IsCStarModuleCategory C M := by
  have hfin := isFiniteAbelian_of_isSemisimpleCStarCategory M R hR
  have : IsLocallyFinite ℂ C := IsMultitensor.toIsLocallyFinite
  have : IsLocallyFinite ℂ M := hfin.toIsLocallyFinite
  exact Checks.ModuleCategory.isCStarModuleCategory_iff.2
    ⟨isModuleCategory_of_isSemisimple ℂ C M,
      ⟨hfin, IsSemisimpleCStarCategory.isSemisimple M⟩,
      fun f hf => IsCStarCategory.eq_zero_of_dagger_comp_self M f hf, h.cstarPositive,
      hdagger, hassoc⟩

variable (C M) in
/-- A C*-module category has finitely many objects with scalar endomorphisms up to isomorphism. -/
theorem exists_scalar_simples [h : IsCStarModuleCategory C M] :
    ∃ (n : ℕ) (S : Fin n → M), (∀ i, Function.Bijective (algebraMap ℂ (End (S i)))) ∧
      ∀ X : M, Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i) := by
  have := Checks.CStarUnitAction.isSemisimpleCStarCategory C M
  obtain ⟨n, S, hS, hX⟩ := h.finite_semisimple.1.finite_simples
  exact ⟨n, S, fun i => (simple_iff_bijective_algebraMap_end _).1 (hS i),
    fun X h => hX X ((simple_iff_bijective_algebraMap_end X).2 h)⟩

end Module

end ComparisonTheorems.CStarModule
