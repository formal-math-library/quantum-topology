import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStar
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.TensorCat.CStarModule

/-!
# The unit object acts on a C*-module category by a unitary equivalence

Reutter asks of a unitary module category over a unitary fusion category that it be a semisimple
C*-category and that acting with the unit object be an equivalence of `*`-categories. Both follow
from the laws of `TensorCat.IsCStarModuleCategory`: the morphism spaces carry C*-norms, and the
unit constraint identifies the action of the unit object with the identity functor unitarily.

## Main results

* `Checks.CStarUnitAction.isSemisimpleCStarCategory`: a C*-module category is a semisimple
  C*-category, with norms on its morphism spaces.
* `Checks.CStarUnitAction.exists_starInverse`: acting with the unit object is an equivalence of
  `*`-categories, with a linear quasi-inverse that commutes with the daggers.
-/

universe v₁ u₁ v₂ u₂

namespace Checks.CStarUnitAction

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C] [Preadditive M] [Linear ℂ M] [DaggerCategory M]

variable (C M) in
/-- A C*-module category is a semisimple C*-category: its morphism spaces carry complete
submultiplicative norms with the C*-identity, though only the two positivity laws are asked. -/
theorem isSemisimpleCStarCategory [h : IsCStarModuleCategory C M] :
    IsSemisimpleCStarCategory M :=
  have := h.toIsLocallyFinite
  have := h.finite_semisimple.2
  have : IsCStarCat M := ⟨h.eq_zero_of_dagger_comp_self, h.cstarPositive⟩
  IsSemisimpleCStarCategory.of_isCStarCat M

/-- Acting with an object of `C` on a C*-module category is a linear functor that commutes with
the daggers. -/
theorem isDaggerFunctor_actionLeft [h : IsCStarModuleCategory C M] (c : C) :
    (actionLeft M c).Additive ∧ (actionLeft M c).Linear ℂ ∧ IsDaggerFunctor (actionLeft M c) :=
  ⟨⟨fun {_ _ f g} => h.actionHomRight_add c f g⟩, ⟨fun {_ _} f r => h.actionHomRight_smul r c f⟩,
    fun m m' f => by
      have := h.dagger_actionHom (𝟙 c) f
      rw [dagger_id, id_actionHom, id_actionHom] at this
      exact this.symm⟩

variable (C M) in
/-- **Acting with the unit object is an equivalence of `*`-categories.** In a C*-module category
the action of the unit object has a linear quasi-inverse that commutes with the daggers, and both
composites are unitarily isomorphic to the identity functor. -/
theorem exists_starInverse [h : IsCStarModuleCategory C M] :
    ∃ (G : M ⥤ M) (η : 𝟭 M ≅ actionLeft M (𝟙_ C) ⋙ G) (ε : G ⋙ actionLeft M (𝟙_ C) ≅ 𝟭 M),
      G.Additive ∧ G.Linear ℂ ∧ IsDaggerFunctor G ∧
        (∀ m, dagger (η.hom.app m) = η.inv.app m) ∧
          ∀ m, dagger (ε.hom.app m) = ε.inv.app m := by
  refine ⟨𝟭 M, (actionUnitNatIso C M).symm, actionUnitNatIso C M, inferInstance, inferInstance,
    fun _ _ _ => rfl, fun m => ?_, h.dagger_actionUnitIso⟩
  change dagger (λₗ[C] m).inv = (λₗ[C] m).hom
  rw [← h.dagger_actionUnitIso, dagger_dagger]

end Checks.CStarUnitAction
