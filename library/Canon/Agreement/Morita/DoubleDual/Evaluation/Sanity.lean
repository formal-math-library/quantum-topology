/-
Tests for the evaluation action.
-/
import Canon.Agreement.Morita.DoubleDual.Evaluation
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Tests for evaluation

* An endofunctor acts by its values, a morphism by its components, with identity constraints and
  faithfully on morphisms.
* Examples: right multiplications, in a monoidal category and in the rational vector spaces; the
  composite of those by a plane and a space of dimension three has value of dimension six.
-/

namespace RefAgreement.DoubleDualSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂ v u

section Evaluation

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- A module endofunctor acts on an object by its value there. -/
theorem actionObj_evaluation (F : ModuleEnd k C M) (m : M) :
    letI := evaluationAction k C M
    F ⊙ₗ m = F.toFunctor.obj m :=
  rfl

/-- A module endofunctor acts on a morphism by its value, and a morphism of module endofunctors
acts by its component. -/
theorem actionHom_evaluation {F G : ModuleEnd k C M} (ν : F ⟶ G) {m m' : M} (g : m ⟶ m') :
    letI := evaluationAction k C M
    F ⊴ₗ g = F.toFunctor.map g ∧ ν ⊵ₗ m = (ModuleEnd.natTrans ν).app m :=
  ⟨rfl, rfl⟩

/-- The constraints of the evaluation action are identities. -/
theorem constraints_evaluation (F G : ModuleEnd k C M) (m : M) :
    letI := evaluationAction k C M
    (αₗ F G m).hom = 𝟙 (F.toFunctor.obj (G.toFunctor.obj m)) ∧
      (λₗ[ModuleEnd k C M] m).hom = 𝟙 m :=
  ⟨rfl, rfl⟩

/-- Two morphisms of module endofunctors that act equally on every object are equal. -/
theorem faithful_evaluation {F G : ModuleEnd k C M} (ν ν' : F ⟶ G)
    (h : letI := evaluationAction k C M
      ∀ m : M, ν ⊵ₗ m = ν' ⊵ₗ m) : ν = ν' :=
  ModuleEnd.hom_ext h

end Evaluation

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Example. For a monoidal category acting on itself the endofunctor of right multiplication
by `Z` acts on `W` as `W ⊗ Z`, and by `g ▷ Z` on a morphism `g`. -/
theorem evaluation_regular [∀ Z : C, PreservesFiniteColimits (tensorRight Z)] (Z W : C)
    {W' : C} (g : W ⟶ W') :
    letI := evaluationAction k C C
    rightMul k C Z ⊙ₗ W = W ⊗ Z ∧ rightMul k C Z ⊴ₗ g = g ▷ Z :=
  ⟨rfl, rfl⟩

/-- In a tensor product of two right multiplications the second factor acts first. -/
theorem evaluation_regular_tensor [∀ Z : C, PreservesFiniteColimits (tensorRight Z)]
    (A B W : C) :
    letI := evaluationAction k C C
    (rightMul k C A ⊗ rightMul k C B) ⊙ₗ W = (W ⊗ B) ⊗ A :=
  rfl

end Regular

section Vec

/-- Tensoring with a rational vector space is right exact. -/
theorem preservesFiniteColimits_tensorRight_vec (Z : FGModuleCat.{0} ℚ) :
    PreservesFiniteColimits (tensorRight Z) := by
  obtain ⟨hr⟩ := (fgModuleCat_isMultitensor (k := ℚ)).rigid
  exact preservesFiniteColimits_tensorRight Z

/-- Composition of two right multiplications by spaces of dimensions two and three acts on the
line as a space of dimension six. -/
theorem finrank_evaluation_vec :
    haveI := fgModuleCat_isMultitensor (k := ℚ)
    haveI : ∀ Z : FGModuleCat.{0} ℚ, PreservesFiniteColimits (tensorRight Z) :=
      preservesFiniteColimits_tensorRight_vec
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    Module.finrank ℚ ↥((rightMul ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ (Fin 2 → ℚ)) ⊗
      rightMul ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.of ℚ (Fin 3 → ℚ))) ⊙ₗ
        𝟙_ (FGModuleCat.{0} ℚ)) = 6 := by
  change Module.finrank ℚ (TensorProduct ℚ (TensorProduct ℚ ℚ (Fin 3 → ℚ)) (Fin 2 → ℚ)) = 6
  simp

/-- The unit endofunctor fixes the vectors of the rational line: the constraint that identifies
its value there with the line sends `1` to `1`. -/
theorem unit_constraint_vec_apply :
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    (λₗ[ModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)]
      (𝟙_ (FGModuleCat.{0} ℚ))).hom.hom (1 : ℚ) = (1 : ℚ) :=
  rfl

end Vec

end RefAgreement.DoubleDualSanity
