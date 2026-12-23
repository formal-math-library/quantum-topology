/-
The double dual theorem: proof.
-/
import Canon.Agreement.Morita.DoubleDual.Statements
import Canon.Lemmas.Agreement.Morita.DoubleDualEquivalence
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Proof of the double dual theorem

* `RefAgreement.doubleDual_proved`.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace RefAgreement

/-- For a fusion category and an indecomposable semisimple module category, the canonical functor
to the double dual is a tensor equivalence.

Route: EGNO Theorem 7.12.11. Faithfulness: morphisms acting equally on `M` are equal, the unit
`𝟙 ⟶ Hom(m, m)` being split mono at a nonzero `m`
(`TensorCat.DoubleCentralizer.exists_retraction_unit`, `TensorCat.DoubleCentralizer.hom_ext`).
The published proof identifies the double dual through bimodules over the algebra `Hom(m, m)`;
here fullness and essential surjectivity are shown directly with the module endofunctors
`Hom(m, -) ⊙ₗ n`: `TensorCat.DoubleCentralizer.exists_eq_actionHomLeft` and
`RefAgreement.Morita.exists_action_iso`. An equivalence is exact. That linear endofunctors of
`M` are right exact is `TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite`. -/
theorem doubleDual_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
    [IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]
    (hM : IsIndecomposableModuleCategory C M) :
    (∀ F : M ⥤ M, F.Additive → F.Linear k → PreservesFiniteColimits F) ∧
      IsTensorFunctor k (canonicalFunctor k C M).1 ∧ (canonicalFunctor k C M).1.IsEquivalence :=
  ⟨fun F _ _ => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k F,
    isTensorFunctor_and_isEquivalence_canonicalFunctor k C M hM⟩

end RefAgreement
