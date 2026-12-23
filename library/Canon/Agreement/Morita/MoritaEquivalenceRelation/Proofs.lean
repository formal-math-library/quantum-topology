/-
Morita equivalence of fusion categories is an equivalence relation: proof.
-/
import Canon.Agreement.Morita.MoritaEquivalenceRelation.Statements
import Canon.Lemmas.Agreement.Morita.IndecomposableMorita
import Canon.Lemmas.TensorCat.MoritaEquivalence

/-!
# Proof that Morita equivalence is an equivalence relation

* `RefAgreement.moritaEquivalenceRelation_proved`.
-/

universe v₁ u₁ v₂ u₂ v₃ u₃

namespace RefAgreement

open CategoryTheory MonoidalCategory TensorCat

/-- Morita equivalence of fusion categories is given by indecomposable semisimple module
categories and is an equivalence relation.

Route: EGNO Proposition 7.12.18. Reflexivity is its regular module category
(`TensorCat.IsMoritaEquivalent.refl_of_isFusion`). Transitivity is the proof of the source, an
algebra among the bimodules over an algebra being an algebra of the category
(`TensorCat.IsMoritaEquivalent.trans`), over Ostrik's theorem
(`TensorCat.IsMoritaEquivalent.exists_isSpecialFrobenius`). Smallness of `k` is the bijection of
the definition of a fusion category between `k` and the endomorphisms of the unit object.
Departure: symmetry, which the source
takes from the double dual theorem, is proved over the same theorem of Ostrik
(`TensorCat.IsMoritaEquivalent.symm`). The remark that exact module categories of fusion
categories are the semisimple ones, and indecomposable when the dual has simple unit, is
`RefAgreement.Morita.isMoritaEquivalent_iff_exists_indecomposable`. -/
theorem moritaEquivalenceRelation_proved :
    (∀ (k : Type v₃) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
      (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D],
      (IsMoritaEquivalent k C D ↔
          ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
            (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
            IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
              IsTensorEquivalent k D (oppositeDualCat k C M)) ∧
        IsMoritaEquivalent k C C ∧
        (IsMoritaEquivalent k C D → IsMoritaEquivalent k D C) ∧
        Small.{v₁} k) ∧
    ∀ (k : Type v₁) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
      (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
      (E : Type u₃) [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [MonoidalPreadditive E] [MonoidalLinear k E] [IsFusion k E],
      IsMoritaEquivalent k C D → IsMoritaEquivalent k D E → IsMoritaEquivalent k C E :=
  ⟨fun k _ _ _ C _ _ _ _ _ _ _ D _ _ _ _ _ _ _ =>
      ⟨RefAgreement.Morita.isMoritaEquivalent_iff_exists_indecomposable k C D,
        IsMoritaEquivalent.refl_of_isFusion k C, fun h => h.symm,
        small_of_injective (IsFusion.unit_end (k := k) (C := C)).1⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => h.trans h'⟩

end RefAgreement
