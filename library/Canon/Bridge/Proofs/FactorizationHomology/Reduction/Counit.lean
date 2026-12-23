/-
The counit of a coend algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# The counit of a coend algebra

* `FactorizationHomology.Bridge.exists_forall_counit_iff`: exactly one map of algebras to the
  unit evaluates each pair.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- A coend algebra has exactly one map of algebras to the unit which evaluates the pairs. -/
theorem exists_forall_counit_iff [∀ X : A, (tensorLeft X).IsLeftAdjoint]
    (F : BraidedCategory.CoendAlgebra A) :
    ∃ ε : F.toMon ⟶ Mon.trivial A, ∀ ε' : F.toMon ⟶ Mon.trivial A,
      (∀ (V : A) [HasRightDual V], F.ι V ≫ ε'.hom = ε_ V (Vᘁ : A)) ↔ ε' = ε := by
  refine ⟨(coendToOther F).counit, fun ε' => ⟨fun h => ?_, ?_⟩⟩
  · exact Mon.Hom.ext ((coendToOther F).isUniversal.hom_ext fun V _ =>
      (h V).trans ((coendToOther F).ι_counitHom V).symm)
  · rintro rfl
    exact fun V _ => (coendToOther F).ι_counitHom V

end FactorizationHomology.Bridge
