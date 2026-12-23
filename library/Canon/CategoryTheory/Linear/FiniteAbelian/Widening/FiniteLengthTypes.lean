import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.CategoryTheory.Subobject.Types

namespace CategoryTheory.FiniteLengthTypes

open CategoryTheory Limits

theorem isFiniteLengthObject_bool : IsFiniteLengthObject (Bool : Type) := by
  let e := Types.subobjectEquivSet Bool
  refine ⟨(isArtinianObject_iff_not_strictAnti _).2 fun f hf => ?_,
    (isNoetherianObject_iff_not_strictMono _).2 fun f hf => ?_⟩
  · exact not_strictAnti_of_wellFoundedLT (e ∘ f) (e.strictMono.comp_strictAnti hf)
  · exact not_strictMono_of_wellFoundedGT (e ∘ f) (e.strictMono.comp hf)

theorem isEmpty_preadditive_type : IsEmpty (Preadditive (Type)) :=
  ⟨fun P => by
    let := P
    exact ((0 : (PUnit : Type) ⟶ (PEmpty : Type)) PUnit.unit).elim⟩

theorem not_linear_type (k : Type) [Field k] :
    ¬ ∃ P : Preadditive (Type), Nonempty (@Linear k _ (Type) _ P) :=
  fun ⟨P, _⟩ => isEmpty_preadditive_type.false P

end CategoryTheory.FiniteLengthTypes
