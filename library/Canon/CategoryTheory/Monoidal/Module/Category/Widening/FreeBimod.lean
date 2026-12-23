import Canon.CategoryTheory.Monoidal.Module.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.FreeBimodWidening

open MonoidalCategory

theorem not_nonempty_preadditive_type : ¬ Nonempty (Preadditive (Type)) := by
  rintro ⟨_⟩
  exact ((0 : (PUnit : Type) ⟶ PEmpty) PUnit.unit).elim

noncomputable abbrev natMon : Mon (Type) := MonTypeEquivalenceMon.inverse.obj (MonCat.of ℕ)

abbrev boolCentral : Center (Type) := (Center.ofBraided (Type)).obj Bool

theorem freeBimod_actLeft_apply :
    (Center.freeBimod boolCentral natMon).actLeft
      (show ℕ × (Bool × ℕ) from (2, (true, 3))) = (show Bool × ℕ from (true, 6)) :=
  rfl

theorem freeBimod_actRight_apply :
    (Center.freeBimod boolCentral natMon).actRight
      (show (Bool × ℕ) × ℕ from ((false, 5), 7)) = (show Bool × ℕ from (false, 35)) :=
  rfl

theorem freeBimod_widening :
    ¬ Nonempty (Preadditive (Type)) ∧
      (Center.freeBimod boolCentral natMon).actLeft
        (show ℕ × (Bool × ℕ) from (2, (true, 3))) = (show Bool × ℕ from (true, 6)) ∧
      (Center.freeBimod boolCentral natMon).actRight
        (show (Bool × ℕ) × ℕ from ((false, 5), 7)) = (show Bool × ℕ from (false, 35)) :=
  ⟨not_nonempty_preadditive_type, freeBimod_actLeft_apply, freeBimod_actRight_apply⟩

end CategoryTheory.FreeBimodWidening
