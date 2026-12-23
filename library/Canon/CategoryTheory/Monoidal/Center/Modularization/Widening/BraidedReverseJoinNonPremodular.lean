import Canon.CategoryTheory.Monoidal.Center.Modularization
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.ModularizationWidening.BraidedReverseJoin

/-- `Type` admits no preadditive structure: a zero map `PUnit ⟶ PEmpty` would give a point of
`PEmpty`.
See more: Müger, On the structure of modular categories, §5.1, unnumbered, p.15-16.

Catalogue: qt-con-the-subcategory-e-of-z1-c-generated-by-c-and-its-reverse. -/
theorem isEmpty_preadditive_type : IsEmpty (Preadditive (Type)) :=
  ⟨fun h => by
    let _ := h
    exact PEmpty.elim ((0 : (PUnit.{1} : Type) ⟶ (PEmpty.{1} : Type)) PUnit.unit)⟩

/-- `I(Bool) = (Bool, c(Bool, ·))` lies in `E ⊂ Z₁(Type)`.
See more: Müger, On the structure of modular categories, §5.1, unnumbered, p.15-16.

Catalogue: qt-con-the-subcategory-e-of-z1-c-generated-by-c-and-its-reverse. -/
theorem braidedReverseJoin_ofBraided_bool :
    Center.braidedReverseJoin Type ((Center.ofBraided Type).obj Bool) :=
  (le_sInf fun _ hP => hP.1 : (Center.ofBraided Type).essImage ≤ Center.braidedReverseJoin Type)
    _ (Functor.obj_mem_essImage _ Bool)

/-- `Ĩ(Unit) = (Unit, c(·, Unit)⁻¹)` lies in `E ⊂ Z₁(Type)`.
See more: Müger, On the structure of modular categories, §5.1, unnumbered, p.15-16.

Catalogue: qt-con-the-subcategory-e-of-z1-c-generated-by-c-and-its-reverse. -/
theorem braidedReverseJoin_ofReverseBraided_unit :
    Center.braidedReverseJoin Type ((Center.ofReverseBraided Type).obj Unit) :=
  (le_sInf fun _ hP => hP.2.1 :
      (Center.ofReverseBraided Type).essImage ≤ Center.braidedReverseJoin Type)
    _ (Functor.obj_mem_essImage _ Unit)

/-- The widening: for `C = Type`, which admits no preadditive structure and so is not
premodular, `E = I(C) ∨ Ĩ(C̃)` is defined, holds `I(Bool)` and `Ĩ(Unit)`, and the category
`Center.BraidedReverseJoin Type` is nonempty.
See more: Müger, On the structure of modular categories, §5.1, unnumbered, p.15-16.
Catalogue: qt-con-the-subcategory-e-of-z1-c-generated-by-c-and-its-reverse. -/
theorem braidedReverseJoin_type_of_isEmpty_preadditive :
    Center.braidedReverseJoin Type ((Center.ofBraided Type).obj Bool) ∧
      Center.braidedReverseJoin Type ((Center.ofReverseBraided Type).obj Unit) ∧
      Nonempty (Center.BraidedReverseJoin Type) ∧
      IsEmpty (Preadditive (Type)) :=
  ⟨braidedReverseJoin_ofBraided_bool, braidedReverseJoin_ofReverseBraided_unit,
    ⟨⟨(Center.ofBraided Type).obj Bool, braidedReverseJoin_ofBraided_bool⟩⟩,
    isEmpty_preadditive_type⟩

end CategoryTheory.ModularizationWidening.BraidedReverseJoin
