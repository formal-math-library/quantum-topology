import Canon.CategoryTheory.Monoidal.Center.Modularization
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory.ModularizationWidening.Join

open MonoidalCategory

/-- `Type` admits no preadditive structure: a zero map `PUnit ⟶ PEmpty` would give a point of
`PEmpty`.
See more: Müger, On the structure of modular categories, §2.2, unnumbered (p. 6).

Catalogue: qt-def-join-k1-k2-of-two-full-subcategories. -/
theorem isEmpty_preadditive_type : IsEmpty (Preadditive (Type)) :=
  ⟨fun h => by
    let _ := h
    exact PEmpty.elim ((0 : (PUnit.{1} : Type) ⟶ (PEmpty.{1} : Type)) PUnit.unit)⟩

/-- The widening: in `Type`, which admits no preadditive structure (so no direct sums in
Müger's sense), the join of the properties `{Bool}` and `{Unit}` is defined and holds
`Bool ⊗ Unit`.
See more: Müger, On the structure of modular categories, §2.2, unnumbered (p. 6).
Catalogue: qt-def-join-k1-k2-of-two-full-subcategories. -/
theorem join_tensor_of_isEmpty_preadditive :
    ObjectProperty.join (fun X : Type => X = Bool) (fun X : Type => X = Unit) (Bool ⊗ Unit) ∧
      IsEmpty (Preadditive (Type)) := by
  refine ⟨?_, isEmpty_preadditive_type⟩
  have hle : (fun W => W = Bool ⊗ Unit : ObjectProperty Type) ≤
      ObjectProperty.join (fun X : Type => X = Bool) (fun X : Type => X = Unit) :=
    le_sInf fun P hP => by
      rintro W rfl
      have := hP.2.2.2.1
      exact ObjectProperty.prop_tensor (hP.1 _ rfl) (hP.2.1 _ rfl)
  exact hle _ rfl

end CategoryTheory.ModularizationWidening.Join
