import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a a' : B}

/-- A right adjoint (right dual) of a 1-arrow `b : a ⟶ a'` of a bicategory: a 1-arrow
`right : a' ⟶ a` with an adjunction `b ⊣ right`, that is, a unit `𝟙 a ⟶ b ≫ right` and a counit
`right ≫ b ⟶ 𝟙 a'` satisfying the two triangle identities. Composition is written in diagrammatic
order, so `b ≫ right` is `b` followed by `right`. The same data exhibit `b` as a left adjoint of
`right`, and make `(b, right)` an adjoint pair. This is Mathlib's `Bicategory.RightAdjoint`.
See more: rouquier-2-kac-moody p.10
See more: schommer-pries-thesis-2d-extended-tqft p.290
See more: lurie-classification-tft-cobordism-hypothesis p.39 -/
abbrev RightDual (b : a ⟶ a') : Type _ :=
  Bicategory.RightAdjoint b

end CategoryTheory.Bicategory
