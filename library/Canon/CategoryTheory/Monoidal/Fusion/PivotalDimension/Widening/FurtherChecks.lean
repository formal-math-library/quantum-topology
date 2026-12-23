import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension

noncomputable section

namespace CategoryTheory.PivotalDimensionFurtherChecks

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- The right quantum trace with the arrows as the print labels them: `coev_{*V}`, `id ⊗ a`,
`ev_{**V}`, the left-dual (EGNO) structure maps of `*V` and `**V`, which are Mathlib's right-dual
maps `η_ (ᘁV) (ᘁV)ᘁ` and `ε_ (ᘁ(ᘁV)) (ᘁ(ᘁV))ᘁ` (Mathlib's right dual of `ᘁW` is `W`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 4.7.1, (4.9), p. 74.
Catalogue: qt-def-categorical-quantum-trace. -/
theorem rightQuantumTrace_eq_printed_labels {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)]
    (a : V ⟶ ᘁ(ᘁV)) :
    MonoidalCategory.rightQuantumTrace a =
      η_ (ᘁV) (ᘁV)ᘁ ≫ (ᘁV) ◁ a ≫ ε_ (ᘁ(ᘁV)) (ᘁ(ᘁV))ᘁ :=
  rfl

/-- EGNO Proposition 4.7.3(1): `Tr_L(a) = Tr_R(a*)` for `a : V → V**`, where the adjoint mate
`a* : V*** → V*` is a morphism `W → **W` for `W = V***` (Mathlib: `ᘁ(Vᘁᘁᘁ) = Vᘁᘁ`,
`ᘁ(ᘁ(Vᘁᘁᘁ)) = Vᘁ`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Proposition 4.7.3(1), p. 74.
Catalogue: qt-def-categorical-quantum-trace. -/
theorem leftQuantumTrace_eq_rightQuantumTrace_rightAdjointMate {V : C} [HasRightDual V]
    [HasRightDual Vᘁ] [HasRightDual (Vᘁ)ᘁ] (a : V ⟶ (Vᘁ)ᘁ) :
    MonoidalCategory.leftQuantumTrace a =
      @MonoidalCategory.rightQuantumTrace C _ _ ((Vᘁ)ᘁ)ᘁ hasLeftDualRightDual
        (hasLeftDualRightDual (X := Vᘁ)) (rightAdjointMate a) := by
  change η_ V Vᘁ ≫ a ▷ Vᘁ ≫ ε_ Vᘁ (Vᘁ)ᘁ =
    η_ ((Vᘁ)ᘁ) ((Vᘁ)ᘁ)ᘁ ≫ (Vᘁ)ᘁ ◁ rightAdjointMate a ≫ ε_ Vᘁ (Vᘁ)ᘁ
  rw [reassoc_of% coevaluation_comp_rightAdjointMate a]

end CategoryTheory.PivotalDimensionFurtherChecks
