/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionAction
import Canon.Lemmas.ClassicalLanglands.TopForm.Dual
import Canon.Lemmas.SatakeTheory.RankOne.ScalarExtension

/-!
# The tensor product of the differential operators with the dual of the canonical bundle

The tensor product `D_X ⊗_{O_X} ω_X⁻¹` is taken for the action of functions on `D_X` from the
right. It is a sheaf of left `D_X`-modules through multiplication from the left on `D_X`. The
multiplication from the right becomes a second left action: a function `b` takes `P ⊗ l` to
`P ⊗ b l` and a vector field `θ` takes it to `P ⊗ θ l - P θ ⊗ l`.

## Main definitions

* `ClassicalLanglands.operatorsTensorDual X`: the sheaf of left `D_X`-modules `D_X ⊗ ω_X⁻¹`.
* `ClassicalLanglands.operatorTmul`: its sections `P ⊗ l`.
* `ClassicalLanglands.IsSideChange`: the second left action.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The differential operators, with the operators acting from the left and the functions from the
right, by multiplication. -/
abbrev operatorsOverFunctions :
    RelativeBimodule (𝟙 X.left.toTopCat) (differentialOperatorSheaf X).obj
      X.left.ringCatSheaf.obj :=
  SatakeTheory.RankOne.scalarBimodule (structureToDifferentialOperatorSheaf X)

/-- The tensor product `D_X ⊗_{O_X} ω_X⁻¹`, functions acting on `D_X` by multiplication from the
right, as a sheaf of left `D_X`-modules.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I (Spring 2024), Lecture 11, Construction 3.1, Corollary
3.6, Remark 3.7; Mustaţă, D-modules and singularities (lecture notes, Winter 2023), Remark 3.62 -/
def operatorsTensorDual : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (operatorsOverFunctions X).sheafTensorOnSheaves.obj (Scheme.Modules.dual (topFormSheaf X))

variable {X}

/-- The section `P ⊗ l` of `D_X ⊗ ω_X⁻¹`. -/
def operatorTmul {U : X.left.Opens} (P : differentialOperatorsOn X U) (l : FormDual X U) :
    (operatorsTensorDual X).val.obj (op U) :=
  (operatorsOverFunctions X).tensorSection (Scheme.Modules.dual (topFormSheaf X)) U
    ((operatorsOverFunctions X).tmul (M := (Scheme.Modules.dual (topFormSheaf X)).val)
      ⟨U, le_rfl⟩ P l)

/-- A second left action of `D_X` on `D_X ⊗ ω_X⁻¹` is the one obtained from multiplication from the
right on `D_X` if functions and vector fields act on the sections `P ⊗ l` by
`b (P ⊗ l) = P ⊗ b l` and `θ (P ⊗ l) = P ⊗ θ l - P θ ⊗ l`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Chen, Geometric Representation Theory I, Lecture 11 (Spring 2024), Remark 3.7 -/
structure IsSideChange
    (a : CommutingAction (differentialOperatorSheaf X) (operatorsTensorDual X)) : Prop where
  /-- Functions act on the second factor. -/
  function {U : X.left.Opens} (b : Γ(X.left, U)) (P : differentialOperatorsOn X U)
    (l : FormDual X U) : a.act U (mulOn X U b) (operatorTmul P l) = operatorTmul P (b • l)
  /-- Vector fields act by the Leibniz rule, on the first factor through minus multiplication from
  the right. -/
  vectorField {U : X.left.Opens} (θ : vectorFields X U) (P : differentialOperatorsOn X U)
    (l : FormDual X U) : a.act U θ.1 (operatorTmul P l) =
      operatorTmul P (l.lieDerivative θ) - operatorTmul (P * θ.1) l

end ClassicalLanglands
