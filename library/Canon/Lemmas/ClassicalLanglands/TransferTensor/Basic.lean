/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.TopForm.Dual
import Canon.Lemmas.FurtherNotions.TransferBimodule

/-!
# The transfer bimodule as a tensor product with the canonical bundles

For a morphism `f : Y ⟶ Y'` of smooth schemes the tensor product
`ω_Y ⊗_{O_Y} D_{Y→Y'} ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹` is a bimodule: the left action of `D_Y` on
`D_{Y→Y'}` becomes a right action through `ω_Y`, and the right action of `f⁻¹D_{Y'}` a left one
through `ω_{Y'}⁻¹`.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.restrictRight`: restriction of the right scalars.
* `ClassicalLanglands.formTransfer f`: the tensor product, as a sheaf of `O_Y`-modules.
* `ClassicalLanglands.formTransferTmul`: its sections `η ⊗ φ ⊗ l`.
* `ClassicalLanglands.FormTransferEquiv`: an identification of the tensor product with a bimodule,
  the actions being the changed ones.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

/-- A relative bimodule with its right scalars restricted along a map of presheaves of rings. -/
def RelativeBimodule.restrictRight {X Y : TopCat.{u}} {f : X ⟶ Y} {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}}
    {R R' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (ρ : R' ⟶ R) (T : RelativeBimodule f S R) :
    RelativeBimodule f S R' where
  carrier := T.carrier
  act {_ V} h := (T.act h).comp (RingHom.op (ρ.app (op V)).hom)
  act_map_left i h r t := T.act_map_left i h (ρ.app _ r) t
  act_map_right {_ V _} j h r t :=
    (congrArg (fun q => T.act h (MulOpposite.op q) t) (NatTrans.naturality_apply ρ j.op r)).trans
      (T.act_map_right j h (ρ.app (op V) r) t)

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

/-- The transfer bimodule `D_{Y→Y'}` as a bimodule over the functions of `Y` and of `Y'`. -/
abbrev transferOverStructure :
    RelativeBimodule f.left.base Y.left.ringCatSheaf.obj Y'.left.ringCatSheaf.obj :=
  (FurtherNotions.transferOverFunctions f).restrictRight (structureToDifferentialOperatorSheaf Y').hom

/-- The tensor product `ω_Y ⊗_{O_Y} D_{Y→Y'} ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules (draft v6, 2013/2017), Section 2.2 -/
def formTransfer : Y.left.Modules :=
  Scheme.Modules.tensorObj (topFormSheaf Y)
    ((transferOverStructure f).sheafTensorOnSheaves.obj (Scheme.Modules.dual (topFormSheaf Y')))

variable {f} {U : Y.left.Opens} {V : Y'.left.Opens}

/-- The section `η ⊗ φ ⊗ l` of the tensor product. -/
def formTransferTmul (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U)
    (φ : (functionSetting f).operators U) (l : FormDual Y' V) : Γ(formTransfer f, U) :=
  Scheme.Modules.tmul (M := topFormSheaf Y) η
    ((transferOverStructure f).tensorSection (Scheme.Modules.dual (topFormSheaf Y')) U
      ((transferOverStructure f).tmul (M := (Scheme.Modules.dual (topFormSheaf Y')).val)
        ⟨V, h⟩ φ l))

/-- The section of `f⁻¹D_{Y'}` over `U` given by an operator on an open around the image of `U`. -/
def operatorGerms (h : U ≤ f.left ⁻¹ᵁ V) (Q : differentialOperatorsOn Y' V) :
    (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U) :=
  toGerms (f := f.left.base) (P := (differentialOperatorSheaf Y').obj) h Q

variable (f) in
/-- The bimodules over `f⁻¹D_{Y'}`, acting from the left, and `D_Y`, acting from the right. -/
abbrev TransferBimodules : Type (u + 1) :=
  RelativeBimodule (𝟙 Y.left.toTopCat)
    (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj
    (differentialOperatorSheaf Y).obj

/-- An identification of `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` with the sheaf underlying a bimodule, the
left action of `D_Y` on `D_{Y→Y'}` being changed into a right one through `ω_Y`, and the right
action of `f⁻¹D_{Y'}` into a left one through `ω_{Y'}⁻¹`: a vector field `v` of `Y` and a vector
field `w` of `Y'` act by `(η ⊗ φ ⊗ l) v = -(v η ⊗ φ ⊗ l) - η ⊗ v φ ⊗ l` and
`w (η ⊗ φ ⊗ l) = η ⊗ φ ⊗ w l - η ⊗ φ w ⊗ l`.
Original citation: Hotta, Takeuchi, Tanisaki, D-Modules, Perverse Sheaves, and Representation Theory.
See more: Schapira, An introduction to D-modules (draft v6, 2013/2017), Section 2.2 -/
structure FormTransferEquiv (T : TransferBimodules f) where
  /-- The identification of the sections. -/
  equiv (U : Y.left.Opens) : Γ(formTransfer f, U) ≃+ T.carrier.obj (op U)
  /-- It commutes with restriction. -/
  map_restrict {U U' : Y.left.Opens} (i : U' ≤ U) (x : Γ(formTransfer f, U)) :
    equiv U' (Scheme.Modules.sectionRes _ i x) = T.res (homOfLE i) (equiv U x)
  /-- Functions of `Y` act on the first factor. -/
  act_function {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (a : Γ(Y.left, U)) (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (l : FormDual Y' V) :
    T.act (U := U) (V := U) le_rfl (MulOpposite.op (mulOn Y U a))
        (equiv U (formTransferTmul h η φ l)) =
      equiv U (formTransferTmul h (a • η) φ l)
  /-- Vector fields of `Y` act on the first two factors. -/
  act_vectorField {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (v : vectorFields Y U) (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (l : FormDual Y' V) :
    T.act (U := U) (V := U) le_rfl (MulOpposite.op v.1) (equiv U (formTransferTmul h η φ l)) =
      -equiv U (formTransferTmul h (TopForm.lieDerivative v η) φ l) -
        equiv U (formTransferTmul h η (transferLeftAction f U v.1 φ) l)
  /-- Functions of `Y'` act on the last factor. -/
  function_smul {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (b : Γ(Y'.left, V)) (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (l : FormDual Y' V) :
    operatorGerms h (mulOn Y' V b) • equiv U (formTransferTmul h η φ l) =
      equiv U (formTransferTmul h η φ (b • l))
  /-- Vector fields of `Y'` act on the last two factors. -/
  vectorField_smul {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (w : vectorFields Y' V) (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (l : FormDual Y' V) :
    operatorGerms h w.1 • equiv U (formTransferTmul h η φ l) =
      equiv U (formTransferTmul h η φ (l.lieDerivative w)) -
        equiv U (formTransferTmul h η (transferPrecompose f h w.1 φ) l)

end ClassicalLanglands
