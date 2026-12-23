/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.Curve.Evaluation
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Basic
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Pairing

/-!
# From the transfer bimodule to maps of top forms

For a morphism `f : Y ⟶ Y'` of smooth schemes the operators `f⁻¹ω_{Y'} → ω_Y` are a sheaf of modules
over the functions of `Y`.  A section `φ` of `D_{Y→Y'}` and a section `s` of `ω_{Y'}⁻¹` give the map
`η ↦ (θ ↦ φ (s θ) η)` from `ω_Y` to this sheaf, so there is a map from
`D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` to the sheaf of such maps.

## Main definitions

* `ClassicalLanglands.formTransferSheaf`: the sheaf of operators between top forms.
* `ClassicalLanglands.transferToHoms`: the map from `D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (restrictFunctionals localHoms localHom)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Module

variable {k : Type u} [CommRing k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')
  {U : Y.left.Opens}

/-- A function on `Y` times an operator between top forms. -/
def formFunctionMul (a : Γ(Y.left, U)) :
    (formSetting f).operators U →+ (formSetting f).operators U :=
  (formSetting f).postcompose (fun U' => formMulHom Y U'.1 (restrictSections Y U'.2 a))
    (fun U' _ h x => (TopForm.restrict_smul h _ x).trans
      (congrArg (· • TopForm.restrict h x) (restrictSections_restrictSections Y U'.2 h a)))
    fun _ _ => ⟨⊤, trivial, 0, fun p _ => isOrderLE_zero_iff.2 fun r x =>
      smul_comm (restrictSections Y p.2.1 a) (pullbackSections f p.2.2 r)
        (show TopForm Y p.1.2 from x)⟩

variable (U) in
/-- The operators between top forms are a module over the functions on `Y`. -/
@[implicit_reducible]
def formFunctionModule : Module Γ(Y.left, U) ((formSetting f).operators U) where
  smul a φ := formFunctionMul f a φ
  one_smul φ := OperatorSetting.postcompose_one (fun U' (η : TopForm Y U'.1) =>
    (congrArg (· • η) (map_one (restrictSections Y U'.2))).trans (one_smul _ η)) φ
  mul_smul a b φ := OperatorSetting.postcompose_mul (fun U' (η : TopForm Y U'.1) =>
    (congrArg (· • η) (map_mul (restrictSections Y U'.2) a b)).trans (mul_smul _ _ η)) φ
  smul_zero a := map_zero (formFunctionMul f a)
  smul_add a := map_add (formFunctionMul f a)
  add_smul a b φ := OperatorSetting.postcompose_add (fun U' (η : TopForm Y U'.1) =>
    (congrArg (· • η) (map_add (restrictSections Y U'.2) a b)).trans (add_smul _ _ η)) φ
  zero_smul φ := OperatorSetting.postcompose_zero (fun U' (η : TopForm Y U'.1) =>
    (congrArg (· • η) (map_zero (restrictSections Y U'.2))).trans (zero_smul _ η)) φ

/-- Multiplication by functions commutes with restriction. -/
theorem restrict_formFunctionMul {U' : Y.left.Opens} (h : U' ≤ U) (a : Γ(Y.left, U))
    (φ : (formSetting f).operators U) :
    (formSetting f).restrict h (formFunctionMul f a φ) =
      formFunctionMul f (restrictSections Y h a) ((formSetting f).restrict h φ) :=
  OperatorSetting.operators_ext fun p _ => LinearMap.congr_fun
    (congrArg (formMulHom Y p.1.2) (restrictSections_restrictSections Y h p.2.1 a).symm) _

/-- A function of `Y` acts on operators between functions by a multiplication, which commutes with
restriction. -/
theorem restrict_postcompose_mulOn {U' : Y.left.Opens} (i : U' ≤ U) (a : Γ(Y.left, U))
    (φ : (functionSetting f).operators U) :
    (functionSetting f).restrict i (transferPostcompose f (mulOn Y U a) φ) =
      transferPostcompose f (mulOn Y U' (restrictSections Y i a))
        ((functionSetting f).restrict i φ) :=
  OperatorSetting.operators_ext fun p _ => LinearMap.congr_fun
    (congrArg (mulHom Y p.1.2) (restrictSections_restrictSections Y i p.2.1 a).symm) _

end Module

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y')

/-- The operators from the top forms of `Y'` to those of `Y` as a sheaf of modules over the
functions on `Y`. -/
def formTransferSheaf : Y.left.Modules where
  val :=
    letI (U : Y.left.Opensᵒᵖ) :
        Module (Y.left.ringCatSheaf.obj.obj U) ((formSetting f).presheaf.obj U) :=
      formFunctionModule f U.unop
    PresheafOfModules.ofPresheaf (R := Y.left.ringCatSheaf.obj) (formSetting f).presheaf
      fun _ _ i a φ => restrict_formFunctionMul f i.unop.le a φ
  isSheaf := (formRelativeAction f).isSheaf

variable {f} {U : Y.left.Opens}

/-- The operator that a map of modules gives for a top form on a smaller open. -/
def homValue (Φ : localHoms (topFormSheaf Y) (formTransferSheaf f) U)
    (U' : {U' : Y.left.Opens // U' ≤ U}) (η : TopForm Y U'.1) : (formSetting f).operators U'.1 :=
  Φ.1 U' η

theorem homValue_ext {Φ Ψ : localHoms (topFormSheaf Y) (formTransferSheaf f) U}
    (h : ∀ U' η, homValue Φ U' η = homValue Ψ U' η) : Φ = Ψ :=
  Subtype.ext (funext fun U' => LinearMap.ext (h U'))

theorem restrict_homValue (Φ : localHoms (topFormSheaf Y) (formTransferSheaf f) U)
    (V V' : {V : Y.left.Opens // V ≤ U}) (i : V'.1 ≤ V.1) (η : TopForm Y V.1) :
    (formSetting f).restrict i (homValue Φ V η) = homValue Φ V' (TopForm.restrict i η) :=
  Φ.2 V.1 V'.1 V.2 i η

theorem homValue_smul (Φ : localHoms (topFormSheaf Y) (formTransferSheaf f) U)
    (V : {V : Y.left.Opens // V ≤ U}) (a : Γ(Y.left, V.1)) (η : TopForm Y V.1) :
    homValue Φ V (a • η) = formFunctionMul f a (homValue Φ V η) :=
  (Φ.1 V).map_smul a η

variable {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (s : FormDual Y' V)
  (φ : (functionSetting f).operators U)

omit [CharZero k] [Smooth Y.hom] [Smooth Y'.hom] in
/-- A function on `Y` passes from the form to the operator between forms. -/
theorem transferPairing_smul_form (η : TopForm Y U) (a : Γ(Y.left, U)) :
    transferPairing f h (a • η) s φ = formFunctionMul f a (transferPairing f h η s φ) :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, TopForm.restrict_smul, smul_comm]
    rfl

/-- The linear map `η ↦ (θ ↦ φ (s θ) η)` on the top forms of an open of `Y`. -/
def transferPairingLinear :
    letI := formFunctionModule f U
    TopForm Y U →ₗ[Γ(Y.left, U)] (formSetting f).operators U :=
  letI := formFunctionModule f U
  { toFun := fun η => transferPairing f h η s φ
    map_add' := fun η η' => transferPairing_add f h η s η' φ
    map_smul' := fun a η => transferPairing_smul_form h s φ η a }

/-- The map `η ↦ (θ ↦ φ (s θ) η)` from the top forms of `Y` to the operators between top forms. -/
def transferPairingHoms : localHoms (topFormSheaf Y) (formTransferSheaf f) U :=
  ⟨fun U' => transferPairingLinear (U'.2.trans h) s ((functionSetting f).restrict U'.2 φ),
    fun _ _ hV h' η => restrict_transferPairing f (hV.trans h) η s h' _⟩

theorem transferPairingHoms_add_inverse (s' : FormDual Y' V) :
    transferPairingHoms h (s + s') φ = transferPairingHoms h s φ + transferPairingHoms h s' φ :=
  homValue_ext fun _ η => transferPairing_add_inverse f _ η s s' _

theorem transferPairingHoms_add (φ' : (functionSetting f).operators U) :
    transferPairingHoms h s (φ + φ') = transferPairingHoms h s φ + transferPairingHoms h s φ' :=
  homValue_ext fun U' η => (congrArg (transferPairing f (U'.2.trans h) η s)
    (map_add ((functionSetting f).restrict U'.2) φ φ')).trans (map_add _ _ _)

/-- The map is linear over the functions of `Y`. -/
theorem transferPairingHoms_postcompose (a : Γ(Y.left, U)) :
    transferPairingHoms h s (transferPostcompose f (mulOn Y U a) φ) =
      a • transferPairingHoms h s φ :=
  homValue_ext fun U' η =>
    (congrArg (transferPairing f (U'.2.trans h) η s)
      (restrict_postcompose_mulOn f U'.2 a φ)).trans
      ((transferPairing_smul f (U'.2.trans h) η s (restrictSections Y U'.2 a)
        ((functionSetting f).restrict U'.2 φ)).symm.trans
          (transferPairing_smul_form (U'.2.trans h) s _ η _))

/-- Functions of `Y'` pass from the operator to the section of `ω_{Y'}⁻¹`. -/
theorem transferPairingHoms_precompose (b : Γ(Y'.left, V)) :
    transferPairingHoms h s (transferPrecompose f h (mulOn Y' V b) φ) =
      transferPairingHoms h (b • s) φ :=
  homValue_ext fun U' η =>
    (congrArg (transferPairing f (U'.2.trans h) η s)
      (restrict_transferPrecompose f h U'.2 (mulOn Y' V b) φ)).trans
        (transferPairing_precompose f (U'.2.trans h) η s b _)

/-- The map for a section of `ω_{Y'}⁻¹` is that for its restriction. -/
theorem transferPairingHoms_restrictFunctionals {V' : Y'.left.Opens} (hV : V' ≤ V)
    (h' : U ≤ f.left ⁻¹ᵁ V') :
    transferPairingHoms h s φ = transferPairingHoms h' (restrictFunctionals hV s) φ :=
  homValue_ext fun U' η =>
    (transferPairing_restrictFunctionals f (U'.2.trans h) η s hV (U'.2.trans h') _).symm

/-- The maps of the two sections as an additive family. -/
def transferPairingFamily : (functionSetting f).operators U →+ FormDual Y' V →+
    localHoms (topFormSheaf Y) (formTransferSheaf f) U :=
  AddMonoidHom.mk' (fun φ => AddMonoidHom.mk' (fun s => transferPairingHoms h s φ)
    fun s s' => transferPairingHoms_add_inverse h s φ s')
    fun φ φ' => AddMonoidHom.ext fun s => transferPairingHoms_add h s φ φ'

variable (f)

/-- The map from `D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` to the maps from the top forms of `Y` to the operators
between top forms. -/
def transferToHoms : (transferOverStructure f).sheafTensorOnSheaves.obj
    (Scheme.Modules.dual (topFormSheaf Y')) ⟶ localHom (topFormSheaf Y) (formTransferSheaf f) :=
  (transferOverStructure f).sheafTensorDesc (Scheme.Modules.dual (topFormSheaf Y'))
    (N := localHom (topFormSheaf Y) (formTransferSheaf f)) (fun _ W => transferPairingFamily W.2)
    (fun _ W a φ s => transferPairingHoms_postcompose W.2 s φ a)
    (fun _ W b φ s => transferPairingHoms_precompose W.2 s φ b)
    (fun _ W W' j φ s => transferPairingHoms_restrictFunctionals W.2 s φ j.le W'.2)
    (fun _ _ _ _ _ _ => rfl)

end ClassicalLanglands
