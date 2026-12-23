/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.TopForm.Dual
import Canon.Lemmas.FurtherNotions.DModuleExamples.TransferToPoint

/-!
# Operators between top forms from operators between functions

Let `f : Y ⟶ Y'` be a morphism of schemes, `η` a top form of `Y` and `s` a section of the dual
`ω⁻¹` of the canonical bundle of `Y'`.  An operator `φ` from the functions of `Y'` to those of `Y`
gives the operator `θ ↦ φ (s θ) η` between top forms.

## Main definitions

* `ClassicalLanglands.transferPairing`: this operator.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace DerivedGeometry

open AlgebraicGeometry.Scheme.Modules (restrictFunctionals)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Pairing

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')
  {U : Y.left.Opens} {V₀ : Y'.left.Opens}

/-- The map between the functions of two opens given by a section of `D_{Y→Y'}`. -/
def transferFunctionValue (φ : (functionSetting f).operators U) (p : OperatorIndex f.left.base U) :
    Γ(Y'.left, p.1.1) →ₗ[k] Γ(Y.left, p.1.2) :=
  φ.1 p

variable {f} in
lemma transferValue_ext {φ ψ : (formSetting f).operators U}
    (h : ∀ p θ, transferValue f φ p θ = transferValue f ψ p θ) : φ = ψ :=
  OperatorSetting.operators_ext h

lemma transferValue_add (φ ψ : (formSetting f).operators U) (p : OperatorIndex f.left.base U) :
    transferValue f (φ + ψ) p = transferValue f φ p + transferValue f ψ p := rfl

lemma transferValue_sub (φ ψ : (formSetting f).operators U) (p : OperatorIndex f.left.base U)
    (θ : TopForm Y' p.1.1) :
    transferValue f (φ - ψ) p θ = transferValue f φ p θ - transferValue f ψ p θ := rfl

lemma transferValue_neg (φ : (formSetting f).operators U) (p : OperatorIndex f.left.base U)
    (θ : TopForm Y' p.1.1) : transferValue f (-φ) p θ = -transferValue f φ p θ := rfl

variable (h₀ : U ≤ f.left ⁻¹ᵁ V₀) (η : TopForm Y U) (s : FormDual Y' V₀)

/-- The multiples of a top form of `Y` and a linear map from the top forms of `Y'` to functions. -/
def transferPairingComparison :
    OperatorSetting.Comparison (functionSetting f) (formSetting f) U V₀ where
  ρ _ := id
  a V := (s.eval V.2).restrictScalars k
  b W := (LinearMap.toSpanSingleton Γ(Y.left, W.1) (TopForm Y W.1)
    (TopForm.restrict W.2 η)).restrictScalars k
  a_res V _ h θ := s.restrict_eval V.2 h θ
  a_smul V r θ := (s.eval V.2).map_smul r θ
  b_res _ _ h x := (TopForm.restrict_smul h x _).trans
    (congrArg (restrictSections Y h x • ·) (TopForm.restrict_restrict _ _ η))
  b_smul W h r x := mul_smul (pullbackSections f h r) (show Γ(Y.left, W.1) from x)
    (TopForm.restrict W.2 η)

/-- The operator `θ ↦ φ (s θ) η` between top forms. -/
def transferPairing : (functionSetting f).operators U →+ (formSetting f).operators U :=
  OperatorSetting.conjugate h₀ (fun _ _ _ => rfl) (transferPairingComparison f η s)

lemma transferValue_pairing (φ : (functionSetting f).operators U) (p : OperatorIndex f.left.base U)
    (θ : TopForm Y' p.1.1) : transferValue f (transferPairing f h₀ η s φ) p θ =
      transferFunctionValue f φ (OperatorSetting.shrink h₀ p) (s.eval inf_le_right
        (TopForm.restrict inf_le_left θ)) • TopForm.restrict p.2.1 η :=
  rfl

/-- The operator is additive in the form. -/
lemma transferPairing_add (η' : TopForm Y U) (φ : (functionSetting f).operators U) :
    transferPairing f h₀ (η + η') s φ = transferPairing f h₀ η s φ + transferPairing f h₀ η' s φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_add, LinearMap.add_apply, transferValue_pairing, transferValue_pairing,
      transferValue_pairing, map_add, smul_add]

/-- The operator is additive in the linear form. -/
lemma transferPairing_add_inverse (s' : FormDual Y' V₀)
    (φ : (functionSetting f).operators U) :
    transferPairing f h₀ η (s + s') φ = transferPairing f h₀ η s φ + transferPairing f h₀ η s' φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_add, LinearMap.add_apply, transferValue_pairing, transferValue_pairing,
      transferValue_pairing, ← add_smul, ← map_add]
    rfl

/-- A function of `Y` passes from the form to the operator. -/
lemma transferPairing_smul (a : Γ(Y.left, U)) (φ : (functionSetting f).operators U) :
    transferPairing f h₀ (a • η) s φ =
      transferPairing f h₀ η s (transferPostcompose f (mulOn Y U a) φ) :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, transferValue_pairing, TopForm.restrict_smul, smul_smul, mul_comm]
    rfl

lemma transferFunctionValue_restrict (φ : (functionSetting f).operators U)
    (p q : OperatorIndex f.left.base U) (hV : q.1.1 ≤ p.1.1) (hU : q.1.2 ≤ p.1.2)
    (m : Γ(Y'.left, p.1.1)) : restrictSections Y hU (transferFunctionValue f φ p m) =
      transferFunctionValue f φ q (restrictSections Y' hV m) :=
  φ.2.1 p q hV hU m

/-- The value of an operator does not change when the first open shrinks. -/
lemma transferFunctionValue_shrink (φ : (functionSetting f).operators U)
    (p : OperatorIndex f.left.base U) (m : Γ(Y'.left, p.1.1)) :
    transferFunctionValue f φ (OperatorSetting.shrink h₀ p) (restrictSections Y' inf_le_left m) =
      transferFunctionValue f φ p m :=
  OperatorSetting.apply_shrink φ h₀ p m fun n => restrictSections_self Y _ n

/-- An operator of `Y'` acts on the arguments. -/
lemma transferFunctionValue_precompose (P : differentialOperatorsOn Y' V₀)
    (φ : (functionSetting f).operators U) (p : OperatorIndex f.left.base U) (hp : p.1.1 ≤ V₀)
    (m : Γ(Y'.left, p.1.1)) : transferFunctionValue f (transferPrecompose f h₀ P φ) p m =
      transferFunctionValue f φ p (P.1 ⟨p.1.1, hp⟩ m) := by
  rw [← transferFunctionValue_shrink f h₀ φ p,
    P.2.1 ⟨p.1.1, hp⟩ ⟨p.1.1 ⊓ V₀, inf_le_right⟩ inf_le_left m]
  rfl

/-- A function of `Y'` passes from the operator to the linear form. -/
lemma transferPairing_precompose (b : Γ(Y'.left, V₀)) (φ : (functionSetting f).operators U) :
    transferPairing f h₀ η s (transferPrecompose f h₀ (mulOn Y' V₀ b) φ) =
      transferPairing f h₀ η (b • s) φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, transferValue_pairing,
      transferFunctionValue_precompose f h₀ _ φ (OperatorSetting.shrink h₀ p) inf_le_right]
    rfl

/-- The pairing commutes with restriction on `Y`. -/
lemma restrict_transferPairing {U' : Y.left.Opens} (i : U' ≤ U)
    (φ : (functionSetting f).operators U) :
    (formSetting f).restrict i (transferPairing f h₀ η s φ) =
      transferPairing f (i.trans h₀) (TopForm.restrict i η) s ((functionSetting f).restrict i φ) :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, TopForm.restrict_restrict]
    rfl

/-- The pairing with a section of `ω⁻¹` is that with its restriction. -/
lemma transferPairing_restrictFunctionals {V₁ : Y'.left.Opens} (hV : V₁ ≤ V₀)
    (h₁ : U ≤ f.left ⁻¹ᵁ V₁) (φ : (functionSetting f).operators U) :
    transferPairing f h₁ η (restrictFunctionals hV s) φ = transferPairing f h₀ η s φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, transferValue_pairing]
    have h : p.1.1 ⊓ V₁ ≤ p.1.1 ⊓ V₀ := inf_le_inf_left _ hV
    refine congrArg (· • TopForm.restrict p.2.1 η) (Eq.symm ?_)
    refine (restrictSections_self Y _ _).symm.trans ((transferFunctionValue_restrict f φ
      (OperatorSetting.shrink h₀ p) (OperatorSetting.shrink h₁ p) h le_rfl _).trans ?_)
    exact congrArg _ (s.restrict_eval inf_le_right h _)

end Pairing

section Actions

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y') {U : Y.left.Opens} {V₀ : Y'.left.Opens}
  (h₀ : U ≤ f.left ⁻¹ᵁ V₀) (η : TopForm Y U) (s : FormDual Y' V₀)
  (φ : (functionSetting f).operators U)

omit [Smooth Y'.hom] in
/-- A function of `Y` acts from the right on the form. -/
lemma formPostcompose_mulOn_transferPairing (a : Γ(Y.left, U)) :
    formPostcompose f (transposeOn le_rfl (mulOn Y U a)) (transferPairing f h₀ η s φ) =
      transferPairing f h₀ (a • η) s φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_formPostcompose, transpose_mulOn, transferValue_pairing,
      transferValue_pairing, TopForm.restrict_smul, smul_comm]
    rfl

omit [CharZero k] [Smooth Y.hom] in
lemma formLieOn_smul_restrict (v : vectorFields Y U) (T : {T : Y.left.Opens // T ≤ U})
    (c : Γ(Y.left, T.1)) : (formLieOn Y v).1 T (c • TopForm.restrict T.2 η) =
      c • TopForm.restrict T.2 (TopForm.lieDerivative v η) + v.1.1 T c • TopForm.restrict T.2 η :=
  TopForm.lieDerivative_smul (restrictVectorField T.2 v) c _

lemma transpose_smul_restrict (v : vectorFields Y U) (T : {T : Y.left.Opens // T ≤ U})
    (c : Γ(Y.left, T.1)) : (transpose Y U v.1).unop.1 T (c • TopForm.restrict T.2 η) =
      -(c • TopForm.restrict T.2 (TopForm.lieDerivative v η)) -
        v.1.1 T c • TopForm.restrict T.2 η := by
  rw [transpose_vectorField, ← neg_add', ← formLieOn_smul_restrict]
  rfl

omit [Smooth Y'.hom] in
lemma transferValue_vectorField_pairing (v : vectorFields Y U) (p : OperatorIndex f.left.base U)
    (θ : TopForm Y' p.1.1) :
    transferValue f (formPostcompose f (transposeOn le_rfl v.1) (transferPairing f h₀ η s φ)) p θ =
      -transferValue f (transferPairing f h₀ (TopForm.lieDerivative v η) s φ) p θ -
        transferValue f (transferPairing f h₀ η s (transferPostcompose f v.1 φ)) p θ := by
  rw [transferValue_formPostcompose, transferValue_pairing, transferValue_pairing,
    transferValue_pairing]
  exact transpose_smul_restrict η v ⟨p.1.2, p.2.1⟩ _

omit [Smooth Y'.hom] in
/-- A vector field of `Y` acts from the right by the rule for the product of a right and a left
module. -/
lemma formPostcompose_vectorField_transferPairing (v : vectorFields Y U) :
    formPostcompose f (transposeOn le_rfl v.1) (transferPairing f h₀ η s φ) =
      -transferPairing f h₀ (TopForm.lieDerivative v η) s φ -
        transferPairing f h₀ η s (transferPostcompose f v.1 φ) :=
  transferValue_ext fun p θ => by
    rw [transferValue_sub, transferValue_neg]
    exact transferValue_vectorField_pairing f h₀ η s φ v p θ

omit [CharZero k] [Smooth Y.hom] [Smooth Y'.hom] in
/-- The value of the pairing on the forms of an open where `s` is defined. -/
lemma transferValue_pairing_of_le (p : OperatorIndex f.left.base U) (hp : p.1.1 ≤ V₀)
    (θ : TopForm Y' p.1.1) : transferValue f (transferPairing f h₀ η s φ) p θ =
      transferFunctionValue f φ p (s.eval hp θ) • TopForm.restrict p.2.1 η := by
  rw [transferValue_pairing, ← s.restrict_eval hp inf_le_left, transferFunctionValue_shrink]

omit [Smooth Y.hom] in
/-- An operator of `Y'` acts from the left by its transpose on the arguments. -/
lemma transferValue_precompose_pairing (P : differentialOperatorsOn Y' V₀)
    (p : OperatorIndex f.left.base U) (θ : TopForm Y' p.1.1) :
    transferValue f (formPrecompose f h₀ P (transferPairing f h₀ η s φ)) p θ =
      transferFunctionValue f φ (OperatorSetting.shrink h₀ p) (s.eval inf_le_right
        ((transpose Y' V₀ P).unop.1 ⟨p.1.1 ⊓ V₀, inf_le_right⟩
          (TopForm.restrict inf_le_left θ))) • TopForm.restrict p.2.1 η :=
  (transferValue_formPrecompose f h₀ P _ p θ).trans
    (transferValue_pairing_of_le f h₀ η s φ (OperatorSetting.shrink h₀ p) inf_le_right _)

omit [Smooth Y.hom] in
/-- A function of `Y'` acts from the left on the linear form. -/
lemma formPrecompose_mulOn_transferPairing (b : Γ(Y'.left, V₀)) :
    formPrecompose f h₀ (mulOn Y' V₀ b) (transferPairing f h₀ η s φ) =
      transferPairing f h₀ η (b • s) φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_precompose_pairing, transpose_mulOn, transferValue_pairing]
    exact congrArg (fun m => transferFunctionValue f φ (OperatorSetting.shrink h₀ p) m •
      TopForm.restrict p.2.1 η) ((s.eval inf_le_right).map_smul _ _)

omit [CharZero k] [Smooth Y'.hom] in
lemma eval_neg_formLieOn (w : vectorFields Y' V₀) (V : {V : Y'.left.Opens // V ≤ V₀})
    (θ : TopForm Y' V.1) : s.eval V.2 ((-formLieOn Y' w).1 V θ) =
      (s.lieDerivative w).eval V.2 θ - w.1.1 V (s.eval V.2 θ) :=
  ((s.eval V.2).map_neg _).trans (sub_sub_cancel_left (w.1.1 V (s.eval V.2 θ)) _).symm

omit [Smooth Y.hom] in
lemma transferValue_precompose_vectorField (w : vectorFields Y' V₀)
    (p : OperatorIndex f.left.base U) (θ : TopForm Y' p.1.1) :
    transferValue f (formPrecompose f h₀ w.1 (transferPairing f h₀ η s φ)) p θ =
      transferValue f (transferPairing f h₀ η (s.lieDerivative w) φ) p θ -
        transferValue f (transferPairing f h₀ η s (transferPrecompose f h₀ w.1 φ)) p θ := by
  rw [transferValue_precompose_pairing, transpose_vectorField, transferValue_pairing,
    transferValue_pairing, transferFunctionValue_precompose f h₀ _ φ _ inf_le_right, ← sub_smul,
    ← map_sub]
  exact congrArg (fun m => transferFunctionValue f φ (OperatorSetting.shrink h₀ p) m •
    TopForm.restrict p.2.1 η) (eval_neg_formLieOn s w ⟨p.1.1 ⊓ V₀, inf_le_right⟩ _)

omit [Smooth Y.hom] in
/-- A vector field of `Y'` acts from the left by the rule for the product of a right module and
`ω⁻¹`. -/
lemma formPrecompose_vectorField_transferPairing (w : vectorFields Y' V₀) :
    formPrecompose f h₀ w.1 (transferPairing f h₀ η s φ) =
      transferPairing f h₀ η (s.lieDerivative w) φ -
        transferPairing f h₀ η s (transferPrecompose f h₀ w.1 φ) :=
  transferValue_ext fun p θ => by
    rw [transferValue_sub]
    exact transferValue_precompose_vectorField f h₀ η s φ w p θ

end Actions

end ClassicalLanglands
