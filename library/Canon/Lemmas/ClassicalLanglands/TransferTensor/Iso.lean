/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.TensorEvaluation
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Homs

/-!
# The left transfer bimodule is a tensor product with the canonical bundles

For a morphism `f : Y ⟶ Y'` of smooth schemes in characteristic zero the differential operators
`f⁻¹ω_{Y'} → ω_Y` are `ω_Y ⊗_{O_Y} D_{Y→Y'} ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`: the section `η ⊗ φ ⊗ s` is
the operator `θ ↦ φ (s θ) η`.  In charts `η` and `s` are multiples of the frames, and the operators
between functions are those between forms.

## Main results

* `ClassicalLanglands.isIso_transferTensorHom`: the isomorphism of sheaves of modules.
* `ClassicalLanglands.formTransferEquiv`: it commutes with the actions of `D_Y` and `f⁻¹D_{Y'}`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (restrictFunctionals localHoms localHom)

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

section Frame

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {n : ℕ} {W : X.left.Opens}
  (hW : IsAffineOpen W) (c : CoordinateSystem k Γ(X.left, W) (Fin n)) (hn : W ≤ dimensionLocus X n)
  {V V' : X.left.Opens} (hV : V ≤ W)

/-- The top form with coordinate one in a chart. -/
def frameForm : TopForm X V :=
  (formCoordEquiv hW c hn hV).symm 1

theorem restrict_frameForm (h : V' ≤ V) :
    TopForm.restrict h (frameForm hW c hn hV) = frameForm hW c hn (h.trans hV) :=
  (formCoordEquiv_symm_restrict hW c hn hV h 1).trans
    (congrArg (formCoordEquiv hW c hn (h.trans hV)).symm (map_one _))

/-- A form in a chart is a multiple of the frame. -/
theorem formCoordEquiv_smul_frameForm (η : TopForm X V) :
    formCoordEquiv hW c hn hV η • frameForm hW c hn hV = η := by
  rw [frameForm, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]

/-- The coordinate of top forms in a chart as a section of the dual of the canonical bundle. -/
def frameDual : FormDual X W :=
  ⟨fun V => (formCoordEquiv hW c hn V.2).toLinearMap,
    fun _ _ hV h η => (formCoordEquiv_restrict hW c hn hV h η).symm⟩

theorem eval_frameDual (η : TopForm X V) :
    (frameDual hW c hn).eval hV η = formCoordEquiv hW c hn hV η :=
  rfl

/-- In a chart a section of the dual of the canonical bundle is a multiple of the coordinate. -/
theorem exists_smul_frameDual (s : FormDual X V) :
    ∃ r : Γ(X.left, V), r • restrictFunctionals hV (frameDual hW c hn) = s := by
  refine ⟨s.eval le_rfl (frameForm hW c hn hV), FormDual.ext fun V' hV' η => ?_⟩
  change restrictSections X hV' (s.eval le_rfl (frameForm hW c hn hV)) *
    formCoordEquiv hW c hn (hV'.trans hV) η = s.eval hV' η
  rw [s.restrict_eval, restrict_frameForm, mul_comm, ← smul_eq_mul, ← map_smul,
    formCoordEquiv_smul_frameForm]

end Frame

variable {Y Y' : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Y'.hom] (f : Y ⟶ Y')

section Chart

variable {n n' : ℕ} {W : Y.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(Y.left, W) (Fin n)) (hn : W ≤ dimensionLocus Y n) {W' : Y'.left.Opens}
  (hW' : IsAffineOpen W') (c' : CoordinateSystem k Γ(Y'.left, W') (Fin n'))
  (hn' : W' ≤ dimensionLocus Y' n') {U : Y.left.Opens} (hU : U ≤ W) (h : U ≤ f.left ⁻¹ᵁ W')

/-- For the frames in two charts the operator `θ ↦ φ (s θ) η` corresponds to `φ`. -/
theorem transferPairing_frameForm (φ : (functionSetting f).operators U) :
    transferPairing f h (frameForm hW c hn hU) (frameDual hW' c' hn') φ =
      (transferFormEquiv f hW c hn hW' c' hn' hU h).symm φ :=
  transferValue_ext fun p θ => by
    rw [transferValue_pairing, restrict_frameForm, eval_frameDual, frameForm, ← map_smul,
      smul_eq_mul, mul_one]
    rfl

variable {f}

/-- A map from the top forms in a chart is determined by its value on the frame. -/
theorem eq_of_homValue_frameForm {Φ Ψ : localHoms (topFormSheaf Y) (formTransferSheaf f) U}
    (e : homValue Φ ⟨U, le_rfl⟩ (frameForm hW c hn hU) =
      homValue Ψ ⟨U, le_rfl⟩ (frameForm hW c hn hU)) : Φ = Ψ :=
  homValue_ext fun V η => by
    have h1 : ∀ Φ : localHoms (topFormSheaf Y) (formTransferSheaf f) U, homValue Φ V η =
        formFunctionMul f (formCoordEquiv hW c hn (V.2.trans hU) η) ((formSetting f).restrict V.2
          (homValue Φ ⟨U, le_rfl⟩ (frameForm hW c hn hU))) := fun Φ => by
      rw [restrict_homValue Φ ⟨U, le_rfl⟩ V V.2, restrict_frameForm, ← homValue_smul,
        formCoordEquiv_smul_frameForm]
    rw [h1, h1, e]

include hW c hn hU in
/-- Over an open in a chart of `Y` that maps into a chart of `Y'` the operators between functions
are the maps from forms to operators between forms. -/
theorem bijective_transferPairingHoms :
    Function.Bijective fun φ => transferPairingHoms h (frameDual hW' c' hn') φ := by
  let e := transferFormEquiv f hW c hn hW' c' hn' hU h
  have he : ∀ φ, homValue (transferPairingHoms h (frameDual hW' c' hn') φ) ⟨U, le_rfl⟩
      (frameForm hW c hn hU) = e.symm φ := fun φ =>
    transferPairing_frameForm f hW c hn hW' c' hn' hU h φ
  refine ⟨fun φ ψ hφ => e.symm.injective ?_, fun Φ =>
    ⟨e (homValue Φ ⟨U, le_rfl⟩ (frameForm hW c hn hU)), eq_of_homValue_frameForm hW c hn hU ?_⟩⟩
  · rw [← he, ← he]
    exact congrArg (fun Φ => homValue Φ ⟨U, le_rfl⟩ (frameForm hW c hn hU)) hφ
  · exact (he _).trans (e.symm_apply_apply _)

end Chart

/-- The map from `D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` to the maps from forms to operators between forms is an
isomorphism. -/
theorem isIso_transferToHoms : IsIso (transferToHoms f) := by
  refine RelativeBimodule.isIso_sheafTensorDesc _ _ _ _ _ _ fun y => ?_
  obtain ⟨n', W', hW'n, hy', hW', ⟨c'⟩⟩ := exists_coordinateChart (X := Y') (U := ⊤)
    (x := f.left y) trivial
  obtain ⟨n, W, hWn, hy, hW, ⟨c⟩⟩ :=
    exists_coordinateChart (X := Y) (U := f.left ⁻¹ᵁ W') (x := y) hy'
  have hn' : W' ≤ dimensionLocus Y' n' := hW'n.trans inf_le_right
  refine ⟨W, hy, fun U hU => ⟨⟨W', hU.trans (hWn.trans inf_le_left)⟩, frameDual hW' c' hn',
    fun V hV s => exists_smul_frameDual hW' c' hn' hV s, ?_⟩⟩
  exact bijective_transferPairingHoms hW c (hWn.trans inf_le_right) hW' c' hn' hU
    (hU.trans (hWn.trans inf_le_left))

/-- The evaluation of the maps from top forms to a sheaf of modules is an isomorphism. -/
theorem isIso_localHomEval_topFormSheaf (N : Y.left.Modules) :
    IsIso (Scheme.Modules.localHomEval (topFormSheaf Y) N) :=
  Scheme.Modules.isIso_localHomEval N fun y => by
    obtain ⟨n, W, hWn, hy, hW, ⟨c⟩⟩ := exists_coordinateChart (X := Y) (U := ⊤) (x := y) trivial
    have hn : W ≤ dimensionLocus Y n := hWn.trans inf_le_right
    refine ⟨W, hy, frameForm hW c hn le_rfl, frameDual hW c hn,
      LinearEquiv.apply_symm_apply _ _, fun V η => ?_⟩
    refine Eq.trans ?_ (formCoordEquiv_smul_frameForm hW c hn V.2 η)
    exact congrArg (formCoordEquiv hW c hn V.2 η • ·) (restrict_frameForm hW c hn le_rfl V.2)

/-- The map from `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹` to the operators between top forms. -/
def transferTensorHom : formTransfer f ⟶ formTransferSheaf f :=
  Scheme.Modules.tensorMap (𝟙 (topFormSheaf Y)) (transferToHoms f) ≫
    Scheme.Modules.localHomEval (topFormSheaf Y) (formTransferSheaf f)

/-- **The operators between top forms are `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹`** as a sheaf of modules
over the functions on `Y`. -/
theorem isIso_transferTensorHom : IsIso (transferTensorHom f) :=
  have h1 := Scheme.Modules.tensorMap_isIso (𝟙 (topFormSheaf Y)) (transferToHoms f) inferInstance
    (isIso_transferToHoms f)
  have h2 := isIso_localHomEval_topFormSheaf (formTransferSheaf f)
  @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

variable {f} {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)

/-- The isomorphism takes `η ⊗ φ ⊗ s` to the operator `θ ↦ φ (s θ) η`. -/
theorem transferTensorHom_tmul (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (s : FormDual Y' V) :
    (transferTensorHom f).app U (formTransferTmul h η φ s) = transferPairing f h η s φ := by
  let T := transferOverStructure f
  let M := Scheme.Modules.dual (topFormSheaf Y')
  have h1 : (transferToHoms f).val.app (op U)
      (T.tensorSection M U (T.tmul (M := M.val) ⟨V, h⟩ φ s)) = transferPairingHoms h s φ :=
    T.sheafTensorDesc_tmul M _ _ _ _ _ ⟨V, h⟩ φ s
  refine (congrArg ((Scheme.Modules.localHomEval (topFormSheaf Y) (formTransferSheaf f)).app U)
    (CurveBridge.tensorMap_app_tmul (𝟙 (topFormSheaf Y)) (transferToHoms f) (M := topFormSheaf Y) η
      (T.tensorSection M U (T.tmul (M := M.val) ⟨V, h⟩ φ s)))).trans ?_
  refine (CurveBridge.tensorDesc_app_tmul _ _ _ _).trans ?_
  exact congrArg (fun Φ : localHoms (topFormSheaf Y) (formTransferSheaf f) U =>
    homValue Φ ⟨U, le_rfl⟩ η) h1

variable (f U) in
/-- The isomorphism on sections. -/
def transferTensorEquiv : Γ(formTransfer f, U) ≃+ (formSetting f).operators U :=
  have := isIso_transferTensorHom f
  AddEquiv.ofBijective ((transferTensorHom f).app U).hom (ConcreteCategory.bijective_of_isIso _)

theorem transferTensorEquiv_tmul (η : TopForm Y U) (φ : (functionSetting f).operators U)
    (s : FormDual Y' V) :
    transferTensorEquiv f U (formTransferTmul h η φ s) = transferPairing f h η s φ :=
  transferTensorHom_tmul h η φ s

section Actions

variable (η : TopForm Y U) (φ : (functionSetting f).operators U) (l : FormDual Y' V)

/-- Functions of `Y` act on the first factor. -/
theorem formPostcompose_mulOn_transferTensorEquiv (a : Γ(Y.left, U)) :
    formPostcompose f (transposeOn le_rfl (mulOn Y U a))
        (transferTensorEquiv f U (formTransferTmul h η φ l)) =
      transferTensorEquiv f U (formTransferTmul h (a • η) φ l) := by
  rw [transferTensorEquiv_tmul, transferTensorEquiv_tmul]
  exact formPostcompose_mulOn_transferPairing f h η l φ a

/-- Vector fields of `Y` act on the first two factors. -/
theorem formPostcompose_vectorField_transferTensorEquiv (v : vectorFields Y U) :
    formPostcompose f (transposeOn le_rfl v.1)
        (transferTensorEquiv f U (formTransferTmul h η φ l)) =
      -transferTensorEquiv f U (formTransferTmul h (TopForm.lieDerivative v η) φ l) -
        transferTensorEquiv f U (formTransferTmul h η (transferLeftAction f U v.1 φ) l) := by
  rw [transferTensorEquiv_tmul, transferTensorEquiv_tmul]
  exact (formPostcompose_vectorField_transferPairing f h η l φ v).trans
    (congrArg (_ - ·) (transferTensorEquiv_tmul h η (transferPostcompose f v.1 φ) l).symm)

/-- Functions of `Y'` act on the last factor. -/
theorem formPrecompose_mulOn_transferTensorEquiv (b : Γ(Y'.left, V)) :
    formPrecompose f h (mulOn Y' V b) (transferTensorEquiv f U (formTransferTmul h η φ l)) =
      transferTensorEquiv f U (formTransferTmul h η φ (b • l)) := by
  rw [transferTensorEquiv_tmul, transferTensorEquiv_tmul]
  exact formPrecompose_mulOn_transferPairing f h η l φ b

/-- Vector fields of `Y'` act on the last two factors. -/
theorem formPrecompose_vectorField_transferTensorEquiv (w : vectorFields Y' V) :
    formPrecompose f h w.1 (transferTensorEquiv f U (formTransferTmul h η φ l)) =
      transferTensorEquiv f U (formTransferTmul h η φ (l.lieDerivative w)) -
        transferTensorEquiv f U (formTransferTmul h η (transferPrecompose f h w.1 φ) l) := by
  rw [transferTensorEquiv_tmul, transferTensorEquiv_tmul, transferTensorEquiv_tmul]
  exact formPrecompose_vectorField_transferPairing f h η l φ w

end Actions

variable (f) in
/-- **The transfer bimodule `D_{Y'←Y}` is `ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹`**, with the left action of
`D_Y` on `D_{Y→Y'}` changed into a right one and the right action of `f⁻¹D_{Y'}` into a left one. -/
def formTransferEquiv : FormTransferEquiv (transferBimoduleLeft f) where
  equiv := transferTensorEquiv f
  map_restrict i x := PresheafOfModules.naturality_apply (transferTensorHom f).val (homOfLE i).op x
  act_function h a η φ l :=
    (transferBimoduleLeft_act_eq_formPostcompose _ le_rfl _ _).trans
      (formPostcompose_mulOn_transferTensorEquiv h η φ l a)
  act_vectorField h v η φ l :=
    (transferBimoduleLeft_act_eq_formPostcompose _ le_rfl _ _).trans
      (formPostcompose_vectorField_transferTensorEquiv h η φ l v)
  function_smul h b η φ l := ((formRelativeAction f).smul_toGerms h _ _).trans
    (formPrecompose_mulOn_transferTensorEquiv h η φ l b)
  vectorField_smul h w η φ l := ((formRelativeAction f).smul_toGerms h _ _).trans
    (formPrecompose_vectorField_transferTensorEquiv h η φ l w)

end ClassicalLanglands
