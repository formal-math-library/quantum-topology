/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Iso
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Pullback
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Unique

/-!
# The transfer bimodule `D_{Y'←Y}` as a tensor product of operators and canonical bundles

For a morphism `f : Y ⟶ Y'` of smooth schemes over a field of characteristic zero the bimodule
`D_{Y'←Y}` is `ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`. Functions of
`Y` multiply the first factor and functions of `Y'` the last one; vector fields `v` of `Y` and `w`
of `Y'` act through Lie derivatives by the Leibniz rule,
`(η ⊗ t ⊗ l) v = -(v η ⊗ t ⊗ l) - η ⊗ v t ⊗ l` and `w (η ⊗ t ⊗ l) = η ⊗ t ⊗ w l - η ⊗ t w ⊗ l`.

## Main definitions

* `ClassicalLanglands.sideChangedTransfer f`: the tensor product as a bimodule.

## Main results

* `ClassicalLanglands.nonempty_sideChangedTransfer_isoOn`: it is the transfer bimodule `D_{Y'←Y}`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry FurtherNotions

namespace ClassicalLanglands

/-- An isomorphism of bimodules stays one for restricted right scalars. -/
def RelativeBimodule.IsoOn.restrictRight {X Y : TopCat.{u}} {f : X ⟶ Y}
    {S : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {R R' : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}
    {T T' : RelativeBimodule f S R} {U : Opens X} (e : T.IsoOn T' U) (ρ : R' ⟶ R) :
    (T.restrictRight ρ).IsoOn (T'.restrictRight ρ) U where
  app := e.app
  app_res := e.app_res
  app_smul := e.app_smul
  app_act hV _ h r t := e.app_act hV h (ρ.app _ r) t

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

/-- The bimodule `O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}` over the functions of `Y` and of `Y'`. -/
abbrev pullbackOverStructure :
    RelativeBimodule f.left.base Y.left.ringCatSheaf.obj Y'.left.ringCatSheaf.obj :=
  (pullbackOperators f).restrictRight (structureToDifferentialOperatorSheaf Y').hom

/-- The tensor product `ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`. -/
def sideChangedSheaf : Y.left.Modules :=
  Scheme.Modules.tensorObj (topFormSheaf Y)
    ((pullbackOverStructure f).sheafTensorOnSheaves.obj (Scheme.Modules.dual (topFormSheaf Y')))

variable {f} {U : Y.left.Opens} {V : Y'.left.Opens} [CharZero k] [Smooth Y'.hom]

/-- The section `η ⊗ t ⊗ l` of the tensor product. -/
def sideChangedTmul (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U)
    (t : (pullbackTransfer f).carrier.obj (op U)) (l : FormDual Y' V) : Γ(sideChangedSheaf f, U) :=
  Scheme.Modules.tmul (M := topFormSheaf Y) η
    ((pullbackOverStructure f).tensorSection (Scheme.Modules.dual (topFormSheaf Y')) U
      ((pullbackOverStructure f).tmul (M := (Scheme.Modules.dual (topFormSheaf Y')).val)
        ⟨V, h⟩ t l))

variable (f) in
/-- The map to the tensor product with the operators `f⁻¹O_{Y'} → O_Y`. -/
def sideChangedToForm : sideChangedSheaf f ⟶ formTransfer f :=
  Scheme.Modules.tensorMap (𝟙 (topFormSheaf Y))
    (((transferIsoOn f).restrictRight
      (structureToDifferentialOperatorSheaf Y').hom).sheafTensorIso.hom.app
        (Scheme.Modules.dual (topFormSheaf Y')).val)

variable (f) in
/-- It is an isomorphism. -/
theorem isIso_sideChangedToForm : IsIso (sideChangedToForm f) :=
  Scheme.Modules.tensorMap_isIso _ _ inferInstance
    ((((transferIsoOn f).restrictRight
      (structureToDifferentialOperatorSheaf Y').hom).sheafTensorIso.app
        (Scheme.Modules.dual (topFormSheaf Y')).val).isIso_hom)

/-- It takes `η ⊗ t ⊗ l` to `η ⊗ φ ⊗ l` for the operator `φ` given by `t`. -/
theorem sideChangedToForm_tmul (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U)
    (t : (pullbackTransfer f).carrier.obj (op U)) (l : FormDual Y' V) :
    (sideChangedToForm f).app U (sideChangedTmul h η t l) =
      formTransferTmul h η ((pullbackTransferIso f).app U le_top t) l :=
  (CurveBridge.tensorMap_app_tmul (𝟙 (topFormSheaf Y)) _ (M := topFormSheaf Y) η _).trans
    (congrArg (Scheme.Modules.tmul (M := topFormSheaf Y) η)
      (((transferIsoOn f).restrictRight
        (structureToDifferentialOperatorSheaf Y').hom).sheafTensorIso_tmul
          (Scheme.Modules.dual (topFormSheaf Y')) ⟨V, h⟩ t l))

variable [Smooth Y.hom]

variable (f U) in
/-- The identification of the sections with operators between top forms. -/
def sideChangedEquiv : Γ(sideChangedSheaf f, U) ≃+ (transferBimoduleLeft f).carrier.obj (op U) :=
  have := isIso_sideChangedToForm f
  (AddEquiv.ofBijective ((sideChangedToForm f).app U).hom
    (ConcreteCategory.bijective_of_isIso _)).trans ((formTransferEquiv f).equiv U)

/-- The identification takes `η ⊗ t ⊗ l` to `η ⊗ φ ⊗ l` for the operator `φ` given by `t`. -/
theorem sideChangedEquiv_tmul (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U)
    (t : (pullbackTransfer f).carrier.obj (op U)) (l : FormDual Y' V) :
    sideChangedEquiv f U (sideChangedTmul h η t l) = (formTransferEquiv f).equiv U
      (formTransferTmul h η ((pullbackTransferIso f).app U le_top t) l) :=
  congrArg ((formTransferEquiv f).equiv U) (sideChangedToForm_tmul h η t l)

/-- The identification commutes with restriction. -/
theorem sideChangedEquiv_res {U U' : Y.left.Opens} (i : U' ⟶ U) (x : Γ(sideChangedSheaf f, U)) :
    sideChangedEquiv f U' ((sideChangedSheaf f).val.presheaf.map i.op x) =
      (transferBimoduleLeft f).res i (sideChangedEquiv f U x) :=
  (congrArg ((formTransferEquiv f).equiv U')
    (PresheafOfModules.naturality_apply (sideChangedToForm f).val i.op x)).trans
      ((formTransferEquiv f).map_restrict i.le _)

variable (f) in
/-- The `(f⁻¹D_{Y'}, D_Y)`-bimodule
`ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`. -/
def sideChangedTransfer : TransferBimodules f :=
  (transferBimoduleLeft f).transport (P := (sideChangedSheaf f).val.presheaf)
    (fun U => sideChangedEquiv f U) sideChangedEquiv_res

variable (f) in
/-- **The transfer bimodule `D_{Y'←Y}` is
`ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`**, as a bimodule over
`f⁻¹D_{Y'}` and `D_Y`. -/
def sideChangedTransferIso : (sideChangedTransfer f).IsoOn (transferBimoduleLeft f) ⊤ :=
  (transferBimoduleLeft f).transportIso (P := (sideChangedSheaf f).val.presheaf)
    (fun U => sideChangedEquiv f U) sideChangedEquiv_res

section Actions

variable (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U) (t : (pullbackTransfer f).carrier.obj (op U))
  (l : FormDual Y' V)

/-- Functions of `Y` act on the first factor. -/
theorem rightEnd_mulOn_sideChangedTmul (b : Γ(Y.left, U)) :
    rightEnd (sideChangedTransfer f) (B := U) le_rfl (MulOpposite.op (mulOn Y U b))
      (sideChangedTmul h η t l) = sideChangedTmul h (b • η) t l := by
  refine (sideChangedEquiv f U).injective
    (((sideChangedTransferIso f).app_act (W := U) le_top le_rfl (mulOn Y U b) _).trans ?_)
  refine Eq.trans ?_ (sideChangedEquiv_tmul h (b • η) t l).symm
  exact (congrArg _ (sideChangedEquiv_tmul h η t l)).trans
    ((formTransferEquiv f).act_function h b η _ l)

/-- Vector fields of `Y` act on the first two factors. -/
theorem rightEnd_vectorField_sideChangedTmul (v : vectorFields Y U) :
    rightEnd (sideChangedTransfer f) (B := U) le_rfl (MulOpposite.op v.1)
        (sideChangedTmul h η t l) =
      -sideChangedTmul h (TopForm.lieDerivative v η) t l -
        sideChangedTmul h η (pullbackLeftAction f U v.1 t) l := by
  refine (sideChangedEquiv f U).injective
    (((sideChangedTransferIso f).app_act (W := U) le_top le_rfl v.1 _).trans ?_)
  rw [map_sub, map_neg, sideChangedEquiv_tmul, sideChangedEquiv_tmul,
    pullbackTransferIso_leftAction]
  exact (congrArg _ (sideChangedEquiv_tmul h η t l)).trans
    ((formTransferEquiv f).act_vectorField h v η _ l)

/-- Functions of `Y'` act on the last factor. -/
theorem leftEnd_mulOn_sideChangedTmul (b : Γ(Y'.left, V)) :
    leftEnd (sideChangedTransfer f) h (mulOn Y' V b) (sideChangedTmul h η t l) =
      sideChangedTmul h η t (b • l) := by
  refine (sideChangedEquiv f U).injective
    (((sideChangedTransferIso f).app_smul le_top (operatorGerms h (mulOn Y' V b)) _).trans ?_)
  refine Eq.trans ?_ (sideChangedEquiv_tmul h η t (b • l)).symm
  exact (congrArg _ (sideChangedEquiv_tmul h η t l)).trans
    ((formTransferEquiv f).function_smul h b η _ l)

/-- Vector fields of `Y'` act on the last two factors. -/
theorem leftEnd_vectorField_sideChangedTmul (w : vectorFields Y' V) :
    leftEnd (sideChangedTransfer f) h w.1 (sideChangedTmul h η t l) =
      sideChangedTmul h η t (l.lieDerivative w) -
        sideChangedTmul h η ((pullbackTransfer f).act h (MulOpposite.op w.1) t) l := by
  refine (sideChangedEquiv f U).injective
    (((sideChangedTransferIso f).app_smul le_top (operatorGerms h w.1) _).trans ?_)
  rw [map_sub, sideChangedEquiv_tmul, sideChangedEquiv_tmul]
  refine ((congrArg _ (sideChangedEquiv_tmul h η t l)).trans
    ((formTransferEquiv f).vectorField_smul h w η _ l)).trans ?_
  exact congrArg (fun φ => _ - (formTransferEquiv f).equiv U (formTransferTmul h η φ l))
    ((pullbackTransferIso f).app_act le_top h w.1 t).symm

end Actions

variable (f) in
/-- **The transfer bimodule `D_{Y'←Y}` is isomorphic, as an `(f⁻¹D_{Y'}, D_Y)`-bimodule, to
`ω_Y ⊗_{O_Y} (O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}) ⊗_{f⁻¹O_{Y'}} f⁻¹ω_{Y'}⁻¹`.** On the tensor product
functions of `Y` and of `Y'` multiply the outer factors, and vector fields `v` of `Y` and `w` of
`Y'` act by `(η ⊗ t ⊗ l) v = -(v η ⊗ t ⊗ l) - η ⊗ v t ⊗ l` and
`w (η ⊗ t ⊗ l) = η ⊗ t ⊗ w l - η ⊗ t w ⊗ l`. -/
theorem nonempty_sideChangedTransfer_isoOn :
    Nonempty ((sideChangedTransfer f).IsoOn (transferBimoduleLeft f) ⊤) ∧
      ∀ {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (η : TopForm Y U)
        (t : (pullbackTransfer f).carrier.obj (op U)) (l : FormDual Y' V),
        (∀ b : Γ(Y.left, U), rightEnd (sideChangedTransfer f) (le_refl U)
            (MulOpposite.op (mulOn Y U b)) (sideChangedTmul h η t l) =
              sideChangedTmul h (b • η) t l) ∧
          (∀ v : vectorFields Y U, rightEnd (sideChangedTransfer f) (le_refl U)
            (MulOpposite.op v.1) (sideChangedTmul h η t l) =
              -sideChangedTmul h (TopForm.lieDerivative v η) t l -
                sideChangedTmul h η (pullbackLeftAction f U v.1 t) l) ∧
          (∀ b : Γ(Y'.left, V), leftEnd (sideChangedTransfer f) h (mulOn Y' V b)
            (sideChangedTmul h η t l) = sideChangedTmul h η t (b • l)) ∧
          ∀ w : vectorFields Y' V, leftEnd (sideChangedTransfer f) h w.1
            (sideChangedTmul h η t l) = sideChangedTmul h η t (l.lieDerivative w) -
              sideChangedTmul h η ((pullbackTransfer f).act h (MulOpposite.op w.1) t) l :=
  ⟨⟨sideChangedTransferIso f⟩, fun h η t l =>
    ⟨rightEnd_mulOn_sideChangedTmul h η t l, rightEnd_vectorField_sideChangedTmul h η t l,
      leftEnd_mulOn_sideChangedTmul h η t l, leftEnd_vectorField_sideChangedTmul h η t l⟩⟩

end ClassicalLanglands
