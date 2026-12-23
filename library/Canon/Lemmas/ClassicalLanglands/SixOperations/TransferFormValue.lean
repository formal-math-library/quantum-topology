/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame

/-!
# Values of sections of `D_{X←Z}` in frames of top forms

Let `f : Z → X` and let coordinates on an affine open `U` of `X` and on an affine open `V` of `Z`
inside its preimage frame the top forms. A section of `D_{X←Z}` over an open `W` inside `V` then
has as value a linear map `Γ(U) → Γ(W)`; this is compatible with restriction, and a function on
`U` acting from the left composes the value with multiplication. A section is determined by its
value, and the values over a quasi-compact open are exactly the operators of finite order.

## Main results

* `ClassicalLanglands.transferFormValue`
* `ClassicalLanglands.transferFormValue_restrict`
* `ClassicalLanglands.transferFormValue_smul`
* `ClassicalLanglands.transferFormValue_injective`
* `ClassicalLanglands.exists_isDifferentialOperatorLE_transferFormValue`
* `ClassicalLanglands.exists_transferFormValue_eq`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] (f : Z ⟶ X) {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hn : U ≤ dimensionLocus X n)
  {V : Z.left.Opens} (hV : IsAffineOpen V) {m : ℕ}
  (cV : CoordinateSystem k Γ(Z.left, V) (Fin m)) (hm : V ≤ dimensionLocus Z m)
  (hVU : V ≤ f.left ⁻¹ᵁ U)

/-- The index of the functions on `U` and those on `W`. -/
abbrev valueIndex {W : Z.left.Opens} (hW : W ≤ V) : OperatorIndex f.left.base W :=
  ⟨(U, W), le_rfl, hW.trans hVU⟩

/-- The value of a section of `D_{X←Z}` on the functions on `U`, in the frames. -/
def transferFormValue {W : Z.left.Opens} (hW : W ≤ V) :
    (formSetting f).operators W →+ (Γ(X.left, U) →ₗ[k] Γ(Z.left, W)) where
  toFun φ := ((formCoordEquiv hV cV hm hW).restrictScalars k).toLinearMap ∘ₗ
    φ.1 (valueIndex f hVU hW) ∘ₗ
      ((formCoordEquiv hU c hn le_rfl).symm.restrictScalars k).toLinearMap
  map_zero' := LinearMap.ext fun _ => map_zero (formCoordEquiv hV cV hm hW)
  map_add' _ _ := LinearMap.ext fun _ => map_add (formCoordEquiv hV cV hm hW) _ _

theorem transferFormValue_apply {W : Z.left.Opens} (hW : W ≤ V) (φ : (formSetting f).operators W)
    (a : Γ(X.left, U)) :
    transferFormValue f hU c hn hV cV hm hVU hW φ a =
      formCoordEquiv hV cV hm hW
        (φ.1 (valueIndex f hVU hW) ((formCoordEquiv hU c hn le_rfl).symm a)) :=
  rfl

/-- Restriction of an operator restricts its values. -/
private theorem restrict_value {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    (S : OperatorSetting f k) {W W' : Opens X} (h : W' ≤ W) (φ : S.operators W) {V : Opens Y}
    (hV : W ≤ (Opens.map f).obj V) (m : S.M V) :
    (S.restrict h φ).1 ⟨(V, W'), le_rfl, h.trans hV⟩ m =
      S.resN h (φ.1 ⟨(V, W), le_rfl, hV⟩ m) :=
  ((φ.2.1 ⟨(V, W), le_rfl, hV⟩ (OperatorSetting.enlarge h ⟨(V, W'), le_rfl, h.trans hV⟩) le_rfl h
    m).trans (congrArg (φ.1 _) (S.resM_id m))).symm

/-- The value commutes with restriction. -/
theorem transferFormValue_restrict {W W' : Z.left.Opens} (hW : W ≤ V) (h : W' ≤ W)
    (φ : (formSetting f).operators W) (a : Γ(X.left, U)) :
    transferFormValue f hU c hn hV cV hm hVU (h.trans hW) ((formSetting f).restrict h φ) a =
      restrictSections Z h (transferFormValue f hU c hn hV cV hm hVU hW φ a) :=
  ((transferFormValue_apply f hU c hn hV cV hm hVU (h.trans hW) _ a).trans
    (congrArg (formCoordEquiv hV cV hm (h.trans hW))
      (restrict_value (formSetting f) h φ (hW.trans hVU) _))).trans
    ((formCoordEquiv_restrict hV cV hm hW h _).trans (congrArg (restrictSections Z h)
      (transferFormValue_apply f hU c hn hV cV hm hVU hW φ a).symm))

/-- The value of an operator composed first with `P`, where `P` multiplies by `a`. -/
private theorem precompose_value {X Y : TopCat.{u}} {f : X ⟶ Y} {k : Type u} [CommRing k]
    (S : OperatorSetting f k) {W : Opens X} {V₀ V : Opens Y} (h₀ : W ≤ (Opens.map f).obj V₀)
    (P : ∀ V : {V : Opens Y // V ≤ V₀}, Module.End k (S.M V.1)) {φ ψ : S.operators W}
    (hψ : ψ.1 = fun p => φ.1 (OperatorSetting.shrink h₀ p) ∘ₗ
      P ⟨p.1.1 ⊓ V₀, inf_le_right⟩ ∘ₗ S.resM inf_le_left)
    (hV : W ≤ (Opens.map f).obj V) {a : S.A V}
    (h : P ⟨V ⊓ V₀, inf_le_right⟩ = S.qM (V ⊓ V₀) (S.resA inf_le_left a)) (m : S.M V) :
    ψ.1 ⟨(V, W), le_rfl, hV⟩ m = φ.1 ⟨(V, W), le_rfl, hV⟩ (S.qM V a m) := by
  rw [hψ]
  exact (congrArg (φ.1 (OperatorSetting.shrink h₀ ⟨(V, W), le_rfl, hV⟩))
    ((LinearMap.congr_fun h _).trans (S.resM_smul inf_le_left a m).symm)).trans
    (OperatorSetting.apply_shrink φ h₀ ⟨(V, W), le_rfl, hV⟩ _ S.resN_id)

omit [Smooth Z.hom] in
/-- The transpose of multiplication by a function is multiplication by it. -/
private theorem transpose_mulOn_apply (b : Γ(X.left, U)) :
    (transpose X U (mulOn X U b)).unop.1 ⟨U ⊓ U, inf_le_right⟩ =
      (formSetting f).qM (U ⊓ U) ((formSetting f).resA inf_le_left b) :=
  congrArg (fun ψ : (formOperatorsOn X U)ᵐᵒᵖ => ψ.unop.1 ⟨U ⊓ U, inf_le_right⟩) (transpose_mulOn b)

/-- An operator acts by composing with its transpose first. -/
private theorem act_eq_formPrecompose {W : Z.left.Opens} (hW : W ≤ f.left ⁻¹ᵁ U)
    (P : differentialOperatorsOn X U) (φ : (formSetting f).operators W) :
    (formRelativeAction f).act hW P φ = formPrecompose f hW P φ :=
  rfl

omit [Smooth Z.hom] in
/-- The form read from a product. -/
private theorem formCoord_symm_mul (b a : Γ(X.left, U)) :
    (formCoordEquiv hU c hn le_rfl).symm (b * a) =
      (formSetting f).qM U b ((formCoordEquiv hU c hn le_rfl).symm a) :=
  (formCoordEquiv hU c hn le_rfl).symm.map_smul b a

omit [Smooth Z.hom] in
/-- A function acting from the left multiplies the form to which an operator is applied. -/
private theorem smul_value {W : Z.left.Opens} (hW : W ≤ V) (b : Γ(X.left, U))
    {φ ψ : (formSetting f).operators W} (h : ψ = formPrecompose f (hW.trans hVU) (mulOn X U b) φ)
    {ξ ξ' : TopForm X U} (hξ : ξ' = (formSetting f).qM U b ξ) :
    ψ.1 (valueIndex f hVU hW) ξ = φ.1 (valueIndex f hVU hW) ξ' := by
  rw [hξ]
  exact precompose_value (formSetting f) (hW.trans hVU)
    (fun V => (transpose X U (mulOn X U b)).unop.1 V) (congrArg Subtype.val h) (hW.trans hVU)
    (transpose_mulOn_apply f b) ξ

/-- **A function acting from the left multiplies the argument of the value.** -/
theorem transferFormValue_smul {W : Z.left.Opens} (hW : W ≤ V) (b : Γ(X.left, U))
    (φ : (formRelativeAction f).carrier.obj (op W)) (a : Γ(X.left, U)) :
    transferFormValue f hU c hn hV cV hm hVU hW
        ((formRelativeAction f).smul (toGerms (hW.trans hVU) (mulOn X U b)) φ) a =
      transferFormValue f hU c hn hV cV hm hVU hW φ (b * a) :=
  (transferFormValue_apply f hU c hn hV cV hm hVU hW _ a).trans
    ((congrArg (formCoordEquiv hV cV hm hW) (smul_value f hVU hW b
      (((formRelativeAction f).smul_toGerms (hW.trans hVU) (mulOn X U b) φ).trans
        (act_eq_formPrecompose f (hW.trans hVU) (mulOn X U b) φ))
      (formCoord_symm_mul f hU c hn b a))).trans
    (transferFormValue_apply f hU c hn hV cV hm hVU hW φ (b * a)).symm)

/-- The value is the value on functions of the section read in the frames. -/
theorem transferFormValue_eq {W : Z.left.Opens} (hW : W ≤ V) (φ : (formSetting f).operators W) :
    transferFormValue f hU c hn hV cV hm hVU hW φ =
      (transferFormEquiv f hV cV hm hU c hn hW (hW.trans hVU) φ).1 (valueIndex f hVU hW) :=
  LinearMap.ext fun a =>
    (transferFormEquiv_apply_of_le f hV cV hm hU c hn hW (hW.trans hVU) φ (valueIndex f hVU hW)
      le_rfl a).symm

/-- **A section is determined by its value.** -/
theorem transferFormValue_injective {W : Z.left.Opens} (hW : W ≤ V) :
    Function.Injective (transferFormValue f hU c hn hV cV hm hVU hW) := fun φ ψ h => by
  rw [transferFormValue_eq, transferFormValue_eq] at h
  exact (transferFormEquiv f hV cV hm hU c hn hW (hW.trans hVU)).injective
    (functionSetting_ext_affine f hU (hW.trans hVU) h)

/-- **On a quasi-compact open the values have finite order.** -/
theorem exists_isDifferentialOperatorLE_transferFormValue {W : Z.left.Opens} (hW : W ≤ V)
    (hWc : IsCompact (W : Set Z.left)) (φ : (formSetting f).operators W) :
    letI := pullAlgebra f (hW.trans hVU)
    ∃ N, IsDifferentialOperatorLE Γ(X.left, U) N
      (transferFormValue f hU c hn hV cV hm hVU hW φ) := by
  let := pullAlgebra f (hW.trans hVU)
  have := pullAlgebra_isScalarTower f (hW.trans hVU)
  obtain ⟨N, hN⟩ := exists_isOrderLE_value f hWc (hW.trans hVU)
    (transferFormEquiv f hV cV hm hU c hn hW (hW.trans hVU) φ)
  refine ⟨N, ?_⟩
  rw [transferFormValue_eq]
  exact isOrderLE_lmul_iff.1 (IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) hN)

/-- **Every operator of finite order is a value.** -/
theorem exists_transferFormValue_eq {W : Z.left.Opens} (hW : W ≤ V) {N : ℕ}
    {P : Γ(X.left, U) →ₗ[k] Γ(Z.left, W)}
    (hP : letI := pullAlgebra f (hW.trans hVU); IsDifferentialOperatorLE Γ(X.left, U) N P) :
    ∃ φ, transferFormValue f hU c hn hV cV hm hVU hW φ = P := by
  let := pullAlgebra f (hW.trans hVU)
  have := pullAlgebra_isScalarTower f (hW.trans hVU)
  obtain ⟨q, rfl⟩ := c.exists_transferOperator_eq Γ(Z.left, W) hP
  refine ⟨(transferFormEquiv f hV cV hm hU c hn hW (hW.trans hVU)).symm
    (transferSection f hU c W (hW.trans hVU) q), ?_⟩
  rw [transferFormValue_eq, AddEquiv.apply_symm_apply]
  exact LinearMap.ext (transferSection_apply f hU c (hW.trans hVU) q)

end ClassicalLanglands
