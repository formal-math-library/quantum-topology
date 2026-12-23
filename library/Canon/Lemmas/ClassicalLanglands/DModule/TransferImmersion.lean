/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageSliceBasis
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormFrame
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPresentation

/-!
# The transfer bimodule of an immersion in adapted coordinates

Let `f : Z → X` be a morphism of smooth schemes and `U` an affine open of `X` whose functions
surject onto those of its affine preimage `V`, with coordinates adapted to `Z`. The pullback of
functions, read in the frames of top forms of the coordinates, is a section `e₀` of `D_{X←Z}` over
`V`; functions on `U` and the tangent coordinate fields move to the right on it, it generates over
`D_X(U)` and it has no annihilator on the right.

## Main results

* `ClassicalLanglands.exists_coordinateSystem_deriv`
* `ClassicalLanglands.smul_transferImmersionGenerator`: functions move to the right.
* `ClassicalLanglands.op_smul_transferImmersionGenerator`: tangent fields move to the right.
* `ClassicalLanglands.exists_smul_transferImmersionGenerator_eq`: generation.
* `ClassicalLanglands.eq_zero_of_rightAction_transferImmersionGenerator`: torsion-freeness.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace Opposite

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))} (f : Z ⟶ X)
  {U : X.left.Opens} {r d : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin r ⊕ Fin d))
  (hπ : Function.Surjective (preimageSections f U))
  (hker : RingHom.ker (preimageSections f U) = c.subspaceIdeal)

omit [CharZero k] in
include hπ hker in
/-- The coordinates along the subspace are coordinates on the preimage. -/
theorem exists_coordinateSystem_deriv :
    ∃ c' : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin r), ∀ i a,
      c'.deriv i (preimageSections f U a) = preimageSections f U (c.deriv (.inl i) a) := by
  obtain ⟨e, he, -⟩ := exists_algEquiv_quotient_subspaceIdeal c _ hπ hker
  let : Algebra (Γ(X.left, U) ⧸ c.subspaceIdeal) Γ(Z.left, f.left ⁻¹ᵁ U) := e.toAlgHom.toAlgebra
  have : IsScalarTower k (Γ(X.left, U) ⧸ c.subspaceIdeal) Γ(Z.left, f.left ⁻¹ᵁ U) :=
    .of_algebraMap_eq fun a => (e.commutes a).symm
  have : IsLocalization (⊥ : Submonoid (Γ(X.left, U) ⧸ c.subspaceIdeal))
      (Γ(X.left, U) ⧸ c.subspaceIdeal) := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid (Γ(X.left, U) ⧸ c.subspaceIdeal))
      Γ(Z.left, f.left ⁻¹ᵁ U) :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid (Γ(X.left, U) ⧸ c.subspaceIdeal))
      ({ e with commutes' := fun _ => rfl } :
        (Γ(X.left, U) ⧸ c.subspaceIdeal) ≃ₐ[Γ(X.left, U) ⧸ c.subspaceIdeal] _)
  refine ⟨c.quotient.localization ⊥ _, fun i a => ?_⟩
  rw [← he, ← he]
  exact (c.quotient.deriv_localization ⊥ _ i _).trans (congrArg e (c.deriv_quotient_mk i a))

variable [Smooth Z.hom] [Smooth X.hom] (hU : IsAffineOpen U) (hV : IsAffineOpen (f.left ⁻¹ᵁ U))
  (c' : CoordinateSystem k Γ(Z.left, f.left ⁻¹ᵁ U) (Fin r))
  (hnZ : f.left ⁻¹ᵁ U ≤ dimensionLocus Z r) (hnX : U ≤ dimensionLocus X (r + d))

/-- The sections of the transfer bimodule over the preimage, in the frames of top forms of the
adapted coordinates. -/
def transferImmersionFrame : (transferBimoduleLeft f).carrier.obj (op (f.left ⁻¹ᵁ U)) ≃+
    (functionSetting f).operators (f.left ⁻¹ᵁ U) :=
  transferFormEquiv f hV c' hnZ hU (c.reindex finSumFinEquiv) hnX le_rfl le_rfl

/-- The pullback of functions in the frames of top forms of adapted coordinates. -/
def transferImmersionGenerator : (transferBimoduleLeft f).carrier.obj (op (f.left ⁻¹ᵁ U)) :=
  (transferImmersionFrame f c hU hV c' hnZ hnX).symm (pullbackOperator f _)

/-- The generator is the pullback of functions in the frames. -/
theorem transferImmersionFrame_generator :
    transferImmersionFrame f c hU hV c' hnZ hnX (transferImmersionGenerator f c hU hV c' hnZ hnX) =
      pullbackOperator f _ :=
  AddEquiv.apply_symm_apply _ _

omit [CharZero k] [Smooth Z.hom] [Smooth X.hom] in
/-- The value of the pullback after an operator of the target. -/
theorem transferPrecompose_pullbackOperator_apply {V : Z.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U)
    (P : differentialOperatorsOn X U) (a : Γ(X.left, U)) :
    (transferPrecompose f h P (pullbackOperator f V)).1 ⟨(U, V), le_rfl, h⟩ a =
      pullbackSections f h (P.1 ⟨U, le_rfl⟩ a) := by
  change pullbackSections f _ (P.1 ⟨U ⊓ U, inf_le_right⟩ (restrictSections X inf_le_left a)) = _
  rw [← P.2.1 ⟨U, le_rfl⟩ ⟨U ⊓ U, inf_le_right⟩ inf_le_left]
  exact (pullbackSections_restrict f _ (inf_le_left : U ⊓ U ≤ U) _).symm

/-- An operator on `U` acts by composition with its transposition in the frames. -/
theorem transferImmersionFrame_smul (P : differentialOperatorsOn X U)
    (t : (transferBimoduleLeft f).carrier.obj (op (f.left ⁻¹ᵁ U))) :
    transferImmersionFrame f c hU hV c' hnZ hnX
        (operatorScalar f (operatorsToPushforward f) P • t) =
      transferPrecompose f le_rfl
        ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).transposeEquiv P).unop
        (transferImmersionFrame f c hU hV c' hnZ hnX t) :=
  (congrArg _ ((formRelativeAction f).smul_toGerms le_rfl P t)).trans
    (transferFormEquiv_formPrecompose f hV c' hnZ hU (c.reindex finSumFinEquiv) hnX le_rfl
      le_rfl P t)

/-- An operator on the preimage acts from the right by composition with its transposition. -/
theorem transferImmersionFrame_rightAction (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (t : (transferBimoduleLeft f).carrier.obj (op (f.left ⁻¹ᵁ U))) :
    transferImmersionFrame f c hU hV c' hnZ hnX
        (rightAction f (transferBimoduleLeft f) Q t) =
      transferLeftAction f _ ((differentialFrameOn Z hV c').transposeEquiv Q).unop
        (transferImmersionFrame f c hU hV c' hnZ hnX t) := by
  refine (transferFormEquiv_formPostcompose f hV c' hnZ hU (c.reindex finSumFinEquiv) hnX le_rfl
    le_rfl Q t).trans ?_
  exact congrArg (fun R => transferLeftAction f _ R _) (Subtype.ext rfl)

/-- Two multiples of the generator agree if the transposed operators agree after the pullback. -/
theorem smul_transferImmersionGenerator_eq_rightAction (P : differentialOperatorsOn X U)
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (h : ∀ a, preimageSections f U
        (((differentialFrameOn X hU (c.reindex finSumFinEquiv)).transposeEquiv P).unop.1
          ⟨U, le_rfl⟩ a) =
      ((differentialFrameOn Z hV c').transposeEquiv Q).unop.1 ⟨f.left ⁻¹ᵁ U, le_rfl⟩
        (preimageSections f U a)) :
    operatorScalar f (operatorsToPushforward f) P •
        transferImmersionGenerator f c hU hV c' hnZ hnX =
      rightAction f (transferBimoduleLeft f) Q (transferImmersionGenerator f c hU hV c' hnZ hnX) :=
        by
  apply (transferImmersionFrame f c hU hV c' hnZ hnX).injective
  have hg := transferImmersionFrame_generator f c hU hV c' hnZ hnX
  refine (transferImmersionFrame_smul f c hU hV c' hnZ hnX P _).trans ?_
  refine Eq.trans ?_ (transferImmersionFrame_rightAction f c hU hV c' hnZ hnX Q _).symm
  refine (congrArg (transferPrecompose f le_rfl _) hg).trans ?_
  refine Eq.trans ?_ (congrArg (transferLeftAction f _ _) hg).symm
  refine functionSetting_ext_affine f hU le_rfl (LinearMap.ext fun a => ?_)
  refine (transferPrecompose_pullbackOperator_apply f le_rfl _ a).trans ((h a).trans ?_)
  exact (transferLeftAction_apply f ((differentialFrameOn Z hV c').transposeEquiv Q).unop
    (pullbackOperator f _) ⟨(U, _), le_rfl, le_rfl⟩ a).symm

omit [Smooth Z.hom] [Smooth X.hom] in
/-- The transposition of a frame fixes the functions. -/
theorem transposeEquiv_mulOn {Y : Over (Spec (CommRingCat.of k))} {W : Y.left.Opens}
    (hW : IsAffineOpen W) {n : ℕ} (cW : CoordinateSystem k Γ(Y.left, W) (Fin n))
    (b : Γ(Y.left, W)) :
    ((differentialFrameOn Y hW cW).transposeEquiv (mulOn Y W b)).unop = mulOn Y W b := by
  rw [← coe_differentialFrameOn_coeff Y hW cW, DifferentialFrame.transposeEquiv_coeff]
  rfl

/-- **Functions move to the right.** -/
theorem smul_transferImmersionGenerator (b : Γ(X.left, U)) :
    operatorScalar f (operatorsToPushforward f) (mulOn X U b) •
        transferImmersionGenerator f c hU hV c' hnZ hnX =
      rightAction f (transferBimoduleLeft f) (mulOn Z _ (preimageSections f U b))
        (transferImmersionGenerator f c hU hV c' hnZ hnX) := by
  refine smul_transferImmersionGenerator_eq_rightAction f c hU hV c' hnZ hnX _ _ fun a => ?_
  rw [transposeEquiv_mulOn hU (c.reindex finSumFinEquiv), transposeEquiv_mulOn hV c']
  exact (congrArg (fun x => preimageSections f U (x * a))
    (restrictSections_self X U b)).trans ((map_mul (preimageSections f U) b a).trans
      (congrArg (· * preimageSections f U a) (restrictSections_self Z _ _).symm))

include hπ in
/-- **The tangent coordinate fields move to the right.** -/
theorem op_smul_transferImmersionGenerator
    (hc' : ∀ i a, c'.deriv i (preimageSections f U a) =
      preimageSections f U (c.deriv (.inl i) a))
    (i : Fin r) (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (hQ : ∀ b, (evalOperators Z hV.isCompact Q).1 (preimageSections f U b) =
      preimageSections f U (c.deriv (.inl i) b)) :
    operatorScalar f (operatorsToPushforward f)
        ((differentialFrameOn X hU (c.reindex finSumFinEquiv)).op (Fin.castAdd d i)) •
        transferImmersionGenerator f c hU hV c' hnZ hnX =
      rightAction f (transferBimoduleLeft f) Q
        (transferImmersionGenerator f c hU hV c' hnZ hnX) := by
  obtain rfl : Q = (differentialFrameOn Z hV c').op i := by
    refine evalOperators_injective Z hV (Subtype.ext (LinearMap.ext fun x => ?_))
    obtain ⟨a, rfl⟩ := hπ x
    exact (hQ a).trans ((hc' i a).symm.trans
      (evalOperators_differentialFrameOn_op hV c' i _).symm)
  refine smul_transferImmersionGenerator_eq_rightAction f c hU hV c' hnZ hnX _ _ fun a => ?_
  rw [DifferentialFrame.transposeEquiv_op, DifferentialFrame.transposeEquiv_op]
  refine (map_neg (preimageSections f U) _).trans (congrArg Neg.neg ?_)
  have h₁ := evalOperators_differentialFrameOn_op hU (c.reindex finSumFinEquiv)
    (Fin.castAdd d i) a
  rw [evalOperators_apply] at h₁
  have h₂ := evalOperators_differentialFrameOn_op hV c' i (preimageSections f U a)
  rw [evalOperators_apply] at h₂
  refine (congrArg (preimageSections f U) h₁).trans (Eq.trans ?_ ((hc' i a).symm.trans h₂.symm))
  rw [c.deriv_reindex, finSumFinEquiv_symm_apply_castAdd]

include hπ in
/-- **The generator generates over the operators on `U`.** -/
theorem exists_smul_transferImmersionGenerator_eq
    (t : (transferBimoduleLeft f).carrier.obj (op (f.left ⁻¹ᵁ U))) :
    ∃ P : differentialOperatorsOn X U, operatorScalar f (operatorsToPushforward f) P •
      transferImmersionGenerator f c hU hV c' hnZ hnX = t := by
  let e := transferImmersionFrame f c hU hV c' hnZ hnX
  let := pullAlgebra f (le_refl (f.left ⁻¹ᵁ U))
  have := pullAlgebra_isScalarTower f (le_refl (f.left ⁻¹ᵁ U))
  obtain ⟨n, hn⟩ := exists_isOrderLE_value f hV.isCompact le_rfl (e t)
  obtain ⟨p, hp⟩ := (c.reindex finSumFinEquiv).exists_comp_operator_eq
    Γ(Z.left, f.left ⁻¹ᵁ U) hπ (n := n) (P := (e t).1 ⟨(U, f.left ⁻¹ᵁ U), le_rfl, le_rfl⟩)
    (isOrderLE_lmul_iff.1 (IsOrderLE.change id (fun _ => rfl) (fun _ => rfl) hn))
  obtain ⟨P₀, hP₀⟩ := exists_evalOperators_eq_operator X hU (c.reindex finSumFinEquiv) p
  let Φ := differentialFrameOn X hU (c.reindex finSumFinEquiv)
  obtain ⟨P, hP⟩ := Φ.transposeEquiv.surjective (MulOpposite.op P₀)
  refine ⟨P, e.injective ?_⟩
  rw [show e = _ from rfl, transferImmersionFrame_smul, hP, MulOpposite.unop_op,
    transferImmersionFrame_generator]
  refine functionSetting_ext_affine f hU le_rfl (LinearMap.ext fun a => ?_)
  refine (transferPrecompose_pullbackOperator_apply f le_rfl P₀ a).trans ?_
  rw [evalOperators_apply] at hP₀
  exact (congrArg (pullbackSections f _) (LinearMap.congr_fun hP₀ a)).trans
    (LinearMap.congr_fun hp a)

include hπ in
/-- **The generator has no annihilator on the right.** -/
theorem eq_zero_of_rightAction_transferImmersionGenerator
    (Q : differentialOperatorsOn Z (f.left ⁻¹ᵁ U))
    (hQ : rightAction f (transferBimoduleLeft f) Q
      (transferImmersionGenerator f c hU hV c' hnZ hnX) = 0) : Q = 0 := by
  let Φ := differentialFrameOn Z hV c'
  suffices h : (Φ.transposeEquiv Q).unop = 0 from
    Φ.transposeEquiv.injective (MulOpposite.unop_injective (h.trans (by rw [map_zero]; rfl)))
  have h₀ := congrArg (transferImmersionFrame f c hU hV c' hnZ hnX) hQ
  rw [map_zero] at h₀
  replace h₀ := ((congrArg (transferLeftAction f _ _)
    (transferImmersionFrame_generator f c hU hV c' hnZ hnX)).symm.trans
      (transferImmersionFrame_rightAction f c hU hV c' hnZ hnX Q _).symm).trans h₀
  refine evalOperators_injective Z hV (Subtype.ext (LinearMap.ext fun x => ?_))
  rw [map_zero, evalOperators_apply]
  obtain ⟨a, rfl⟩ := hπ x
  exact (transferLeftAction_apply f (Φ.transposeEquiv Q).unop (pullbackOperator f _)
    ⟨(U, _), le_rfl, le_rfl⟩ a).symm.trans
    (congrArg (fun φ : (functionSetting f).operators (f.left ⁻¹ᵁ U) =>
      φ.1 ⟨(U, _), le_rfl, le_rfl⟩ a) h₀)

end ClassicalLanglands
