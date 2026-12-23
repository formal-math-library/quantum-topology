/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.DualityTarget
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.FormSwap
import Canon.Lemmas.ClassicalLanglands.TopForm.DualityGenerator

/-!
# The exchange of the two actions on `D_X ⊗ ω⁻¹`

The transposition of operators from top forms to functions is an involution which exchanges
composition after with composition before the transpose, so it gives an isomorphism of the
bimodule `D_X ⊗ ω⁻¹` with the one in which the two factors of `D_X ⊗_k D_X` are exchanged.

## Main definitions

* `ClassicalLanglands.biOperatorSwap`: the exchange of the factors of `D_X ⊗_k D_X`.
* `ClassicalLanglands.dualityTargetSwap`: the exchange of the actions on `D_X ⊗ ω⁻¹`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry TensorProduct

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The exchange of the factors of `D_X(U) ⊗_k D_X(U)`, as a map of presheaves. -/
def biOperatorSwapPresheaf : biOperatorPresheaf X ⟶ biOperatorPresheaf X where
  app U := RingCat.ofHom (Algebra.TensorProduct.comm k (differentialOperatorsOn X U.unop)
    (differentialOperatorsOn X U.unop)).toAlgHom.toRingHom
  naturality U V i := by
    have h : (Algebra.TensorProduct.comm k (differentialOperatorsOn X V.unop)
        (differentialOperatorsOn X V.unop)).toAlgHom.comp (restrictBiOperators X i.unop.le) =
        (restrictBiOperators X i.unop.le).comp (Algebra.TensorProduct.comm k
          (differentialOperatorsOn X U.unop) (differentialOperatorsOn X U.unop)).toAlgHom :=
      Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)
    exact congrArg (fun f => RingCat.ofHom (AlgHom.toRingHom f)) h

theorem biOperatorSwapPresheaf_comp :
    biOperatorSwapPresheaf X ≫ biOperatorSwapPresheaf X = 𝟙 _ := by
  refine NatTrans.ext (funext fun U => RingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (Algebra.TensorProduct.comm k (differentialOperatorsOn X U.unop)
    (differentialOperatorsOn X U.unop)).symm_apply_apply a

/-- The exchange of the two factors of `D_X ⊗_k D_X`. -/
def biOperatorSwap : biOperatorSheaf X ⟶ biOperatorSheaf X :=
  ⟨sheafifyMap (Opens.grothendieckTopology X.left) (biOperatorSwapPresheaf X)⟩

theorem toBiOperatorSheaf_biOperatorSwap :
    toBiOperatorSheaf X ≫ (biOperatorSwap X).hom =
      biOperatorSwapPresheaf X ≫ toBiOperatorSheaf X :=
  (toSheafify_naturality (Opens.grothendieckTopology X.left) (biOperatorSwapPresheaf X)).symm

theorem biOperatorSwap_comp : biOperatorSwap X ≫ biOperatorSwap X = 𝟙 _ :=
  ObjectProperty.hom_ext _ ((sheafifyMap_comp _ _ _).symm.trans
    ((congrArg _ (biOperatorSwapPresheaf_comp X)).trans (sheafifyMap_id _ _)))

theorem firstFactorPresheaf_swap :
    firstFactorPresheaf X ≫ biOperatorSwapPresheaf X = secondFactorPresheaf X :=
  NatTrans.ext (funext fun _ => RingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem secondFactorPresheaf_swap :
    secondFactorPresheaf X ≫ biOperatorSwapPresheaf X = firstFactorPresheaf X :=
  NatTrans.ext (funext fun _ => RingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem firstFactor_biOperatorSwap : firstFactor X ≫ biOperatorSwap X = secondFactor X :=
  ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (firstFactorPresheaf X ≫ ·) (toBiOperatorSheaf_biOperatorSwap X)).trans
      (((Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ toBiOperatorSheaf X) (firstFactorPresheaf_swap X)))))

theorem secondFactor_biOperatorSwap : secondFactor X ≫ biOperatorSwap X = firstFactor X :=
  ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (secondFactorPresheaf X ≫ ·) (toBiOperatorSheaf_biOperatorSwap X)).trans
      (((Category.assoc _ _ _).symm).trans
        (congrArg (· ≫ toBiOperatorSheaf X) (secondFactorPresheaf_swap X)))))

end Ring

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

variable {U : X.left.Opens}

/-- The transpose of a sum of operators is the sum of the transposes, on forms. -/
theorem transposeApply_add {W : X.left.Opens} (P Q : differentialOperatorsOn X W)
    (ξ : TopForm X W) :
    transposeApply X (P + Q) W le_rfl ξ =
      transposeApply X P W le_rfl ξ + transposeApply X Q W le_rfl ξ :=
  congrArg (fun φ : (formOperatorsOn X W)ᵐᵒᵖ => φ.unop.1 ⟨W, le_rfl⟩ ξ)
    (map_add (transpose X W) P Q)

/-- The transpose of a product of operators is the product of the transposes in the other order, on
forms. -/
theorem transposeApply_mul {W : X.left.Opens} (P Q : differentialOperatorsOn X W)
    (ξ : TopForm X W) :
    transposeApply X (P * Q) W le_rfl ξ =
      transposeApply X Q W le_rfl (transposeApply X P W le_rfl ξ) :=
  have h : transposeApply X (P * Q) W le_rfl =
      transposeApply X Q W le_rfl * transposeApply X P W le_rfl :=
    congrArg (fun φ : (formOperatorsOn X W)ᵐᵒᵖ => φ.unop.1 ⟨W, le_rfl⟩)
      (map_mul (transpose X W) P Q)
  LinearMap.congr_fun h ξ

/-- The transposition of operators from forms to functions is additive. -/
theorem swapFormHom_add (Ψ Φ : formHomsOn X U) :
    swapFormHom (Ψ + Φ) = swapFormHom Ψ + swapFormHom Φ := by
  refine swapFormHom_eq fun V ξ W η => ?_
  have e : formHomsOn.eval (Ψ + Φ) ⟨W.1, W.2.trans V.2⟩ η =
      formHomsOn.eval Ψ ⟨W.1, W.2.trans V.2⟩ η + formHomsOn.eval Φ ⟨W.1, W.2.trans V.2⟩ η :=
    Subtype.ext (funext fun _ => LinearMap.add_comp _ _ _)
  refine ((congrArg (fun P => transposeApply X P W.1 le_rfl (TopForm.restrict W.2 ξ)) e).trans
    (transposeApply_add _ _ _)).trans ?_
  refine (congrArg₂ (· + ·) (isSwapValue_swapFormHom Ψ V ξ W η)
    (isSwapValue_swapFormHom Φ V ξ W η)).trans ?_
  exact ((congrArg (· • η) (map_add (restrictSections X W.2) _ _)).trans (add_smul _ _ _)).symm

/-- The transposition commutes with restriction. -/
theorem swapFormHom_restrict {U' : X.left.Opens} (h : U' ≤ U) (Ψ : formHomsOn X U) :
    swapFormHom (restrictFormHoms h Ψ) = restrictFormHoms h (swapFormHom Ψ) :=
  swapFormHom_eq fun V ξ W η => by
    have h₁ := isSwapValue_swapFormHom Ψ ⟨V.1, V.2.trans h⟩ ξ W η
    have h₂ := eval_restrictFormHoms h Ψ (W.2.trans V.2) η
    revert h₁
    induction @TopForm.restrict _ _ X using of_forall_value with
    | h r =>
      exact fun h₁ =>
        (congrArg (fun P => transposeApply X P W.1 le_rfl (r W.2 ξ)) h₂).trans h₁

/-- The transpose of an operator after `Ψ` is the transpose of `Ψ` after the transpose. -/
theorem swapFormHom_postcomp (P : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    swapFormHom (formHomPostcomp P Ψ) = formHomPrecomp X P (swapFormHom Ψ) := by
  refine swapFormHom_eq fun V ξ W η => ?_
  let hW : W.1 ≤ U := W.2.trans V.2
  have e : formHomsOn.eval (formHomPostcomp P Ψ) ⟨W.1, hW⟩ η =
      restrictOperators X hW P * formHomsOn.eval Ψ ⟨W.1, hW⟩ η :=
    Subtype.ext (funext fun _ => LinearMap.ext fun _ => rfl)
  refine ((congrArg (fun Q => transposeApply X Q W.1 le_rfl (TopForm.restrict W.2 ξ)) e).trans
    (transposeApply_mul _ _ _)).trans ?_
  exact (congrArg (transposeApply X (formHomsOn.eval Ψ ⟨W.1, hW⟩ η) W.1 le_rfl)
    (restrict_transposeApply V.2 W.2 hW P ξ).symm).trans
      (isSwapValue_swapFormHom Ψ V (transposeApply X P V.1 V.2 ξ) W η)

/-- The operator of a transpose in a chart is the transposition of the operator. -/
theorem chartOperator_swapFormHom {n : ℕ} {T : X.left.Opens} (hT : IsAffineOpen T)
    (c : CoordinateSystem k Γ(X.left, T) (Fin n)) (hn : T ≤ dimensionLocus X n) (hTU : T ≤ U)
    (Ψ : formHomsOn X U) :
    chartOperator hT c hn hTU (swapFormHom Ψ) =
      ((differentialFrameOn X hT c).transposeEquiv (chartOperator hT c hn hTU Ψ)).unop := by
  refine Subtype.ext (funext fun S => LinearMap.ext fun a => ?_)
  obtain ⟨ξ, rfl⟩ := (formCoordEquiv hT c hn S.2).surjective a
  exact (chartOperator_formCoord hT c hn hTU (swapFormHom Ψ) S ξ).trans
    ((isSwapValue_swapFormHom Ψ ⟨S.1, S.2.trans hTU⟩ ξ).unique
      (isSwapValue_chart hT c hn hTU Ψ S.2 ξ))

/-- The transposition is an involution. -/
theorem swapFormHom_swapFormHom (Ψ : formHomsOn X U) : swapFormHom (swapFormHom Ψ) = Ψ := by
  refine formHomsOn_ext fun V ξ => sections_ext_nhds X fun x hx => ?_
  obtain ⟨m, T, hT, hxT, haff, ⟨c⟩⟩ := exists_coordinateChart (U := V.1) (x := x) hx
  have hTV : T ≤ V.1 := hT.trans inf_le_left
  have hn : T ≤ dimensionLocus X m := hT.trans inf_le_right
  refine ⟨T, hTV, hxT, ((swapFormHom (swapFormHom Ψ)).2.1 V ⟨T, hTV.trans V.2⟩ hTV ξ).trans
    (Eq.trans ?_ (Ψ.2.1 V ⟨T, hTV.trans V.2⟩ hTV ξ).symm)⟩
  refine (chartOperator_formCoord haff c hn (hTV.trans V.2) _ ⟨T, le_rfl⟩ _).symm.trans
    (Eq.trans ?_ (chartOperator_formCoord haff c hn (hTV.trans V.2) Ψ ⟨T, le_rfl⟩ _))
  rw [chartOperator_swapFormHom, chartOperator_swapFormHom,
    DifferentialFrame.transposeEquiv_unop_transposeEquiv]

/-- The transpose of `Ψ` after a transpose is the operator after the transpose of `Ψ`. -/
theorem swapFormHom_precomp (Q : differentialOperatorsOn X U) (Ψ : formHomsOn X U) :
    swapFormHom (formHomPrecomp X Q Ψ) = formHomPostcomp Q (swapFormHom Ψ) := by
  have h := congrArg swapFormHom (swapFormHom_postcomp Q (swapFormHom Ψ))
  rw [swapFormHom_swapFormHom, swapFormHom_swapFormHom] at h
  exact h.symm

/-- The transposition exchanges the two actions. -/
theorem swapFormHom_action (a : BiOperators X U) (Ψ : formHomsOn X U) :
    swapFormHom (formHomAction X U a Ψ) =
      formHomAction X U (Algebra.TensorProduct.comm k _ _ a) (swapFormHom Ψ) := by
  let s : formHomsOn X U →+ formHomsOn X U := AddMonoidHom.mk' swapFormHom swapFormHom_add
  induction a using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply]
    exact s.map_zero
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, swapFormHom_add, ha, hb]
  | tmul P Q =>
    refine (swapFormHom_postcomp P (formHomPrecomp X Q Ψ)).trans ?_
    exact (congrArg (fun Φ => formHomPrecomp X P Φ) (swapFormHom_precomp Q Ψ)).trans
      (formHomsOn_ext fun _ _ => rfl)

variable (X)

/-- The exchanged action of the image of an operator is that of its exchange. -/
theorem toBiOperatorSheaf_swap_apply (U : (Opens X.left)ᵒᵖ) (a : BiOperators X U.unop) :
    (biOperatorSwap X).hom.app U ((toBiOperatorSheaf X).app U a) =
      (toBiOperatorSheaf X).app U (Algebra.TensorProduct.comm k _ _ a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toBiOperatorSheaf_biOperatorSwap X) U) a

/-- The transposition followed by the map to `D_X ⊗ ω⁻¹`. -/
def swapToTarget (U : (Opens X.left)ᵒᵖ) : formHomsOn X U.unop →+ (dualityTarget X).val.obj U :=
  (dualityTargetSection X U.unop).comp (AddMonoidHom.mk' swapFormHom swapFormHom_add)

theorem swapToTarget_restrict {U V : (Opens X.left)ᵒᵖ} (i : U ⟶ V)
    (Ψ : formHomsOn X U.unop) :
    swapToTarget X V (restrictFormHoms i.unop.le Ψ) =
      (dualityTarget X).val.map i (swapToTarget X U Ψ) :=
  (congrArg (dualityTargetSection X V.unop) (swapFormHom_restrict i.unop.le Ψ)).trans
    (restrictSection_dualityTargetSection X i.unop.le (swapFormHom Ψ)).symm

theorem swapToTarget_action (U : (Opens X.left)ᵒᵖ) (a : BiOperators X U.unop)
    (Ψ : formHomsOn X U.unop) :
    swapToTarget X U (formHomAction X U.unop a Ψ) =
      (biOperatorSwap X).hom.app U ((toBiOperatorSheaf X).app U a) •
        (show (dualityTarget X).val.obj U from swapToTarget X U Ψ) := by
  rw [toBiOperatorSheaf_swap_apply]
  exact (congrArg (dualityTargetSection X U.unop) (swapFormHom_action a Ψ)).trans
    (dualityTargetSection_action X _ _)

/-- The transposition on presheaves, into the sheaf with the exchanged action. -/
def formHomSwap : formHomObj X ⟶ (PresheafOfModules.restrictScalars (toBiOperatorSheaf X)).obj
    ((SheafOfModules.restrictScalars (biOperatorSwap X)).obj (dualityTarget X)).val :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (swapToTarget X U)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun Ψ : formHomsOn X U.unop => swapToTarget_restrict X i Ψ) }
    fun U (a : BiOperators X U.unop) (Ψ : formHomsOn X U.unop) => swapToTarget_action X U a Ψ

/-- The exchange of the two actions on `D_X ⊗ ω⁻¹`. -/
def dualityTargetSwap :
    dualityTarget X ⟶ (SheafOfModules.restrictScalars (biOperatorSwap X)).obj (dualityTarget X) :=
  (PresheafOfModules.sheafificationHomEquiv (toBiOperatorSheaf X) (P := formHomObj X)
    (F := (SheafOfModules.restrictScalars (biOperatorSwap X)).obj (dualityTarget X))).symm
      (formHomSwap X)

/-- The exchange on the image of an operator from forms to functions. -/
theorem dualityTargetSwap_dualityTargetSection (V : X.left.Opens) (Ψ : formHomsOn X V) :
    ((dualityTargetSwap X).val.app (op V) (dualityTargetSection X V Ψ) :
        (dualityTarget X).val.obj (op V)) =
      dualityTargetSection X V (swapFormHom Ψ) := by
  have h := (PresheafOfModules.sheafificationHomEquiv (toBiOperatorSheaf X) (P := formHomObj X)
    (F := (SheafOfModules.restrictScalars (biOperatorSwap X)).obj (dualityTarget X))
      ).apply_symm_apply (formHomSwap X)
  exact congrArg (fun f : formHomObj X ⟶ (PresheafOfModules.restrictScalars
    (toBiOperatorSheaf X)).obj ((SheafOfModules.restrictScalars (biOperatorSwap X)).obj
      (dualityTarget X)).val => f.app (op V) Ψ) h

variable {X} {n : ℕ} {T : X.left.Opens} (hT : IsAffineOpen T)
  (c : CoordinateSystem k Γ(X.left, T) (Fin n)) (hn : T ≤ dimensionLocus X n)

/-- The value on the coordinate derivations is its own transpose. -/
theorem swapFormHom_coordinateFormHom :
    swapFormHom (coordinateFormHom hT c hn) = coordinateFormHom hT c hn := by
  have h : chartOperator hT c hn le_rfl (coordinateFormHom hT c hn) = 1 :=
    Subtype.ext (funext fun S => LinearMap.ext fun a => by
      obtain ⟨ξ, rfl⟩ := (formCoordEquiv hT c hn S.2).surjective a
      exact chartOperator_formCoord hT c hn le_rfl (coordinateFormHom hT c hn) S ξ)
  refine swapFormHom_eq fun V ξ => Eq.mp (congrArg (IsSwapValue _ V ξ) ?_)
    (isSwapValue_chart hT c hn le_rfl (coordinateFormHom hT c hn) V.2 ξ)
  rw [h, map_one]
  rfl

/-- The exchange fixes the generator of a chart. -/
theorem dualityTargetSwap_dualityGenerator :
    ((dualityTargetSwap X).val.app (op T) (dualityGenerator hT c hn) :
        (dualityTarget X).val.obj (op T)) = dualityGenerator hT c hn :=
  (dualityTargetSwap_dualityTargetSection X T _).trans
    (congrArg (dualityTargetSection X T) (swapFormHom_coordinateFormHom hT c hn))

end ClassicalLanglands

end
