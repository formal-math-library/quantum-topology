/-
Products over classes of a pair of families joined class by class.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.ClassValue

/-!
# Sums of products

Given, for each class, an identification of the tensor product of the spaces of two families with
the space of a third, the tensor product of the products over two sets of classes is the product
of the third family over a set containing both.  The identification is natural for the values,
and it is associative, unital and symmetric when the given ones are so.

## Main definitions

* `FieldTheoryResults.RTDefect.IsSumUnits`: coordinates compatible with the identifications.
* `FieldTheoryResults.RTDefect.classSum`: the identification of products.

## Main results

* `FieldTheoryResults.RTDefect.classSum_classValue`: naturality.
* `FieldTheoryResults.RTDefect.classSum_assoc`, `FieldTheoryResults.RTDefect.classSum_comm`,
  `FieldTheoryResults.RTDefect.classSum_left_unit`, `FieldTheoryResults.RTDefect.classSum_right_unit`: coherence.
-/

open Function
open scoped TensorProduct

noncomputable section

universe w v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w}
  {V W U V' W' U' X T : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)] [∀ r, AddCommGroup (U r)] [∀ r, Module k (U r)]
  [∀ r, AddCommGroup (V' r)] [∀ r, Module k (V' r)] [∀ r, AddCommGroup (W' r)]
  [∀ r, Module k (W' r)] [∀ r, AddCommGroup (U' r)] [∀ r, Module k (U' r)]
  [∀ r, AddCommGroup (X r)] [∀ r, Module k (X r)] [∀ r, AddCommGroup (T r)] [∀ r, Module k (T r)]
  {Jₛ Jₜ J J' : Finset K}

/-- The identifications of the classes multiply the coordinates outside the sets. -/
def IsSumUnits (P : ∀ r, V r ⊗[k] W r ≃ₗ[k] U r) (u : ClassUnits k Jₛ V) (w : ClassUnits k Jₜ W)
    (uU : ClassUnits k J U) : Prop :=
  ∀ r (hs : r ∉ Jₛ) (ht : r ∉ Jₜ) (h : r ∉ J) a b,
    uU r h (P r (a ⊗ₜ b)) = u r hs a * w r ht b

/-- The tensor product of two products is the product of the third family over a set containing
both. -/
def classSum (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J) (u : ClassUnits k Jₛ V) (w : ClassUnits k Jₜ W)
    (P : ∀ r, V r ⊗[k] W r ≃ₗ[k] U r) :
    classProduct k Jₛ V ⊗[k] classProduct k Jₜ W ≃ₗ[k] classProduct k J U :=
  ((TensorProduct.congr (classExtend hs u) (classExtend ht w)).trans (classTensor V W J)).trans
    (PiTensorProduct.congr fun i => P (classIndex J i))

variable {hs : Jₛ ⊆ J} {ht : Jₜ ⊆ J} {u : ClassUnits k Jₛ V} {w : ClassUnits k Jₜ W}
  {P : ∀ r, V r ⊗[k] W r ≃ₗ[k] U r} {uU : ClassUnits k J U}

/-- The identification of two pure tensors. -/
theorem classSum_tmul [DecidableEq K] (x : ∀ r, V r) (y : ∀ r, W r) :
    classSum hs ht u w P (classTprod k Jₛ x ⊗ₜ classTprod k Jₜ y) =
      classTprod k J fun r => P r (fillUnits u x r ⊗ₜ fillUnits w y r) := by
  simp only [classSum, LinearEquiv.trans_apply, TensorProduct.congr_tmul, classExtend_classTprod,
    classTensor_tmul]
  exact PiTensorProduct.congr_tprod _ _

/-- Filling the values of a sum is joining the filled values. -/
theorem fillUnits_sum [DecidableEq K]
    (hs : Jₛ ⊆ J) (ht : Jₜ ⊆ J)
    (hP : IsSumUnits P u w uU) (x : ∀ r, V r) (y : ∀ r, W r) :
    fillUnits uU (fun r => P r (fillUnits u x r ⊗ₜ fillUnits w y r)) =
      fun r => P r (fillUnits u x r ⊗ₜ fillUnits w y r) := by
  funext r
  by_cases hr : r ∈ J
  · simp [fillUnits, hr]
  · have h₁ : r ∉ Jₛ := fun h' => hr (hs h')
    have h₂ : r ∉ Jₜ := fun h' => hr (ht h')
    simp only [fillUnits, hr, h₁, h₂, dite_false]
    rw [LinearEquiv.symm_apply_eq, hP r h₁ h₂ hr, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, mul_one]

/-- **Naturality.**  Values of classes which respect the identifications respect the sums, the
exponents added. -/
theorem classSum_classValue {κ : k} (hκ : κ ≠ 0) (n n' : ℤ) {Jₛ' Jₜ' Jᵤ Jᵤ' : Finset K}
    {hu : Jₛ ⊆ Jᵤ} {hw : Jₜ ⊆ Jᵤ} {hu' : Jₛ' ⊆ Jᵤ'} {hw' : Jₜ' ⊆ Jᵤ'} (hJ : Jᵤ ⊆ J)
    (hJ' : Jᵤ' ⊆ J) {u' : ClassUnits k Jₛ' V'} {w' : ClassUnits k Jₜ' W'}
    {P' : ∀ r, V' r ⊗[k] W' r ≃ₗ[k] U' r} {uU : ClassUnits k Jᵤ U} {uU' : ClassUnits k Jᵤ' U'}
    (hP : IsSumUnits P u w uU) (hP' : IsSumUnits P' u' w' uU') {f : ∀ r, V r →ₗ[k] V' r}
    {g : ∀ r, W r →ₗ[k] W' r} {h : ∀ r, U r →ₗ[k] U' r}
    (hh : ∀ r ∈ J, ∀ a b, h r (P r (a ⊗ₜ b)) = P' r (f r a ⊗ₜ g r b)) :
    (classValue κ (n + n') hJ hJ' uU uU' h).comp (classSum hu hw u w P).toLinearMap =
      (classSum hu' hw' u' w' P').toLinearMap.comp
        (TensorProduct.map (classValue κ n (hu.trans hJ) (hu'.trans hJ') u u' f)
          (classValue κ n' (hw.trans hJ) (hw'.trans hJ') w w' g)) := by
  classical
  rw [classValue, classValue, classValue, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, LinearMap.smul_comp, smul_smul, LinearMap.comp_smul,
    zpow_add₀ hκ]
  refine congrArg ((κ ^ n * κ ^ n') • ·) (classProduct_ext₂ fun x y => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul]
  refine (classExtend hJ' uU').injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, classSum_tmul, classExtend_classTprod, classMap_classTprod,
    fillUnits_sum hu hw hP]
  rw [← LinearEquiv.coe_coe (classExtend hJ' uU')]
  have hsum : ∀ z, classExtend hJ' uU' (classSum hu' hw' u' w' P' z) =
      classSum (hu'.trans hJ') (hw'.trans hJ') u' w' P' z := fun z =>
    LinearMap.congr_fun (f := (classExtend hJ' uU').toLinearMap.comp
      (classSum hu' hw' u' w' P').toLinearMap)
      (g := (classSum (hu'.trans hJ') (hw'.trans hJ') u' w' P').toLinearMap)
      (classProduct_ext₂ fun x y => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, classSum_tmul,
          classExtend_classTprod, fillUnits_sum hu' hw' hP']) z
  rw [LinearEquiv.coe_coe, hsum]
  simp only [classSum, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply, classTensor_tmul]
  exact ((PiTensorProduct.congr_tprod _ _).trans
    (classTprod_congr fun r hr => (hh r hr _ _).symm)).symm

section Coherence

variable {Jₘ Jₗ Jᵤ : Finset K}

/-- **Associativity.**  Sums in the two bracketings correspond under maps of classes which join
the identifications of the two bracketings. -/
theorem classSum_assoc {hl : J ⊆ Jₗ} {hx : Jₘ ⊆ Jₗ} {hy : Jₜ ⊆ J'} {hy' : Jₘ ⊆ J'}
    {hl' : Jₛ ⊆ Jᵤ} {hx' : J' ⊆ Jᵤ} {x : ClassUnits k Jₘ X} {uT : ClassUnits k J' T}
    {Q : ∀ r, U r ⊗[k] X r ≃ₗ[k] V' r} {P₂ : ∀ r, W r ⊗[k] X r ≃ₗ[k] T r}
    {Q' : ∀ r, V r ⊗[k] T r ≃ₗ[k] W' r} {uL : ClassUnits k Jₗ V'} {uL' : ClassUnits k Jᵤ W'}
    (hP : IsSumUnits P u w uU) (hQ : IsSumUnits Q uU x uL) (hP₂ : IsSumUnits P₂ w x uT)
    (hQ' : IsSumUnits Q' u uT uL') {F : Finset K} (hF : Jₗ ⊆ F) (hF' : Jᵤ ⊆ F)
    {f : ∀ r, V' r →ₗ[k] W' r}
    (hf : ∀ r ∈ F, ∀ a b c, f r (Q r (P r (a ⊗ₜ b) ⊗ₜ c)) = Q' r (a ⊗ₜ P₂ r (b ⊗ₜ c)))
    (a : classProduct k Jₛ V) (b : classProduct k Jₜ W) (c : classProduct k Jₘ X) :
    classTransfer hF hF' uL uL' f
        (classSum hl hx uU x Q (classSum hs ht u w P (a ⊗ₜ b) ⊗ₜ c)) =
      classSum hl' hx' u uT Q' (a ⊗ₜ classSum hy hy' w x P₂ (b ⊗ₜ c)) := by
  classical
  refine LinearMap.congr_fun
    (f := (classTransfer hF hF' uL uL' f).comp ((classSum hl hx uU x Q).toLinearMap.comp
      ((TensorProduct.mk k _ _).flip c ∘ₗ (classSum hs ht u w P).toLinearMap)))
    (g := (classSum hl' hx' u uT Q').toLinearMap.comp
      ((TensorProduct.map LinearMap.id ((classSum hy hy' w x P₂).toLinearMap.comp
        ((TensorProduct.mk k _ _).flip c)))))
    (classProduct_ext₂ fun x₁ x₂ => ?_) (a ⊗ₜ b)
  refine LinearMap.congr_fun
    (f := (classTransfer hF hF' uL uL' f).comp ((classSum hl hx uU x Q).toLinearMap.comp
      (TensorProduct.mk k _ _ (classSum hs ht u w P (classTprod k Jₛ x₁ ⊗ₜ classTprod k Jₜ x₂)))))
    (g := (classSum hl' hx' u uT Q').toLinearMap.comp
      ((TensorProduct.mk k _ _ (classTprod k Jₛ x₁)).comp ((classSum hy hy' w x P₂).toLinearMap.comp
        (TensorProduct.mk k _ _ (classTprod k Jₜ x₂)))))
    (classProduct_ext fun x₃ => ?_) c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply, classSum_tmul]
  refine (classExtend hF' uL').injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, classExtend_classTprod, classMap_classTprod]
  rw [fillUnits_sum hl hx hQ, fillUnits_sum hl' hx' hQ', fillUnits_sum hs ht hP,
    fillUnits_sum hy hy' hP₂]
  exact classTprod_congr fun r hr => hf r hr _ _ _

/-- **Symmetry.**  Sums in the two orders correspond under maps of classes which join the
identifications of the two orders. -/
theorem classSum_comm {hu : Jₛ ⊆ J'} {hw : Jₜ ⊆ J'} {Q : ∀ r, W r ⊗[k] V r ≃ₗ[k] U' r}
    {uQ : ClassUnits k J' U'} (hP : IsSumUnits P u w uU) (hQ : IsSumUnits Q w u uQ) {F : Finset K}
    (hF : J ⊆ F) (hF' : J' ⊆ F) {f : ∀ r, U r →ₗ[k] U' r}
    (hf : ∀ r ∈ F, ∀ a b, f r (P r (a ⊗ₜ b)) = Q r (b ⊗ₜ a))
    (a : classProduct k Jₛ V) (b : classProduct k Jₜ W) :
    classTransfer hF hF' uU uQ f (classSum hs ht u w P (a ⊗ₜ b)) =
      classSum hw hu w u Q (b ⊗ₜ a) := by
  classical
  refine LinearMap.congr_fun
    (f := (classTransfer hF hF' uU uQ f).comp (classSum hs ht u w P).toLinearMap)
    (g := (classSum hw hu w u Q).toLinearMap.comp (TensorProduct.comm k _ _).toLinearMap)
    (classProduct_ext₂ fun x y => ?_) (a ⊗ₜ b)
  refine (classExtend hF' uQ).injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, TensorProduct.comm_tmul, classSum_tmul,
    classExtend_classTprod, fillUnits_sum hs ht hP, fillUnits_sum hw hu hQ, classMap_classTprod]
  exact classTprod_congr fun r hr => hf r hr _ _

/-- **Left unit.**  A factor over no class is dropped by maps of classes which drop its
coordinates. -/
theorem classSum_left_unit {J₀ : Finset K} (hJ₀ : ∀ r, r ∉ J₀) {h₀ : J₀ ⊆ J}
    {u₀ : ClassUnits k J₀ V} (hP : IsSumUnits P u₀ w uU) {F : Finset K} (hF : J ⊆ F)
    (hF' : Jₜ ⊆ F) {f : ∀ r, U r →ₗ[k] W r}
    (hf : ∀ r ∈ F, ∀ b, f r (P r ((u₀ r (hJ₀ r)).symm 1 ⊗ₜ b)) = b)
    (x : ∀ r, V r) (b : classProduct k Jₜ W) :
    classTransfer hF hF' uU w f (classSum h₀ ht u₀ w P (classTprod k J₀ x ⊗ₜ b)) = b := by
  classical
  refine LinearMap.congr_fun
    (f := (classTransfer hF hF' uU w f).comp ((classSum h₀ ht u₀ w P).toLinearMap.comp
      (TensorProduct.mk k _ _ (classTprod k J₀ x))))
    (g := LinearMap.id) (classProduct_ext fun y => ?_) b
  refine (classExtend hF' w).injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply, TensorProduct.mk_apply, classSum_tmul,
    classExtend_classTprod, fillUnits_sum h₀ ht hP, classMap_classTprod]
  exact classTprod_congr fun r hr => by simp [fillUnits, hJ₀ r, hf r hr]

/-- **Right unit.**  A last factor over no class is dropped by maps of classes which drop its
coordinates. -/
theorem classSum_right_unit {J₀ : Finset K} (hJ₀ : ∀ r, r ∉ J₀) {h₀ : J₀ ⊆ J}
    {w₀ : ClassUnits k J₀ W} (hP : IsSumUnits P u w₀ uU) {F : Finset K} (hF : J ⊆ F)
    (hF' : Jₛ ⊆ F) {f : ∀ r, U r →ₗ[k] V r}
    (hf : ∀ r ∈ F, ∀ a, f r (P r (a ⊗ₜ (w₀ r (hJ₀ r)).symm 1)) = a)
    (y : ∀ r, W r) (a : classProduct k Jₛ V) :
    classTransfer hF hF' uU u f (classSum hs h₀ u w₀ P (a ⊗ₜ classTprod k J₀ y)) = a := by
  classical
  refine LinearMap.congr_fun
    (f := (classTransfer hF hF' uU u f).comp ((classSum hs h₀ u w₀ P).toLinearMap.comp
      ((TensorProduct.mk k _ _).flip (classTprod k J₀ y))))
    (g := LinearMap.id) (classProduct_ext fun x => ?_) a
  refine (classExtend hF' u).injective ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    classSum_tmul, classExtend_classTprod, fillUnits_sum hs h₀ hP, classMap_classTprod]
  exact classTprod_congr fun r hr => by simp [fillUnits, hJ₀ r, hf r hr]

end Coherence

end FieldTheoryResults.RTDefect

end
