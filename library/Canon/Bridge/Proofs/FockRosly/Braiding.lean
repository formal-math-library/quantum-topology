import Canon.Bridge.Proofs.FockRosly.CentralTwist
import Canon.Bridge.Proofs.FockRosly.Legs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence
import Canon.QuantumGroup.HadicWeightRepBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of weight representations by the universal R-matrix

For a symmetric form with the Cartan numbers of a datum of finite type, whatever its scale on each
component and on the centre, the universal R-matrix of the formal quantum group at the scalings
`(α i, α i)`, the exchange of the factors and the central factor give a braided structure on the
weight representations.

## Main definitions

* `Bridge.FockRosly.braidingMap`: the linear map of the braiding.
* `Bridge.FockRosly.braidedCategory`: the braided structure.

## Main results

* `Bridge.FockRosly.comm_comp_tensorAction`: the quantum group acts on a tensor product through
  the comultiplication on the exchanged factors.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory
open scoped TensorProduct

set_option maxSynthPendingDepth 3

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace ext_of_iSup_weightSpace
  tensorH tensorE tensorF)
open Canon.WeightRepresentation (rightFactor leftFactor)
open Canon (adicEval adicEval_C adicEval_intertwine)
open Canon.FormalQuantumGroup

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)]

/-- The action of the symbols on a tensor product of weight representations. -/
def tensorAction (M N : HadicWeightRep Λ B α) :
    Free ι ℂ →ₐ[ℂ] Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  symbolAction (M.tensorObj N)

/-- The value of the action on a tensor product at `H i`. -/
theorem tensorAction_H (M N : HadicWeightRep Λ B α) (i : ι) :
    tensorAction M N (freeH i) = tensorH M N (coroot B α i) :=
  symbolAction_H (M.tensorObj N) i

/-- The value of the action on a tensor product at `E i`. -/
theorem tensorAction_E (M N : HadicWeightRep Λ B α) (i : ι) :
    tensorAction M N (freeE i) = tensorE M N i :=
  symbolAction_E (M.tensorObj N) i

/-- The value of the action on a tensor product at `F i`. -/
theorem tensorAction_F (M N : HadicWeightRep Λ B α) (i : ι) :
    tensorAction M N (freeF i) = tensorF M N i :=
  symbolAction_F (M.tensorObj N) i

/-- Exchanged, the action on a tensor product is that of the comultiplication of the formal
quantum group. -/
theorem comm_comp_tensorAction (M N : HadicWeightRep Λ B α) (x : Free ι ℂ) :
    (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorAction M N x =
      adicEval (pairLegs (symbolAction N) (symbolAction M)) (comul (scaling B α) x) ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap := by
  suffices h : Set.range (FreeAlgebra.ι ℂ) ⊆
      (Canon.WeightRepresentation.intertwiner (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap
        (tensorAction M N)
        ((adicEval (pairLegs (symbolAction N) (symbolAction M))).comp (comul (scaling B α))) :
          Set (Free ι ℂ)) from
    Algebra.adjoin_le h ((FreeAlgebra.adjoin_range_ι ℂ (ι ⊕ ι ⊕ ι)).symm ▸ Algebra.mem_top)
  rintro _ ⟨i | i | i, rfl⟩
  · change (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorAction M N (freeH i) =
      adicEval _ (comul (scaling B α) (freeH i)) ∘ₗ _
    rw [tensorAction_H, show comul (scaling B α) (freeH i) =
        Canon.legSeries 0 (PowerSeries.C (freeH i)) + Canon.legSeries 1 (PowerSeries.C (freeH i))
        from by simp [comul, freeH], map_add, adicEval_pairLegs_legSeries_zero,
      adicEval_pairLegs_legSeries_one, adicEval_C, adicEval_C, symbolAction_H, symbolAction_H]
    exact TensorProduct.ext' fun v w => by
      simp [QuantumGroup.HadicWeightRep.tensorH_apply, add_comm]
  · change (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorAction M N (freeE i) =
      adicEval _ (comul (scaling B α) (freeE i)) ∘ₗ _
    rw [tensorAction_E, show comul (scaling B α) (freeE i) =
        Canon.legSeries 0 (PowerSeries.C (freeE i)) +
          Canon.legSeries 0 (kSeries (scaling B α) i (freeH i)) *
            Canon.legSeries 1 (PowerSeries.C (freeE i))
        from by simp [comul, freeE], map_add, map_mul, adicEval_pairLegs_legSeries_zero,
      adicEval_pairLegs_legSeries_zero, adicEval_pairLegs_legSeries_one, adicEval_C, adicEval_C,
      symbolAction_E, symbolAction_E, adicEval_kSeries]
    exact TensorProduct.ext' fun v w => by
      simp [tensorE, add_comm]
  · change (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorAction M N (freeF i) =
      adicEval _ (comul (scaling B α) (freeF i)) ∘ₗ _
    rw [tensorAction_F, show comul (scaling B α) (freeF i) =
        Canon.legSeries 0 (PowerSeries.C (freeF i)) *
            Canon.legSeries 1 (kSeries (scaling B α) i (-freeH i)) +
          Canon.legSeries 1 (PowerSeries.C (freeF i))
        from by simp [comul, freeF], map_add, map_mul, adicEval_pairLegs_legSeries_zero,
      adicEval_pairLegs_legSeries_one, adicEval_pairLegs_legSeries_one, adicEval_C, adicEval_C,
      symbolAction_F, symbolAction_F, adicEval_kSeries_neg]
    exact TensorProduct.ext' fun v w => by
      simp [tensorF, add_comm]

variable [Fintype ι] {D : Canon.CartanDatum ι}
  (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ)) (hD : D.IsFiniteType)
  {R : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ)}

include hA in
omit [Fintype ι] in
/-- Two legs kill the relations. -/
theorem adicEval_pairLegs_eq_zero (M N : HadicWeightRep Λ B α)
    {u : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ)}
    (hu : u ∈ relationIdeal (scaling B α) D.a 2) :
    adicEval (pairLegs (symbolAction M) (symbolAction N)) u = 0 :=
  adicEval_eq_zero_of_mem_closedSpan_legs _ (Fin.forall_fin_two.2
    ⟨fun r hr => by
      rw [← Canon.adicEval_map, ← Canon.legSeries, adicEval_pairLegs_legSeries_zero,
        adicEval_symbolAction_rel hA M hr, LinearMap.rTensor_zero],
    fun r hr => by
      rw [← Canon.adicEval_map, ← Canon.legSeries, adicEval_pairLegs_legSeries_one,
        adicEval_symbolAction_rel hA N hr, LinearMap.lTensor_zero]⟩) hu

include hA in
omit [Fintype ι] in
/-- Three legs kill the relations. -/
theorem adicEval_tripleLegs_eq_zero (L M N : HadicWeightRep Λ B α)
    {u : PowerSeries (⨂[ℂ] _ : Fin 3, Free ι ℂ)}
    (hu : u ∈ relationIdeal (scaling B α) D.a 3) :
    adicEval (tripleLegs (symbolAction L) (symbolAction M) (symbolAction N)) u = 0 := by
  refine adicEval_eq_zero_of_mem_closedSpan_legs _ (fun i r hr => ?_) hu
  match i with
  | 0 => rw [show (tripleLegs (symbolAction L) (symbolAction M) (symbolAction N)).comp
      (PiTensorProduct.singleAlgHom 0) =
        rightFactor.comp (rightFactor.comp (symbolAction L)) from AlgHom.ext fun x =>
            tripleLegs_zero (symbolAction L) (symbolAction M) (symbolAction N) x,
      adicEval_rightFactor, adicEval_rightFactor, adicEval_symbolAction_rel hA L hr,
      LinearMap.rTensor_zero, LinearMap.rTensor_zero]
  | 1 => rw [show (tripleLegs (symbolAction L) (symbolAction M) (symbolAction N)).comp
      (PiTensorProduct.singleAlgHom 1) =
        rightFactor.comp (leftFactor.comp (symbolAction M)) from AlgHom.ext fun x =>
            tripleLegs_one (symbolAction L) (symbolAction M) (symbolAction N) x,
      adicEval_rightFactor, adicEval_leftFactor, adicEval_symbolAction_rel hA M hr,
      LinearMap.lTensor_zero, LinearMap.rTensor_zero]
  | 2 => rw [show (tripleLegs (symbolAction L) (symbolAction M) (symbolAction N)).comp
      (PiTensorProduct.singleAlgHom 2) =
        leftFactor.comp (symbolAction N) from AlgHom.ext fun x =>
            tripleLegs_two (symbolAction L) (symbolAction M) (symbolAction N) x,
      adicEval_leftFactor, adicEval_symbolAction_rel hA N hr, LinearMap.lTensor_zero]

omit [Fintype ι] in
/-- Maps that intertwine the symbols intertwine series in two legs. -/
theorem map_comp_adicEval_pairLegs {M M' N N' : HadicWeightRep Λ B α}
    {f : M.M →ₗ[ℂ⟦X⟧] M'.M} {g : N.M →ₗ[ℂ⟦X⟧] N'.M}
    (hf : ∀ x, f ∘ₗ symbolAction M x = symbolAction M' x ∘ₗ f)
    (hg : ∀ x, g ∘ₗ symbolAction N x = symbolAction N' x ∘ₗ g)
    (u : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ)) :
    TensorProduct.map f g ∘ₗ adicEval (pairLegs (symbolAction M) (symbolAction N)) u =
      adicEval (pairLegs (symbolAction M') (symbolAction N')) u ∘ₗ TensorProduct.map f g := by
  refine adicEval_intertwine _ _ _ (intertwine_of_single
    (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · rw [pairLegs_zero, pairLegs_zero]
    exact TensorProduct.ext' fun v w => by
      simpa using congrArg (· ⊗ₜ[ℂ⟦X⟧] g w) (LinearMap.congr_fun (hf x) v)
  · rw [pairLegs_one, pairLegs_one]
    exact TensorProduct.ext' fun v w => by
      simpa using congrArg (f v ⊗ₜ[ℂ⟦X⟧] ·) (LinearMap.congr_fun (hg x) w)

include hA hD in
/-- The twist by the central part commutes with the action on the second factor. -/
theorem centralTwist_comp_lTensor (M N : HadicWeightRep Λ B α) (x : Free ι ℂ) :
    centralTwist (centralPart B α D) M N ∘ₗ (symbolAction N x).lTensor M.M =
      (symbolAction N x).lTensor M.M ∘ₗ centralTwist (centralPart B α D) M N := by
  suffices h : Set.range (FreeAlgebra.ι ℂ) ⊆
      (Canon.WeightRepresentation.intertwiner (centralTwist (centralPart B α D) M N)
        ((Canon.WeightRepresentation.leftFactor).comp (symbolAction N))
        ((Canon.WeightRepresentation.leftFactor).comp (symbolAction N)) : Set (Free ι ℂ)) from
    Algebra.adjoin_le h ((FreeAlgebra.adjoin_range_ι ℂ (ι ⊕ ι ⊕ ι)).symm ▸ Algebra.mem_top)
  rintro _ ⟨i | i | i, rfl⟩
  all_goals refine ext_tmul_weight fun l m v _ w hw => ?_
  · simp only [AlgHom.comp_apply, Canon.WeightRepresentation.leftFactor_apply,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, symbolAction, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, centralTwist_tmul _ M N v hw, mem_weightSpace.1 hw _,
      TensorProduct.tmul_smul, map_smul]
  · simp only [AlgHom.comp_apply, Canon.WeightRepresentation.leftFactor_apply,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, symbolAction, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr, Sum.elim_inl, centralTwist_tmul _ M N v hw,
      centralTwist_tmul _ M N v (QuantumGroup.HadicWeightRep.E_mem_weightSpace N i hw), map_add,
      centralPart_root hA hD, add_zero]
  · simp only [AlgHom.comp_apply, Canon.WeightRepresentation.leftFactor_apply,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, symbolAction, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr, centralTwist_tmul _ M N v hw,
      centralTwist_tmul _ M N v (QuantumGroup.HadicWeightRep.F_mem_weightSpace N i hw), map_sub,
      centralPart_root hA hD, sub_zero]

/-- The linear map of the braiding: the central twist, the exchange of the factors and the
action of the R-matrix. -/
def braidingMap (D : Canon.CartanDatum ι) (R : PowerSeries (⨂[ℂ] _ : Fin 2, Free ι ℂ))
    (M N : HadicWeightRep Λ B α) : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M :=
  adicEval (pairLegs (symbolAction N) (symbolAction M)) R ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ centralTwist (centralPart B α D) M N

variable (R) in
/-- The braiding on a tensor with a weight vector second. -/
theorem braidingMap_tmul (M N : HadicWeightRep Λ B α) (v : M.M) {m : Module.Dual ℂ 𝔥} {w : N.M}
    (hw : w ∈ weightSpace N.H m) :
    braidingMap D R M N (v ⊗ₜ w) = adicEval (pairLegs (symbolAction N) (symbolAction M)) R
      (w ⊗ₜ M.K (centralPart B α D m) v) := by
  simp [braidingMap, centralTwist_tmul _ M N v hw]

include hA hD in
/-- The twist commutes with the action on the tensor product. -/
theorem centralTwist_comp_tensorH (M N : HadicWeightRep Λ B α) :
    (∀ x, centralTwist (centralPart B α D) M N ∘ₗ tensorH M N x =
      tensorH M N x ∘ₗ centralTwist (centralPart B α D) M N) ∧
    (∀ i, centralTwist (centralPart B α D) M N ∘ₗ tensorE M N i =
      tensorE M N i ∘ₗ centralTwist (centralPart B α D) M N) ∧
    ∀ i, centralTwist (centralPart B α D) M N ∘ₗ tensorF M N i =
      tensorF M N i ∘ₗ centralTwist (centralPart B α D) M N := by
  have hc : ∀ i m, pairing B (α i) (centralPart B α D m) = 0 := fun i m =>
    form_centralPart_root hA hD m i
  refine ⟨fun x => ext_tmul_weight fun l m v hv w hw => ?_,
    fun i => ext_tmul_weight fun l m v hv w hw => ?_,
    fun i => ext_tmul_weight fun l m v hv w hw => ?_⟩
  · simp only [LinearMap.comp_apply, QuantumGroup.HadicWeightRep.tensorH_apply, LinearMap.add_apply,
        map_add,
      TensorProduct.map_tmul, Module.End.one_apply, centralTwist_tmul _ M N _ hw,
      mem_weightSpace.1 hw x, mem_weightSpace.1 hv x, TensorProduct.tmul_smul, map_smul,
      ← Module.End.mul_apply, ← QuantumGroup.HadicWeightRep.K_mul_H]
    simp [Module.End.mul_apply, mem_weightSpace.1 hv x]
  · simp only [LinearMap.comp_apply, tensorE, LinearMap.add_apply,
      map_add, TensorProduct.map_tmul, Module.End.one_apply, N.K_apply _ m w hw,
      TensorProduct.tmul_smul, map_smul, centralTwist_tmul _ M N _ hw,
      centralTwist_tmul _ M N v (QuantumGroup.HadicWeightRep.E_mem_weightSpace N i hw),
      centralPart_root hA hD, add_zero]
    rw [← Module.End.mul_apply, QuantumGroup.HadicWeightRep.K_mul_E, hc,
      QuantumGroup.hadicPow_zero, Units.val_one, one_smul, Module.End.mul_apply]
  · simp only [LinearMap.comp_apply, tensorF, LinearMap.add_apply,
      map_add, TensorProduct.map_tmul, Module.End.one_apply, centralTwist_tmul _ M N _ hw,
      centralTwist_tmul _ M N (M.K (-α i) v)
        (QuantumGroup.HadicWeightRep.F_mem_weightSpace N i hw),
      map_sub, centralPart_root hA hD, sub_zero]
    rw [← Module.End.mul_apply, QuantumGroup.HadicWeightRep.K_mul_F, hc, neg_zero,
      QuantumGroup.hadicPow_zero, Units.val_one, one_smul, Module.End.mul_apply,
      ← Module.End.mul_apply (f := M.K (centralPart B α D m)) (g := M.K (-α i)),
      QuantumGroup.HadicWeightRep.K_mul_K, Module.End.mul_apply]

variable (hR : IsStandardRMatrix D.a (scaling B α) R)
include hA hD hR

/-- The R-matrix and the exchange intertwine the actions of the symbols. -/
theorem rMatrix_comp_comm_tensorAction (M N : HadicWeightRep Λ B α) (x : Free ι ℂ) :
    adicEval (pairLegs (symbolAction N) (symbolAction M)) R ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorAction M N x =
      tensorAction N M x ∘ₗ adicEval (pairLegs (symbolAction N) (symbolAction M)) R ∘ₗ
        (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap := by
  have h := adicEval_pairLegs_eq_zero hA N M ((hR.isUniversalRMatrix hD).flip_comul_mul x)
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h
  have h' := comm_comp_adicEval_flip (symbolAction N) (symbolAction M) (comul (scaling B α) x)
  have e : adicEval (pairLegs (symbolAction N) (symbolAction M))
      (Canon.HAdic.flip (comul (scaling B α) x)) = tensorAction N M x := by
    refine LinearMap.ext fun z => (TensorProduct.comm ℂ⟦X⟧ N.M M.M).injective ?_
    exact (LinearMap.congr_fun h' z).trans
      (LinearMap.congr_fun (comm_comp_tensorAction N M x) z).symm
  rw [comm_comp_tensorAction, ← LinearMap.comp_assoc, ← Module.End.mul_eq_comp, ← h, e,
    Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- The braiding map commutes with the quantum group. -/
theorem braidingMap_comm (M N : HadicWeightRep Λ B α) :
    (∀ x, braidingMap D R M N ∘ₗ tensorH M N x =
      tensorH N M x ∘ₗ braidingMap D R M N) ∧
    (∀ i, braidingMap D R M N ∘ₗ tensorE M N i =
      tensorE N M i ∘ₗ braidingMap D R M N) ∧
    ∀ i, braidingMap D R M N ∘ₗ tensorF M N i =
      tensorF N M i ∘ₗ braidingMap D R M N := by
  obtain ⟨hH, hE, hF⟩ := centralTwist_comp_tensorH hA hD M N
  set T := centralTwist (centralPart B α D) M N with hT
  set P := adicEval (pairLegs (symbolAction N) (symbolAction M)) R ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap with hP
  have key : ∀ x, P ∘ₗ tensorAction M N x = tensorAction N M x ∘ₗ P := fun x => by
    rw [hP, LinearMap.comp_assoc, rMatrix_comp_comm_tensorAction hA hD hR M N x]
  refine ⟨fun x => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨c, hc⟩ := exists_coroot_combination hA hD x
    set x' := x - ∑ i, c i • coroot B α i with hx'
    have hx : x = x' + ∑ i, c i • coroot B α i := by rw [hx', sub_add_cancel]
    have hcoroot : ∀ i, P ∘ₗ tensorH M N (coroot B α i) =
        tensorH N M (coroot B α i) ∘ₗ P := fun i => by
      have h := key (freeH i)
      simp only [tensorAction_H] at h
      exact h
    have hx0 : P ∘ₗ tensorH M N x' = tensorH N M x' ∘ₗ P := by
      have h1 := map_comp_adicEval_pairLegs (M := N) (M' := N) (N := M) (N' := M)
        (f := N.H x') (g := LinearMap.id) (fun a => H_comp_symbolAction N hc a)
        (fun _ => rfl) R
      have h2 := map_comp_adicEval_pairLegs (M := N) (M' := N) (N := M) (N' := M)
        (f := LinearMap.id) (g := M.H x') (fun _ => rfl) (fun a => H_comp_symbolAction M hc a) R
      have hcomm : (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap ∘ₗ tensorH M N x' =
          tensorH N M x' ∘ₗ (TensorProduct.comm ℂ⟦X⟧ M.M N.M).toLinearMap :=
        TensorProduct.ext' fun v w => by
          simp [QuantumGroup.HadicWeightRep.tensorH_apply, add_comm]
      rw [hP, LinearMap.comp_assoc, hcomm, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
      congr 1
      change _ = (TensorProduct.map (N.H x') 1 + TensorProduct.map 1 (M.H x')) ∘ₗ _
      rw [LinearMap.add_comp]
      change _ ∘ₗ (TensorProduct.map (N.H x') 1 + TensorProduct.map 1 (M.H x')) = _
      rw [LinearMap.comp_add]
      exact congrArg₂ (· + ·) h1.symm h2.symm
    change P ∘ₗ T ∘ₗ _ = _ ∘ₗ P ∘ₗ T
    rw [hH x, hx, map_add, map_add, map_sum, map_sum, ← LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ P]
    congr 1
    rw [LinearMap.comp_add, LinearMap.add_comp, hx0]
    congr 1
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, map_smulₛₗ,
      LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← LinearMap.comp_apply, hcoroot, LinearMap.comp_apply, RingHom.id_apply]
  · change P ∘ₗ T ∘ₗ _ = _ ∘ₗ P ∘ₗ T
    rw [hE i, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc _ P]
    congr 1
    have h := key (freeE i)
    simp only [tensorAction_E] at h
    exact h
  · change P ∘ₗ T ∘ₗ _ = _ ∘ₗ P ∘ₗ T
    rw [hF i, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc _ P]
    congr 1
    have h := key (freeF i)
    simp only [tensorAction_F] at h
    exact h

omit hA hD hR in
/-- The twist by the central part is natural. -/
theorem map_comp_centralTwist {M M' N N' : HadicWeightRep Λ B α} (f : M ⟶ M') (g : N ⟶ N') :
    TensorProduct.map f.hom g.hom ∘ₗ centralTwist (centralPart B α D) M N =
      centralTwist (centralPart B α D) M' N' ∘ₗ TensorProduct.map f.hom g.hom := by
  refine ext_tmul_weight fun l m v hv w hw => ?_
  have hgw : g.hom w ∈ weightSpace N'.H m := mem_weightSpace.2 fun x => by
    rw [← LinearMap.comp_apply, ← g.comm_H, LinearMap.comp_apply, mem_weightSpace.1 hw x,
      map_smul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, centralTwist_tmul _ M N v hw,
    TensorProduct.map_tmul, TensorProduct.map_tmul, centralTwist_tmul _ M' N' _ hgw,
    ← LinearMap.comp_apply, hom_comp_K]
  rfl

omit hA hD hR in
/-- The braiding map is natural. -/
theorem map_comp_braidingMap {M M' N N' : HadicWeightRep Λ B α} (f : M ⟶ M') (g : N ⟶ N') :
    TensorProduct.map g.hom f.hom ∘ₗ braidingMap D R M N =
      braidingMap D R M' N' ∘ₗ TensorProduct.map f.hom g.hom := by
  rw [braidingMap, braidingMap, LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← map_comp_centralTwist f g, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    map_comp_adicEval_pairLegs (symbolAction_natural g) (symbolAction_natural f),
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  congr 1
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun v w => by simp

/-- The braiding map is bijective. -/
theorem bijective_braidingMap (M N : HadicWeightRep Λ B α) :
    Function.Bijective (braidingMap D R M N) := by
  obtain ⟨R', h₁, h₂⟩ := (hR.isUniversalRMatrix hD).isUnit
  have e₁ := adicEval_pairLegs_eq_zero hA N M h₁
  have e₂ := adicEval_pairLegs_eq_zero hA N M h₂
  rw [map_sub, map_mul, map_one, sub_eq_zero] at e₁ e₂
  have hT : Function.Bijective (centralTwist (centralPart B α D) M N) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨centralTwist (-centralPart B α D) M N, fun z => ?_, fun z => ?_⟩
    · exact LinearMap.congr_fun (centralTwist_neg_comp (centralPart B α D) M N) z
    · exact LinearMap.congr_fun
        ((neg_neg (centralPart B α D)) ▸ centralTwist_neg_comp (-centralPart B α D) M N) z
  rw [braidingMap, LinearMap.coe_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ ((LinearEquiv.bijective _).comp hT)
  exact Function.bijective_iff_has_inverse.2
    ⟨adicEval (pairLegs (symbolAction N) (symbolAction M)) R',
      fun z => LinearMap.congr_fun e₂ z, fun z => LinearMap.congr_fun e₁ z⟩

/-- The braiding of two weight representations. -/
def braidingIso (M N : HadicWeightRep Λ B α) : M ⊗ N ≅ N ⊗ M :=
  QuantumGroup.HadicWeightRep.isoOfLinearEquiv
    (M := M.tensorObj N) (N := N.tensorObj M)
    (LinearEquiv.ofBijective (braidingMap D R M N) (bijective_braidingMap hA hD hR M N))
    (braidingMap_comm hA hD hR M N).1 (braidingMap_comm hA hD hR M N).2.1
    (braidingMap_comm hA hD hR M N).2.2

/-- The hexagon of the coproduct in the second argument, on weight vectors. -/
theorem braidingMap_hexagon_forward (L M N : HadicWeightRep Λ B α) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M L.M).toLinearMap ∘ₗ
        braidingMap D R L (M.tensorObj N) ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ L.M M.M N.M).toLinearMap =
      (braidingMap D R L N).lTensor M.M ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M L.M N.M).toLinearMap ∘ₗ
        (braidingMap D R L M).rTensor N.M := by
  refine TensorProduct.ext (TensorProduct.ext ?_)
  refine ext_of_iSup_weightSpace L.iSup_weightSpace fun l x _ => ?_
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m y hy => ?_
  refine ext_of_iSup_weightSpace N.iSup_weightSpace fun p z hz => ?_
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.rTensor_tmul]
  set φL := symbolAction L
  set φM := symbolAction M
  set φN := symbolAction N
  set K₁ := L.K (centralPart B α D m) with hK₁
  set K₂ := L.K (centralPart B α D p) with hK₂
  set g := ((TensorProduct.comm ℂ⟦X⟧ N.M M.M).toLinearMap).rTensor L.M
  have hK : ∀ a, K₂ ∘ₗ φL a = φL a ∘ₗ K₂ := commute_K_symbolAction L fun i =>
    form_centralPart_root hA hD p i
  have hyz : y ⊗ₜ[ℂ⟦X⟧] z ∈ weightSpace (M.tensorObj N).H (m + p) :=
    QuantumGroup.HadicWeightRep.tmul_mem_weightSpace M N hy hz
  rw [braidingMap_tmul R L M x hy]
  refine (congrArg (TensorProduct.assoc ℂ⟦X⟧ M.M N.M L.M)
    (braidingMap_tmul R L (M.tensorObj N) x hyz)).trans ?_
  have hI := adicEval_intertwine
    (pairLegs ((adicEval (pairLegs φN φM)).comp (comul (scaling B α))) φL)
    (pairLegs (tensorAction M N) φL) g
    (intertwine_of_single (Fin.forall_fin_two.2 ⟨fun a => by
      rw [pairLegs_zero, pairLegs_zero, AlgHom.comp_apply]
      show _ ∘ₗ _ = _ ∘ₗ g
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
      congr 1
      refine LinearMap.ext fun u => (TensorProduct.comm ℂ⟦X⟧ M.M N.M).injective ?_
      have h := LinearMap.congr_fun (comm_comp_tensorAction M N a)
        (TensorProduct.comm ℂ⟦X⟧ N.M M.M u)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [h, TensorProduct.comm_comm, TensorProduct.comm_comm],
    fun a => by
      rw [pairLegs_one, pairLegs_one]
      exact TensorProduct.ext' fun u v => by simp [g]⟩)) R
  rw [← adicEval_tripleLegs_comulFirst] at hI
  have h3 := adicEval_tripleLegs_eq_zero hA N M L (hR.isUniversalRMatrix hD).comul_first
  rw [map_sub, map_mul, sub_eq_zero] at h3
  rw [h3] at hI
  have hKK : L.K (centralPart B α D (m + p)) x = K₂ (K₁ x) := by
    rw [map_add, add_comm, QuantumGroup.HadicWeightRep.K_add]
    rfl
  rw [hKK]
  have h0 := LinearMap.congr_fun hI ((z ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] K₂ (K₁ x))
  simp only [LinearMap.comp_apply, g, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, Module.End.mul_apply] at h0
  refine (congrArg (TensorProduct.assoc ℂ⟦X⟧ M.M N.M L.M) h0.symm).trans ?_
  have h23 := LinearMap.congr_fun (assoc_comp_adicEval_leg23 φN φM φL R)
    ((z ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] K₂ (K₁ x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    LinearMap.lTensor_tmul] at h23
  rw [← LinearEquiv.eq_symm_apply] at h23
  rw [h23]
  have hmove : adicEval (pairLegs φM φL) R (y ⊗ₜ[ℂ⟦X⟧] K₂ (K₁ x)) =
      K₂.lTensor M.M (adicEval (pairLegs φM φL) R (y ⊗ₜ[ℂ⟦X⟧] K₁ x)) :=
    (LinearMap.congr_fun (map_comp_adicEval_pairLegs (M := M) (M' := M) (N := L) (N' := L)
      (f := LinearMap.id) (fun _ => rfl) hK R) (y ⊗ₜ[ℂ⟦X⟧] K₁ x)).symm
  rw [hmove]
  generalize adicEval (pairLegs φM φL) R (y ⊗ₜ[ℂ⟦X⟧] K₁ x) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ha, hb]
  | tmul y' x' =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul]
    rw [braidingMap_tmul R L N x' hz]
    have h13 := LinearMap.congr_fun (rightComm_comp_adicEval_leg13 φN φM φL R)
      ((z ⊗ₜ[ℂ⟦X⟧] y') ⊗ₜ[ℂ⟦X⟧] K₂ x')
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rightComm_tmul,
      LinearMap.rTensor_tmul] at h13
    rw [← LinearEquiv.eq_symm_apply] at h13
    rw [h13]
    generalize adicEval (pairLegs φN φL) R (z ⊗ₜ[ℂ⟦X⟧] K₂ x') = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, ha, hb]
    | tmul z' x'' => simp

/-- The hexagon of the coproduct in the first argument, on weight vectors. -/
theorem braidingMap_hexagon_reverse (L M N : HadicWeightRep Λ B α) :
    (TensorProduct.assoc ℂ⟦X⟧ N.M L.M M.M).symm.toLinearMap ∘ₗ
        braidingMap D R (L.tensorObj M) N ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ L.M M.M N.M).symm.toLinearMap =
      (braidingMap D R L N).rTensor M.M ∘ₗ
        (TensorProduct.assoc ℂ⟦X⟧ L.M N.M M.M).symm.toLinearMap ∘ₗ
        (braidingMap D R M N).lTensor L.M := by
  refine TensorProduct.ext ?_
  refine ext_of_iSup_weightSpace L.iSup_weightSpace fun l x _ => ?_
  refine TensorProduct.ext ?_
  refine ext_of_iSup_weightSpace M.iSup_weightSpace fun m y _ => ?_
  refine ext_of_iSup_weightSpace N.iSup_weightSpace fun p z hz => ?_
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    TensorProduct.mk_apply, LinearMap.lTensor_tmul]
  set φL := symbolAction L
  set φM := symbolAction M
  set φN := symbolAction N
  set h := ((TensorProduct.comm ℂ⟦X⟧ M.M L.M).toLinearMap).lTensor N.M
  rw [braidingMap_tmul R M N y hz]
  refine (congrArg (TensorProduct.assoc ℂ⟦X⟧ N.M L.M M.M).symm
    (braidingMap_tmul R (L.tensorObj M) N (x ⊗ₜ[ℂ⟦X⟧] y) hz)).trans ?_
  have hI := adicEval_intertwine
    (pairLegs φN ((adicEval (pairLegs φM φL)).comp (comul (scaling B α))))
    (pairLegs φN (tensorAction L M)) h
    (intertwine_of_single (Fin.forall_fin_two.2 ⟨fun a => by
      rw [pairLegs_zero, pairLegs_zero]
      exact TensorProduct.ext' fun u v => by simp [h],
    fun a => by
      rw [pairLegs_one, pairLegs_one, AlgHom.comp_apply]
      show _ ∘ₗ _ = _ ∘ₗ h
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
      congr 1
      refine LinearMap.ext fun u => (TensorProduct.comm ℂ⟦X⟧ L.M M.M).injective ?_
      have h' := LinearMap.congr_fun (comm_comp_tensorAction L M a)
        (TensorProduct.comm ℂ⟦X⟧ M.M L.M u)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h'
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [h', TensorProduct.comm_comm, TensorProduct.comm_comm]⟩)) R
  have hC := assoc_comp_adicEval_comulSecond φN φM φL (comul (scaling B α)) R
  have h3 := adicEval_tripleLegs_eq_zero hA N M L (hR.isUniversalRMatrix hD).comul_second
  rw [map_sub, map_mul, sub_eq_zero] at h3
  rw [h3] at hC
  set K := L.K (centralPart B α D p) with hK
  set K' := M.K (centralPart B α D p)
  have h0 := LinearMap.congr_fun hI (z ⊗ₜ[ℂ⟦X⟧] (K' y ⊗ₜ[ℂ⟦X⟧] K x))
  have h1 := LinearMap.congr_fun hC ((z ⊗ₜ[ℂ⟦X⟧] K' y) ⊗ₜ[ℂ⟦X⟧] K x)
  simp only [LinearMap.comp_apply, h, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.assoc_tmul, Module.End.mul_apply] at h0 h1
  refine (congrArg (TensorProduct.assoc ℂ⟦X⟧ N.M L.M M.M).symm h0.symm).trans ?_
  rw [← h1, adicEval_tripleLegs_leg12, LinearMap.rTensor_tmul]
  -- the two ways of twisting the first factor agree on the value of the inner braiding
  set t := adicEval (pairLegs φN φM) R (z ⊗ₜ[ℂ⟦X⟧] K' y) with ht
  have hΦ : ((centralTwist (centralPart B α D) L N ∘ₗ
        TensorProduct.mk ℂ⟦X⟧ L.M N.M x).rTensor M.M) t =
      ((TensorProduct.mk ℂ⟦X⟧ L.M N.M (K x)).rTensor M.M) t := by
    have key : ∀ f : N.M →ₗ[ℂ⟦X⟧] L.M ⊗[ℂ⟦X⟧] N.M,
        (∀ a, f ∘ₗ φN a = (φN a).lTensor L.M ∘ₗ f) →
        f.rTensor M.M t = adicEval (pairLegs (leftFactor.comp φN) φM) R
          (f z ⊗ₜ[ℂ⟦X⟧] K' y) := fun f hf => by
      have hf' := adicEval_intertwine (pairLegs φN φM) (pairLegs (leftFactor.comp φN) φM)
        (f.rTensor M.M) (intertwine_of_single (Fin.forall_fin_two.2 ⟨fun a => by
          rw [pairLegs_zero, pairLegs_zero, AlgHom.comp_apply,
            Canon.WeightRepresentation.leftFactor_apply, ← LinearMap.rTensor_comp,
            ← LinearMap.rTensor_comp, hf a],
        fun a => by
          rw [pairLegs_one, pairLegs_one]
          exact TensorProduct.ext' fun u v => by simp⟩)) R
      exact LinearMap.congr_fun hf' _
    rw [key _ fun a => ?_, key _ fun a => ?_]
    · congr 2
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply, centralTwist_tmul _ L N x hz, hK]
    · exact LinearMap.ext fun u => by simp
    · rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (centralTwist _ L N),
        ← centralTwist_comp_lTensor hA hD L N a, LinearMap.comp_assoc]
      exact congrArg _ (LinearMap.ext fun u => by simp [φN])
  set F := (adicEval (pairLegs φN φL) R ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ L.M N.M).toLinearMap).rTensor M.M
  have hR' : ∀ s : N.M ⊗[ℂ⟦X⟧] M.M,
      (braidingMap D R L N).rTensor M.M ((TensorProduct.assoc ℂ⟦X⟧ L.M N.M M.M).symm (x ⊗ₜ s)) =
        F (((centralTwist (centralPart B α D) L N ∘ₗ
          TensorProduct.mk ℂ⟦X⟧ L.M N.M x).rTensor M.M) s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul a b => simp [F, braidingMap, φN, φL]
  rw [hR', hΦ]
  clear_value t
  clear ht hΦ hR' h1 h0
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul z' y' =>
    have h13 := LinearMap.congr_fun (rightComm_comp_adicEval_leg13 φN φM φL R)
      ((z' ⊗ₜ[ℂ⟦X⟧] y') ⊗ₜ[ℂ⟦X⟧] K x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rightComm_tmul,
      LinearMap.rTensor_tmul] at h13
    rw [← LinearEquiv.eq_symm_apply] at h13
    rw [h13]
    simp only [F, LinearMap.rTensor_tmul, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    generalize adicEval (pairLegs φN φL) R (z' ⊗ₜ[ℂ⟦X⟧] K x) = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b => simp

/-- The braided structure on the weight representations. -/
@[instance_reducible]
def braidedCategory : BraidedCategory (HadicWeightRep Λ B α) where
  braiding M N := braidingIso hA hD hR M N
  braiding_naturality_right X {_ _} f := QuantumGroup.HadicWeightRep.Hom.ext
    (map_comp_braidingMap (𝟙 X) f).symm
  braiding_naturality_left {_ _} f Z := QuantumGroup.HadicWeightRep.Hom.ext
    (map_comp_braidingMap f (𝟙 Z)).symm
  hexagon_forward X Y Z := QuantumGroup.HadicWeightRep.Hom.ext
    (braidingMap_hexagon_forward hA hD hR X Y Z)
  hexagon_reverse X Y Z := QuantumGroup.HadicWeightRep.Hom.ext
    (braidingMap_hexagon_reverse hA hD hR X Y Z)

end Bridge.FockRosly

end
