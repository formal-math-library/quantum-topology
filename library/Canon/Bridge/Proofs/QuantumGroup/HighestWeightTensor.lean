/-
Tensor products of integrable highest weight modules in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.TensorLatticeForm
import Canon.Other.Proofs.QuantumGroup.HighestWeightTensor

/-!
# Tensor products of integrable highest weight modules in the two parts of the library

The tensor products `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` of the other part of the library, nested from the left, are the
tensor products of the family of the spaces of this library, by an isomorphism that takes the
generators to the generators, the highest weight vectors and the integral forms to one another.

## Main definitions

* `PiTensorProduct.snocTensorEquiv`: a tensor product of `l + 1` modules is that of the first `l`
  with the last one.
* `QuantumGroup.IntegrableModule.RootForm.tensorOfOther`: the isomorphism.
-/

noncomputable section

open scoped TensorProduct

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R] {l : ℕ} (V : Fin (l + 1) → Type*)
  [∀ m, AddCommMonoid (V m)] [∀ m, Module R (V m)]

/-- The tensor product of a family of `l + 1` modules is the tensor product of the first `l` with
the last one. -/
def snocTensorEquiv : (⨂[R] m : Fin l, V m.castSucc) ⊗[R] V (Fin.last l) ≃ₗ[R] ⨂[R] m, V m :=
  LinearEquiv.ofLinearMap (TensorProduct.lift (snocTensor V))
    (lift (MultilinearMap.uncurryRight ((TensorProduct.mk R (⨂[R] m : Fin l, V m.castSucc)
      (V (Fin.last l))).compMultilinearMap (tprod R))))
    (PiTensorProduct.ext <| MultilinearMap.ext fun z => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        lift.tprod, LinearMap.id_coe, id_eq, MultilinearMap.uncurryRight_apply,
        TensorProduct.lift.tmul, TensorProduct.mk_apply, snocTensor_tprod, Fin.snoc_init_self])
    (TensorProduct.ext' fun x y => by
      induction x using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.lift.tmul, map_smul,
          LinearMap.smul_apply, snocTensor_tprod, lift.tprod, LinearMap.id_coe, id_eq,
          MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
          TensorProduct.mk_apply, Fin.init_snoc, Fin.snoc_last, TensorProduct.smul_tmul']
      | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx'])

/-- The equivalence is `(x, y) ↦ x ⊗ y`. -/
@[simp]
theorem snocTensorEquiv_tmul (x : ⨂[R] m : Fin l, V m.castSucc) (y : V (Fin.last l)) :
    snocTensorEquiv V (x ⊗ₜ y) = snocTensor V x y :=
  TensorProduct.lift.tmul x y

end PiTensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

universe u

variable {I : Type u} (C : CartanDatum I)

/-- The tensor products of integrable highest weight modules of the two parts of the library. -/
def tensorOfOther : ∀ {l : ℕ} (lam : Fin l → I → ℕ),
    Canon.QuantumGroup.HighestWeightTensor C.toOther lam ≃ₗ[RatFunc ℚ]
      ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)
  | 0, lam => (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).symm ≪≫ₗ
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | m + 1, lam => (Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam).symm ≪≫ₗ
      TensorProduct.congr (tensorOfOther fun k : Fin m => lam k.castSucc)
        (ofOther C (lam (Fin.last m))) ≪≫ₗ
      PiTensorProduct.snocTensorEquiv (R := RatFunc ℚ)
        fun k => IntegrableModule.RootForm C (lam k)

/-- The isomorphism for no factors. -/
theorem tensorOfOther_empty (lam : Fin 0 → I → ℕ) (c : RatFunc ℚ) :
    tensorOfOther C lam (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam c) =
      c • PiTensorProduct.tprod (RatFunc ℚ) isEmptyElim := by
  rw [tensorOfOther, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    PiTensorProduct.isEmptyEquiv_symm_apply]

/-- The isomorphism for one more factor. -/
theorem tensorOfOther_snoc {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    (x : Canon.QuantumGroup.HighestWeightTensor C.toOther (Fin.init lam))
    (y : Canon.QuantumGroup.HighestWeightModule C.toOther (lam (Fin.last l))) :
    tensorOfOther C lam (Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam (x ⊗ₜ y)) =
      PiTensorProduct.snocTensor (fun k => IntegrableModule.RootForm C (lam k))
        (tensorOfOther C (fun k : Fin l => lam k.castSucc) x) (ofOther C (lam (Fin.last l)) y) := by
  rw [tensorOfOther, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact PiTensorProduct.snocTensorEquiv_tmul _ _ _

/-- A statement on `V(λ₁) ⊗ ⋯ ⊗ V(λ_{l+1})` of the other part of the library that holds on the tensors
`x ⊗ y` and is additive holds everywhere. -/
theorem induction_otherSnoc {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    {P : Canon.QuantumGroup.HighestWeightTensor C.toOther lam → Prop}
    (h : ∀ x y, P (Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam (x ⊗ₜ y)))
    (hadd : ∀ x y, P x → P y → P (x + y)) (z) : P z := by
  obtain ⟨z, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam).surjective z
  induction z using TensorProduct.induction_on with
  | zero => simpa using h 0 0
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy

/-- The highest weight vectors correspond. -/
theorem tensorOfOther_highest : ∀ {l : ℕ} (lam : Fin l → I → ℕ),
    tensorOfOther C lam (Canon.QuantumGroup.HighestWeightTensor.highest C.toOther lam) =
      PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)
  | 0, lam => by
    rw [Canon.QuantumGroup.HighestWeightTensor.highest, tensorOfOther_empty, one_smul]
    congr 1
    exact funext fun m => m.elim0
  | l + 1, lam => by
    rw [Canon.QuantumGroup.HighestWeightTensor.highest, tensorOfOther_snoc, ofOther_vector]
    have h := tensorOfOther_highest fun k : Fin l => lam k.castSucc
    refine (congrArg (fun z => PiTensorProduct.snocTensor
      (fun k => IntegrableModule.RootForm C (lam k)) z (vector C (lam (Fin.last l)))) h).trans ?_
    exact (PiTensorProduct.snocTensor_tprod _ _ _).trans
      (congrArg _ (Fin.snoc_init_self (q := fun m => vector C (lam m))))

/-- The torus elements of the simple roots correspond. -/
theorem tensorOfOther_K_smul : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam),
    tensorOfOther C lam ((Canon.QuantumGroup.Ki i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      PiTensorProduct.map (fun m => opK C (lam m) i) (tensorOfOther C lam v)
  | 0, lam, i, v => by
    obtain ⟨c, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).surjective v
    rw [Canon.QuantumGroup.HighestWeightTensor.smul_empty, tensorOfOther_empty,
      tensorOfOther_empty, map_smul, PiTensorProduct.map_tprod, Canon.QuantumGroup.Ki_eq,
      Canon.QuantumGroup.counitHom_K, one_mul]
    congr 2
    exact funext fun m => m.elim0
  | l + 1, lam, i, v => by
    induction v using induction_otherSnoc C lam with
    | h x y =>
      rw [Canon.QuantumGroup.Ki_eq, Canon.QuantumGroup.HighestWeightTensor.K_smul_snoc,
        tensorOfOther_snoc, tensorOfOther_snoc, ← Canon.QuantumGroup.Ki_eq, ofOther_K_smul,
        PiTensorProduct.map_snocTensor]
      have h := tensorOfOther_K_smul (fun k : Fin l => lam k.castSucc) i x
      exact congrArg (fun z => PiTensorProduct.snocTensor
        (fun k => IntegrableModule.RootForm C (lam k)) z _) h
    | hadd a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- The inverses of the torus elements of the simple roots correspond. -/
theorem tensorOfOther_K_neg_smul {l : ℕ} (lam : Fin l → I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam) :
    tensorOfOther C lam ((Canon.QuantumGroup.K (-C.toOther.rootLattice.root i) :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      PiTensorProduct.map (fun m => opKInv C (lam m) i) (tensorOfOther C lam v) := by
  have h := tensorOfOther_K_smul C lam i ((Canon.QuantumGroup.K (-C.toOther.rootLattice.root i) :
    Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v)
  rw [← mul_smul, Canon.QuantumGroup.Ki_eq, Canon.QuantumGroup.K_mul_K_neg, one_smul] at h
  rw [h]
  exact (LinearMap.congr_fun (map_opK_mul_map_opKInv C lam i).2 _).symm

/-- The generators `E_i` correspond, through the coproducts. -/
theorem tensorOfOther_E_smul : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam),
    tensorOfOther C lam ((Canon.QuantumGroup.E i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      Carrier.piTensorE C lam i (tensorOfOther C lam v)
  | 0, lam, i, v => by
    obtain ⟨c, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).surjective v
    rw [Canon.QuantumGroup.HighestWeightTensor.smul_empty, Canon.QuantumGroup.counitHom_E,
      zero_mul, map_zero, map_zero, piTensorE_zero, LinearMap.zero_apply]
  | l + 1, lam, i, v => by
    induction v using induction_otherSnoc C lam with
    | h x y =>
      rw [Canon.QuantumGroup.HighestWeightTensor.E_smul_snoc, map_add, tensorOfOther_snoc,
        tensorOfOther_snoc, tensorOfOther_snoc, ofOther_E_smul, piTensorE_snocTensor]
      have hK := tensorOfOther_K_smul C (fun k : Fin l => lam k.castSucc) i x
      have hE := tensorOfOther_E_smul (fun k : Fin l => lam k.castSucc) i x
      exact congrArg₂ (fun z w => PiTensorProduct.snocTensor
          (fun k => IntegrableModule.RootForm C (lam k)) z _ +
        PiTensorProduct.snocTensor (fun k => IntegrableModule.RootForm C (lam k)) w _) hE hK
    | hadd a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- The generators `F_i` correspond, through the coproducts. -/
theorem tensorOfOther_F_smul : ∀ {l : ℕ} (lam : Fin l → I → ℕ) (i : I)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam),
    tensorOfOther C lam ((Canon.QuantumGroup.F i :
        Canon.QuantumGroup C.toOther.rootLattice Canon.qVar) • v) =
      Carrier.piTensorF C lam i (tensorOfOther C lam v)
  | 0, lam, i, v => by
    obtain ⟨c, rfl⟩ := (Canon.QuantumGroup.HighestWeightTensor.empty C.toOther lam).surjective v
    rw [Canon.QuantumGroup.HighestWeightTensor.smul_empty, Canon.QuantumGroup.counitHom_F,
      zero_mul, map_zero, map_zero, piTensorF_zero, LinearMap.zero_apply]
  | l + 1, lam, i, v => by
    induction v using induction_otherSnoc C lam with
    | h x y =>
      rw [Canon.QuantumGroup.HighestWeightTensor.F_smul_snoc, map_add, tensorOfOther_snoc,
        tensorOfOther_snoc, tensorOfOther_snoc, ofOther_K_neg_smul, ofOther_F_smul,
        piTensorF_snocTensor]
      have hF := tensorOfOther_F_smul (fun k : Fin l => lam k.castSucc) i x
      exact congrArg (fun z => PiTensorProduct.snocTensor
          (fun k => IntegrableModule.RootForm C (lam k)) z _ +
        PiTensorProduct.snocTensor (fun k => IntegrableModule.RootForm C (lam k)) _ _) hF
    | hadd a b ha hb => simp only [smul_add, map_add, ha, hb]

/-- A Laurent polynomial acts on the two tensor products by the same rational function. -/
theorem tensorOfOther_laurent_smul {l : ℕ} (lam : Fin l → I → ℕ) (p : LaurentPolynomial ℤ)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam) :
    tensorOfOther C lam (p • v) =
      (KLRAlgebra.laurentEquiv p : laurentSubalgebra ℤ ℚ) • tensorOfOther C lam v := by
  rw [laurent_smul_eq, LusztigAlgebraB.coe_laurentEquiv_eq,
    Canon.QuantumGroup.HighestWeightTensor.laurent_smul_def, map_smul]

/-- A tensor product `x ⊗ y` of integral vectors is integral. -/
theorem snocTensor_mem_piTensorIntegralForm {l : ℕ} (lam : Fin (l + 1) → I → ℕ)
    {x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m.castSucc)}
    (hx : x ∈ Carrier.piTensorIntegralForm C fun m : Fin l => lam m.castSucc)
    {y : IntegrableModule.RootForm C (lam (Fin.last l))}
    (hy : y ∈ integralForm C (lam (Fin.last l))) :
    PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m)) x y ∈
      Carrier.piTensorIntegralForm C lam := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    rw [PiTensorProduct.snocTensor_tprod]
    refine tprod_mem_piTensorIntegralForm C lam fun m => ?_
    induction m using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast m =>
      rw [Fin.snoc_castSucc]
      exact hf m
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem ha hb
  | smul a z _ hz =>
    rw [laurent_smul_eq, map_smul, LinearMap.smul_apply]
    exact smul_mem_piTensorIntegralForm C lam a.2 hz

/-- The integral form of the other part of the library goes into the integral form. -/
theorem tensorOfOther_mem_of_mem : ∀ {l : ℕ} (lam : Fin l → I → ℕ)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam),
    v ∈ Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther lam →
      tensorOfOther C lam v ∈ Carrier.piTensorIntegralForm C lam
  | 0, lam, v, hv => by
    rw [Canon.QuantumGroup.HighestWeightTensor.integralForm] at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain rfl := hz
      rw [tensorOfOther_empty, one_smul]
      exact tprod_mem_piTensorIntegralForm C lam fun m => m.elim0
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul p z _ hz => rw [tensorOfOther_laurent_smul]; exact Submodule.smul_mem _ _ hz
  | l + 1, lam, v, hv => by
    rw [Canon.QuantumGroup.HighestWeightTensor.integralForm] at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      rw [tensorOfOther_snoc]
      exact snocTensor_mem_piTensorIntegralForm C lam
        (tensorOfOther_mem_of_mem (fun m : Fin l => lam m.castSucc) x hx)
        ((ofOther_mem_integralForm_iff C _ y).2 hy)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul p z _ hz => rw [tensorOfOther_laurent_smul]; exact Submodule.smul_mem _ _ hz

/-- The integral form of the other part of the library contains the pure tensors of integral vectors. -/
theorem tensorOfOther_symm_tprod_mem : ∀ {l : ℕ} (lam : Fin l → I → ℕ)
    (f : ∀ m, IntegrableModule.RootForm C (lam m)), (∀ m, f m ∈ integralForm C (lam m)) →
    (tensorOfOther C lam).symm (PiTensorProduct.tprod (RatFunc ℚ) f) ∈
      Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther lam
  | 0, lam, f, _ => by
    rw [Canon.QuantumGroup.HighestWeightTensor.integralForm]
    refine Submodule.subset_span ((LinearEquiv.symm_apply_eq _).2 ?_)
    rw [tensorOfOther_empty, one_smul]
    congr 1
    exact funext fun m => m.elim0
  | l + 1, lam, f, hf => by
    have h : (tensorOfOther C lam).symm (PiTensorProduct.tprod (RatFunc ℚ) f) =
        Canon.QuantumGroup.HighestWeightTensor.snoc C.toOther lam
          ((tensorOfOther C fun m : Fin l => lam m.castSucc).symm
              (PiTensorProduct.tprod (RatFunc ℚ) fun m : Fin l => f m.castSucc) ⊗ₜ
            (ofOther C (lam (Fin.last l))).symm (f (Fin.last l))) := by
      refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (tensorOfOther_snoc C lam _ _).symm
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact ((PiTensorProduct.snocTensor_tprod _ _ _).trans
        (congrArg _ (Fin.snoc_init_self (q := f)))).symm
    rw [h, Canon.QuantumGroup.HighestWeightTensor.integralForm]
    refine Submodule.subset_span
      ⟨_, tensorOfOther_symm_tprod_mem _ _ fun m => hf m.castSucc, _, ?_, rfl⟩
    rw [← ofOther_mem_integralForm_iff, LinearEquiv.apply_symm_apply]
    exact hf _

/-- The integral forms correspond. -/
theorem tensorOfOther_mem_integralForm_iff {l : ℕ} (lam : Fin l → I → ℕ)
    (v : Canon.QuantumGroup.HighestWeightTensor C.toOther lam) :
    tensorOfOther C lam v ∈ Carrier.piTensorIntegralForm C lam ↔
      v ∈ Canon.QuantumGroup.HighestWeightTensor.integralForm C.toOther lam := by
  refine ⟨fun hv => ?_, tensorOfOther_mem_of_mem C lam v⟩
  obtain ⟨z, rfl⟩ := (tensorOfOther C lam).symm.surjective v
  rw [LinearEquiv.apply_symm_apply] at hv
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨f, hf, rfl⟩ := hz
    exact tensorOfOther_symm_tprod_mem C lam f hf
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a z _ hz =>
    obtain ⟨p, rfl⟩ := KLRAlgebra.laurentEquiv.surjective a
    rw [show (tensorOfOther C lam).symm (KLRAlgebra.laurentEquiv p • z) =
        p • (tensorOfOther C lam).symm z from (LinearEquiv.symm_apply_eq _).2 <| by
      rw [tensorOfOther_laurent_smul, LinearEquiv.apply_symm_apply]]
    exact Submodule.smul_mem _ p hz

end IntegrableModule.RootForm

end QuantumGroup

end
