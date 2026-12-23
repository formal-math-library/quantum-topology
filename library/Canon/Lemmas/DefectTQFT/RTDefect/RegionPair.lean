import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Tensor products of pairs of modules

* `DefectTQFT.RTDefect.piTensorPairEquiv`: the tensor product of a family indexed by `Fin 2` is
  the tensor product of its two modules.
-/

noncomputable section

universe v w

open PiTensorProduct
open scoped TensorProduct

namespace DefectTQFT.RTDefect

variable {k : Type v} [CommRing k] {M : Fin 2 → Type w} [∀ i, AddCommGroup (M i)]
  [∀ i, Module k (M i)]

omit [∀ i, AddCommGroup (M i)] in
/-- A change of the second entry of a pair. -/
theorem update_pair_one (a : M 0) (b z : M 1) :
    Function.update (Fin.cons a (Fin.cons b finZeroElim)) 1 z =
      Fin.cons a (Fin.cons z finZeroElim) := by
  funext i
  fin_cases i <;> simp

/-- The tensor product of a family of two modules is the tensor product of the two. -/
def piTensorPairEquiv : (⨂[k] i, M i) ≃ₗ[k] M 0 ⊗[k] M 1 :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift
      { toFun := fun f => f 0 ⊗ₜ[k] f 1
        map_update_add' := by
          intro _ f i x y
          fin_cases i <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add]
        map_update_smul' := by
          intro _ f i c x
          fin_cases i <;> simp [TensorProduct.smul_tmul'] })
    (TensorProduct.lift (LinearMap.mk₂ k
      (fun a b => tprod k (Fin.cons a (Fin.cons b finZeroElim)))
      (fun a a' b => by
        simpa [Fin.update_cons_zero] using (tprod k).map_update_add
          (Fin.cons (0 : M 0) (Fin.cons b finZeroElim)) 0 a a')
      (fun c a b => by
        simpa [Fin.update_cons_zero] using (tprod k).map_update_smul
          (Fin.cons (0 : M 0) (Fin.cons b finZeroElim)) 0 c a)
      (fun a b b' => by
        simpa only [update_pair_one] using (tprod k).map_update_add
          (Fin.cons a (Fin.cons (0 : M 1) finZeroElim)) 1 b b')
      (fun c a b => by
        simpa only [update_pair_one] using (tprod k).map_update_smul
          (Fin.cons a (Fin.cons (0 : M 1) finZeroElim)) 1 c b)))
    (TensorProduct.ext' fun a b => by simp)
    (PiTensorProduct.ext (MultilinearMap.ext fun f => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, LinearMap.id_apply]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)))

theorem piTensorPairEquiv_symm_tmul (a : M 0) (b : M 1) :
    (piTensorPairEquiv (k := k)).symm (a ⊗ₜ[k] b) =
      tprod k (Fin.cons a (Fin.cons b finZeroElim)) := by
  simp [piTensorPairEquiv]

end DefectTQFT.RTDefect

end
