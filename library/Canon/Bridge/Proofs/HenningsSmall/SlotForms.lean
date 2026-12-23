/-
Changing the forms evaluated on an invariant tensor one factor at a time.
-/
import Canon.Hopf.UniversalInvariant
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdInvariant.Beads

/-!
# Ad-invariant forms on a tensor fixed by the adjoint action

If a tensor in `A^(⊗n)` is fixed by the adjoint action on all factors and all factors but one are
evaluated by ad-invariant forms, what is left is fixed by the adjoint action, so it is central.
Hence two families of ad-invariant forms that are proportional on the centre, factor by factor,
have proportional values on the tensor.

## Main results

* `Hopf.slotEval_central`
* `Hopf.piTensorForm_eq_pow_mul_of_fixed`
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv Canon.LegActions Function

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {n : ℕ}

/-- All factors but the `i`-th evaluated by the forms `φ`. -/
def slotEval (φ : Fin n → A →ₗ[k] k) (i : Fin n) : (⨂[k] _ : Fin n, A) →ₗ[k] A :=
  PiTensorProduct.lift
    { toFun := fun x => (∏ j ∈ Finset.univ.erase i, φ j (x j)) • x i
      map_update_add' := by
        intro d x j a b
        obtain rfl : d = instDecidableEqFin n := Subsingleton.elim _ _
        rcases eq_or_ne j i with rfl | hj
        · have e : ∀ c, ∏ l ∈ Finset.univ.erase j, φ l (update x j c l) =
              ∏ l ∈ Finset.univ.erase j, φ l (x l) := fun c =>
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]
          simp only [e, update_self, smul_add]
        · have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
          have e : ∀ c, ∏ l ∈ Finset.univ.erase i, φ l (update x j c l) =
              φ j c * ∏ l ∈ (Finset.univ.erase i).erase j, φ l (x l) := fun c => by
            rw [← Finset.mul_prod_erase _ _ hm, update_self]
            exact congrArg _ (Finset.prod_congr rfl fun l hl => by
              rw [update_of_ne (Finset.ne_of_mem_erase hl)])
          simp only [e, update_of_ne hj.symm, map_add, add_mul, add_smul]
      map_update_smul' := by
        intro d x j r a
        obtain rfl : d = instDecidableEqFin n := Subsingleton.elim _ _
        rcases eq_or_ne j i with rfl | hj
        · have e : ∀ c, ∏ l ∈ Finset.univ.erase j, φ l (update x j c l) =
              ∏ l ∈ Finset.univ.erase j, φ l (x l) := fun c =>
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]
          simp only [e, update_self, smul_comm r]
        · have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
          have e : ∀ c, ∏ l ∈ Finset.univ.erase i, φ l (update x j c l) =
              φ j c * ∏ l ∈ (Finset.univ.erase i).erase j, φ l (x l) := fun c => by
            rw [← Finset.mul_prod_erase _ _ hm, update_self]
            exact congrArg _ (Finset.prod_congr rfl fun l hl => by
              rw [update_of_ne (Finset.ne_of_mem_erase hl)])
          simp only [e, update_of_ne hj.symm, map_smul, smul_eq_mul, mul_assoc, mul_smul] }

theorem slotEval_tprod (φ : Fin n → A →ₗ[k] k) (i : Fin n) (x : Fin n → A) :
    slotEval φ i (PiTensorProduct.tprod k x) =
      (∏ j ∈ Finset.univ.erase i, φ j (x j)) • x i :=
  PiTensorProduct.lift.tprod x

/-- Evaluating the remaining factor gives the form on the tensor power. -/
theorem piTensorForm_eq_apply_slotEval (φ : Fin n → A →ₗ[k] k) (i : Fin n)
    (J : ⨂[k] _ : Fin n, A) : piTensorForm k φ J = φ i (slotEval φ i J) := by
  induction J using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod r x =>
    simp only [map_smul, slotEval_tprod, piTensorForm_tprod, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm (φ i (x i))]

/-- The adjoint action on one leg of an elementary tensor. -/
theorem sideConv_tprod (j : Fin n) (y : A) (x : Fin n → A) :
    (convAct (sideAct (k := k) (H := A) (j, true)) *
        convAct (sideAct (k := k) (H := A) (j, false))) y (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k (update x j (adjoint k y (x j))) := by
  rw [(ℛ k y).convMul_apply, adjoint_eq_sum, MultilinearMap.map_update_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [sideAct_tprod, mul_assoc]

/-- With ad-invariant forms on the other factors the factor left over carries the adjoint action. -/
theorem intertwines_slotEval (φ : Fin n → A →ₗ[k] k) (i : Fin n)
    (hφ : ∀ j, j ≠ i → IsAdInvariant k (φ j)) :
    Intertwines (slotEval φ i) (adjointPowerAct n) (toConv (adjoint k (A := A))) := by
  classical
  have h := Intertwines.prod (H := A) (k := k) (T := slotEval φ i)
    (fun j : Fin n => convAct (sideAct (k := k) (H := A) (j, true)) *
      convAct (sideAct (k := k) (H := A) (j, false)))
    (fun j : Fin n => if j = i then toConv (adjoint k (A := A)) else 1) (List.finRange n)
      fun j _ y z => by
      induction z using PiTensorProduct.induction_on with
      | add a b ha hb => simp only [map_add, ha, hb]
      | smul_tprod r x =>
        simp only [map_smul]
        refine congrArg _ ?_
        rw [sideConv_tprod, slotEval_tprod, slotEval_tprod]
        rcases eq_or_ne j i with rfl | hj
        · rw [if_pos rfl, update_self,
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
          simp
        · have hm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
          rw [if_neg hj, update_of_ne hj.symm, ← Finset.mul_prod_erase _ _ hm,
            ← Finset.mul_prod_erase _ (fun l => φ l (x l)) hm, update_self, hφ j hj y (x j),
            Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
          simp [Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc, mul_comm, mul_left_comm]
  have e : ∀ L : List (Fin n), L.Nodup →
      (L.map fun j => if j = i then toConv (adjoint k (A := A)) else 1).prod =
        if i ∈ L then toConv (adjoint k (A := A)) else 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.prod_cons, ih hL.2]
      rcases eq_or_ne j i with rfl | hj
      · rw [if_pos rfl, if_neg hL.1, mul_one, if_pos List.mem_cons_self]
      · simp [hj, hj.symm]
  rw [e _ (List.nodup_finRange n), if_pos (List.mem_finRange i)] at h
  exact h

/-- In a tensor fixed by the adjoint action, the factor left over by ad-invariant forms is
central. -/
theorem slotEval_central (φ : Fin n → A →ₗ[k] k) (i : Fin n)
    (hφ : ∀ j, j ≠ i → IsAdInvariant k (φ j)) {J : ⨂[k] _ : Fin n, A}
    (hJ : ∀ y : A, adjointPowerAct n y J = counit (R := k) y • J) (x : A) :
    slotEval φ i J * x = x * slotEval φ i J :=
  ((adjoint_eq_counit_smul_iff_central (R := k) _).1 (fun y => by
    have := intertwines_slotEval φ i hφ y J
    rw [hJ, map_smul] at this
    simpa using this.symm) x).symm

/-- Forms proportional on the centre have proportional values on a tensor fixed by the adjoint
action. -/
theorem piTensorForm_eq_pow_mul_of_fixed {φ ψ : Fin n → A →ₗ[k] k} {d : k}
    (hφ : ∀ j, IsAdInvariant k (φ j)) (hψ : ∀ j, IsAdInvariant k (ψ j))
    (h : ∀ j z, (∀ x, z * x = x * z) → φ j z = d * ψ j z) {J : ⨂[k] _ : Fin n, A}
    (hJ : ∀ y : A, adjointPowerAct n y J = counit (R := k) y • J) :
    piTensorForm k φ J = d ^ n * piTensorForm k ψ J := by
  classical
  have key : ∀ S : Finset (Fin n), piTensorForm k φ J =
      d ^ S.card * piTensorForm k (fun j => if j ∈ S then ψ j else φ j) J := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      set g : Fin n → A →ₗ[k] k := fun j => if j ∈ S then ψ j else φ j with hg
      set g' : Fin n → A →ₗ[k] k := fun j => if j ∈ insert i S then ψ j else φ j with hg'
      have had : ∀ j, IsAdInvariant k (g j) := fun j => by
        rw [hg]; dsimp only; split_ifs
        exacts [hψ j, hφ j]
      have he : ∀ J : ⨂[k] _ : Fin n, A, slotEval g' i J = slotEval g i J := by
        intro J
        induction J using PiTensorProduct.induction_on with
        | add x y hx hy => simp only [map_add, hx, hy]
        | smul_tprod r x =>
          simp only [map_smul, slotEval_tprod]
          refine congrArg (fun c => r • c • x i) (Finset.prod_congr rfl fun l hl => ?_)
          simp only [hg, hg', Finset.mem_insert, Finset.ne_of_mem_erase hl, false_or]
      rw [ih, piTensorForm_eq_apply_slotEval g i, piTensorForm_eq_apply_slotEval g' i, he J,
        show g i = φ i from if_neg hi, show g' i = ψ i from if_pos (Finset.mem_insert_self i S),
        h i _ (slotEval_central g i (fun j _ => had j) hJ), Finset.card_insert_of_notMem hi,
        pow_succ, mul_assoc]
  simpa using key Finset.univ

end Hopf

end
