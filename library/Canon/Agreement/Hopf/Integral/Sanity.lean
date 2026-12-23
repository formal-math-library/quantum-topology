/-
Tests for the iterated comultiplication: small indices, group-like elements, Sweedler's
four-dimensional Hopf algebra, the recursion and the independence of the bracketing.
-/
import Canon.Agreement.Hopf.Integral
import Canon.Agreement.Hopf.TensorPowerRep
import Canon.Lemmas.Agreement.Hopf.IterComulEq
import Canon.Lemmas.Agreement.Hopf.IterComulProd
import Canon.Lemmas.Agreement.Hopf.IterComulRMatrix
import Canon.Lemmas.Agreement.Hopf.IterComulTwisted
import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Tests: iterated comultiplication
-/

namespace RefAgreement

open scoped TensorProduct
open Coalgebra

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- At `n = 0` it is the counit. -/
theorem iterComul_zero (a : C) :
    iterComul R C 0 a = TensorPower.algebraMap₀ (counit (R := R) a) := rfl

/-- At `n = 1` it is the identity. -/
theorem iterComul_one (a : C) :
    iterComul R C 1 a = PiTensorProduct.tprod R (fun _ : Fin 1 => a) := by
  have h : ∀ t : C ⊗[R] C, TensorPower.mulEquiv (TensorProduct.map (iterComul R C 0)
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap t) =
      PiTensorProduct.tprod R
        (fun _ : Fin 1 => TensorProduct.lid R C ((counit (R := R) (A := C)).rTensor C t)) := by
    have key : (TensorPower.mulEquiv (R := R) (M := C) (n := 0) (m := 1)).toLinearMap ∘ₗ
        TensorProduct.map (iterComul R C 0)
          (PiTensorProduct.subsingletonEquiv (R := R)
            (s := fun _ : Fin 1 => C) 0).symm.toLinearMap =
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap ∘ₗ
          (TensorProduct.lid R C).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor C := by
      refine TensorProduct.ext' fun a b => ?_
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, iterComul_zero]
      rw [TensorPower.algebraMap₀_eq_smul_one, ← TensorProduct.smul_tmul', map_smul]
      congr 1
      have hb : (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm b =
          PiTensorProduct.tprod R (fun _ : Fin 1 => b) := by
        rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
      rw [hb, TensorPower.gOne_def]
      refine ((TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod R _ _)).trans ?_
      congr 1
      funext i
      fin_cases i
      rfl
    intro t
    refine (LinearMap.congr_fun key t).trans ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  refine (h (comul (R := R) a)).trans ?_
  rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- At `n = 2` it is the comultiplication. -/
theorem iterComul_two (a : C) :
    iterComul R C 2 a = (tensorSquareEquiv R C).symm (comul (R := R) a) := by
  change TensorPower.mulEquiv (TensorProduct.map (iterComul R C 1)
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
      (comul (R := R) a)) = _
  have h : iterComul R C 1 =
      (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Fin 1 => C) 0).symm.toLinearMap := by
    refine LinearMap.ext fun b => ?_
    rw [LinearEquiv.coe_coe, iterComul_one]
    exact ((LinearEquiv.symm_apply_eq _).2
      (PiTensorProduct.subsingletonEquiv_apply_tprod _ _).symm).symm
  rw [h]
  rfl

/-- A group-like element goes to its tensor power. -/
theorem iterComul_groupLike {g : C} (hc : counit (R := R) g = 1) (hd : comul (R := R) g = g ⊗ₜ g) :
    ∀ n : ℕ, iterComul R C n g = PiTensorProduct.tprod R (fun _ : Fin n => g)
  | 0 => by
    rw [iterComul_zero, hc, TensorPower.algebraMap₀_one, TensorPower.gOne_def]
    congr 1
    funext i
    exact i.elim0
  | n + 1 => by
    change TensorPower.mulEquiv (TensorProduct.map (iterComul R C n)
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
        (comul (R := R) g)) = _
    have hs : (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm g =
        PiTensorProduct.tprod R (fun _ : Fin 1 => g) := by
      rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
    rw [hd, TensorProduct.map_tmul, iterComul_groupLike hc hd n, LinearEquiv.coe_coe, hs]
    refine ((TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod R _ _)).trans ?_
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- At `n = 3` the right-nested composite `(id ⊗ Δ) ∘ Δ` gives the same tensor: the definition
does not depend on the bracketing, by coassociativity. -/
theorem iterComul_three_right (a : C) :
    iterComul R C 3 a =
      TensorPower.mulEquiv
        (TensorProduct.map (tensorSquareEquiv R C).symm.toLinearMap
          (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
          ((TensorProduct.assoc R C C C).symm
            ((comul (R := R) (A := C)).lTensor C (comul (R := R) a)))) := by
  change TensorPower.mulEquiv (TensorProduct.map (iterComul R C 2)
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
      (comul (R := R) a)) = _
  rw [coassoc_symm_apply,
    show iterComul R C 2 = (tensorSquareEquiv R C).symm.toLinearMap ∘ₗ comul from
      LinearMap.ext iterComul_two,
    ← LinearMap.map_comp_rTensor]
  rfl

/-- In the group algebra of the symmetric group on three letters a group element `g` goes to
`g ⊗ g ⊗ g`. -/
theorem iterComul_groupAlgebra (g : Equiv.Perm (Fin 3)) :
    iterComul ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) 3 (MonoidAlgebra.of ℚ _ g) =
      PiTensorProduct.tprod ℚ (fun _ : Fin 3 => MonoidAlgebra.of ℚ _ g) :=
  iterComul_groupLike (by simp [MonoidAlgebra.of_apply]) (by simp [MonoidAlgebra.of_apply]) 3

open Hopf.Sweedler in
/-- In Sweedler's algebra, where `Δ x = x ⊗ g + 1 ⊗ x`, the skew-primitive generator goes to
`x ⊗ g ⊗ g + 1 ⊗ x ⊗ g + 1 ⊗ 1 ⊗ x`. -/
theorem iterComul_sweedler :
    iterComul ℚ (Hopf.Sweedler ℚ) 3 x = PiTensorProduct.tprod ℚ ![x, g, g] +
      PiTensorProduct.tprod ℚ ![1, x, g] + PiTensorProduct.tprod ℚ ![1, 1, x] := by
  have app : ∀ (n : ℕ) (a : Fin n → (Hopf.Sweedler ℚ)) (b : (Hopf.Sweedler ℚ)),
      TensorPower.mulEquiv (PiTensorProduct.tprod ℚ a ⊗ₜ[ℚ]
        (PiTensorProduct.subsingletonEquiv (R := ℚ)
          (s := fun _ : Fin 1 => (Hopf.Sweedler ℚ)) 0).symm b) =
      PiTensorProduct.tprod ℚ (Fin.append a (fun _ => b)) := by
    intro n a b
    rw [(LinearEquiv.symm_apply_eq _).2
      (PiTensorProduct.subsingletonEquiv_apply_tprod (R := ℚ) (0 : Fin 1) (fun _ => b)).symm]
    exact (TensorPower.gMul_def _ _).symm.trans (TensorPower.tprod_mul_tprod ℚ _ _)
  have step : ∀ (n : ℕ) (a : (Hopf.Sweedler ℚ)), iterComul ℚ (Hopf.Sweedler ℚ) (n + 1) a =
      TensorPower.mulEquiv (TensorProduct.map (iterComul ℚ (Hopf.Sweedler ℚ) n)
        (PiTensorProduct.subsingletonEquiv (R := ℚ)
          (s := fun _ : Fin 1 => (Hopf.Sweedler ℚ)) 0).symm.toLinearMap
          (comul (R := ℚ) a)) := fun _ _ => rfl
  rw [step 2, comul_x, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
    step 1 x, step 1 1, comul_x, comul_one_eq, map_add, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, TensorProduct.map_tmul, iterComul_one, iterComul_one]
  simp only [LinearEquiv.coe_coe, app, TensorProduct.add_tmul, map_add]
  congr 1
  · congr 1 <;> (congr 1; funext i; fin_cases i <;> rfl)
  · congr 1; funext i; fin_cases i <;> rfl

/-- It is the library's iterated comultiplication. -/
theorem iterComul_eq_coalgebra (n : ℕ) : iterComul R C n = Coalgebra.iterComul R C n :=
  iterComul_eq_coalgebraIterComul n

/-- One more factor is the comultiplication followed by `Δ_n ⊗ id`, the new factor standing
last. -/
theorem iterComul_succ (n : ℕ) (a : C) :
    iterComul R C (n + 1) a =
      TensorPower.mulEquiv (TensorProduct.map (iterComul R C n)
        (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
          (comul (R := R) a)) := rfl

/-- Every bracketing gives the same map: `Δ_{m+n}` is `(Δ_m ⊗ Δ_n) ∘ Δ`, the first `m` factors
coming from the left leg of the comultiplication. -/
theorem iterComul_add (m : ℕ) : ∀ (n : ℕ) (a : C),
    iterComul R C (m + n) a =
      TensorPower.mulEquiv
        (TensorProduct.map (iterComul R C m) (iterComul R C n) (comul (R := R) a))
  | 0, a => by
    have h : iterComul R C 0 =
        (TensorPower.algebraMap₀ (R := R) (M := C)).toLinearMap ∘ₗ counit :=
      LinearMap.ext fun b => iterComul_zero b
    rw [h, ← LinearMap.map_comp_lTensor, LinearMap.comp_apply, lTensor_counit_comul,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorPower.algebraMap₀_one,
      ← TensorPower.gMul_def]
    have h1 := TensorPower.mul_one (R := R) (M := C) (iterComul R C m a)
    rw [TensorPower.cast_refl] at h1
    exact h1.symm
  | n + 1, a => by
    have h : iterComul R C (m + n) = TensorPower.mulEquiv.toLinearMap ∘ₗ
        TensorProduct.map (iterComul R C m) (iterComul R C n) ∘ₗ comul :=
      LinearMap.ext (iterComul_add m n)
    have h' : iterComul R C (n + 1) = TensorPower.mulEquiv.toLinearMap ∘ₗ
        TensorProduct.map (iterComul R C n)
          (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm.toLinearMap
          ∘ₗ comul :=
      LinearMap.ext (iterComul_succ n)
    refine (iterComul_succ (m + n) a).trans ?_
    rw [h, h', ← LinearMap.comp_assoc, ← LinearMap.map_comp_rTensor, ← LinearMap.comp_assoc,
      ← LinearMap.map_comp_lTensor, LinearMap.comp_apply, LinearMap.comp_apply,
      ← coassoc_symm_apply]
    induction (comul (R := R) (A := C)).lTensor C (comul (R := R) a) using
      TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul x u =>
      induction u using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | tmul y z =>
        simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
          LinearEquiv.coe_coe]
        exact (TensorPower.cast_refl (R := R) (M := C) rfl ▸
          TensorPower.mul_assoc (iterComul R C m x) (iterComul R C n y)
            ((PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => C) 0).symm z) :)

/-- Multiplying the factors of `Δ_n` in their order gives the `n`-th Sweedler power of a
bialgebra. -/
theorem lift_mkPiAlgebraFin_comp_iterComul {R A : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] (n : ℕ) :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R n A) ∘ₗ iterComul R A n =
      Hopf.sweedlerPower R A n :=
  (sweedlerPower_eq_lift_comp_iterComul n).symm

/-- Applied to the first leg of a universal R-matrix `∑ a j ⊗ b j` it gives
`R_{1,n+1} ⋯ R_{n,n+1}`: the second legs are multiplied in the order of the factors. -/
theorem iterComul_universalR {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Fintype ι]
    (a b : ι → H) (hR : HopfAlgebra.IsQuasitriangular (∑ j, a j ⊗ₜ[k] b j)) (n : ℕ) :
    ∑ j, iterComul k H n (a j) ⊗ₜ[k] b j =
      ∑ J : Fin n → ι, PiTensorProduct.tprod k (fun i => a (J i)) ⊗ₜ[k]
        (List.ofFn fun i => b (J i)).prod :=
  sum_iterComul_tmul_of_isQuasitriangular a b hR n

open Hopf.Sweedler in
/-- In Sweedler's algebra, where `S⁻² = S²`, the twisted product `m ∘ (I ⊗ S⁻²) ∘ Δ_2` takes `x`
to `x g - x`, which is not `ε x • 1 = 0`; so the exponent is not `2`. -/
theorem iterComul_twisted_sweedler :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin ℚ 2 (Hopf.Sweedler ℚ))
        (PiTensorProduct.map
          ![LinearMap.id, HopfAlgebra.antipode ℚ ∘ₗ HopfAlgebra.antipode ℚ]
          (iterComul ℚ (Hopf.Sweedler ℚ) 2 x)) = x * g - x ∧
      (x * g - x : Hopf.Sweedler ℚ) ≠ 0 :=
  lift_map_iterComul_sweedler_two

end RefAgreement
