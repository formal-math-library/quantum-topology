/-
The completed tensor powers of `U_√h` of the two parts of the library are the same algebras.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.RootPower
import Canon.Lemmas.Hadic.PowerBasis
import Canon.Hadic.Core

/-!
# The completed tensor powers of `U_√h` in the two parts of the library

`U_√h`, its completed tensor square and its completed tensor powers are the completed tensor
powers of `U_√h` of the other part of the library.

## Main definitions

* `Bridge.UhFormal.single`: `U_√h` as the first completed power.
* `Bridge.UhFormal.square`: the completed tensor square as the second completed power.
* `Bridge.UhFormal.power`: the completed tensor powers.
* `Bridge.UhFormal.placeLeg`: the inclusion of the first completed power in a leg.

## Main statements

* `Bridge.UhFormal.square_tmul`, `Bridge.UhFormal.power_tprod`: products over the legs.
* `Bridge.UhFormal.rootPlace_legHom`: placing a leg places it.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I}
  {m n : ℕ}

/-- A single leg of the `n`th power. -/
abbrev placeLeg (C : CartanDatum I) (i : Fin n) : Power k C 1 →ₐ[k⟦X⟧] Power k C n :=
  rootPlace C.toOther.a (scaling k C) (singleLeg i)

/-- Placing a leg places it. -/
theorem rootPlace_comp_legHom (σ : Fin m ↪ Fin n) (i : Fin m) :
    (rootPlace C.toOther.a (scaling k C) σ).comp (legHom C i) = legHom C (σ i) := by
  refine QuantumGroup.UhB.hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_ <;>
    simp [rootPlace_rootLeg]

/-- Placing a leg places it. -/
theorem rootPlace_legHom (σ : Fin m ↪ Fin n) (i : Fin m) (x : U k C) :
    rootPlace C.toOther.a (scaling k C) σ (legHom C i x) = legHom C (σ i) x :=
  DFunLike.congr_fun (rootPlace_comp_legHom σ i) x

section Single

variable (k C)

/-- The inverse of the inclusion of `U_√h` in the first completed power. -/
def singleInv : Power k C 1 →ₐ[k⟦X⟧] U k C :=
  powerLift (fun _ => AlgHom.id k⟦X⟧ (U k C))
    fun i j hij _ _ => absurd (Subsingleton.elim i j) hij

/-- `U_√h` as the first completed power of the other part of the library's. -/
def single : U k C ≃ₐ[k⟦X⟧] Power k C 1 :=
  AlgEquiv.ofAlgHom (legHom C 0) (singleInv k C)
    (algHom_ext_legs fun i => by
      rw [Subsingleton.elim i 0, AlgHom.comp_assoc, singleInv, powerLift_comp_legHom,
        AlgHom.comp_id, AlgHom.id_comp])
    (powerLift_comp_legHom _ _ 0)

end Single

/-- The value of `single`. -/
theorem single_apply (x : U k C) : single k C x = legHom C 0 x :=
  rfl

/-- `single` in a leg. -/
theorem placeLeg_single (i : Fin n) (x : U k C) :
    placeLeg C i (single k C x) = legHom C i x :=
  rootPlace_legHom (singleLeg i) 0 x

/-- A leg of the first power is the inverse of `single`. -/
theorem legHom_single_symm (i : Fin n) (y : Power k C 1) :
    legHom C i ((single k C).symm y) = placeLeg C i y := by
  rw [← placeLeg_single, AlgEquiv.apply_symm_apply]

/-- `U_ℏ` as elements of `U_√h`. -/
theorem single_ofFormal (x : Canon.FormalQuantumGroup C.toOther.a (scaling k C)) :
    single k C (ofFormal C x) = rootLeg C.toOther.a (scaling k C) 0 x :=
  legHom_ofFormal 0 x

section Square

variable (k C)

/-- The map of the completed tensor square to the second completed power. -/
def squareHom : Hadic.completedTensor k (U k C) (U k C) →ₐ[k⟦X⟧] Power k C 2 :=
  Hadic.completedTensorLift k (legHom C 0) (legHom C 1) (commute_legHom (by decide))

omit [CharZero k] in
/-- The two inclusions in the completed tensor square commute. -/
theorem commute_inclusions (i j : Fin 2) (hij : i ≠ j) (x y : U k C) :
    Commute (![Hadic.inl k (U k C) (U k C), Hadic.inr k (U k C) (U k C)] i x)
      (![Hadic.inl k (U k C) (U k C), Hadic.inr k (U k C) (U k C)] j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (Hadic.inl_mul_inr k x y).trans (Hadic.inr_mul_inl k x y).symm
  · exact (Hadic.inr_mul_inl k y x).trans (Hadic.inl_mul_inr k y x).symm
  · exact absurd rfl hij

/-- The map of the second completed power to the completed tensor square. -/
def squareInv : Power k C 2 →ₐ[k⟦X⟧] Hadic.completedTensor k (U k C) (U k C) :=
  powerLift ![Hadic.inl k (U k C) (U k C), Hadic.inr k (U k C) (U k C)]
    (commute_inclusions k C)

/-- The completed tensor square as the second completed power of the other part of the library's. -/
def square : Hadic.completedTensor k (U k C) (U k C) ≃ₐ[k⟦X⟧] Power k C 2 :=
  AlgEquiv.ofAlgHom (squareHom k C) (squareInv k C)
    (algHom_ext_legs fun i => by
      rw [AlgHom.comp_assoc, squareInv, powerLift_comp_legHom, AlgHom.id_comp]
      refine AlgHom.ext fun x => ?_
      fin_cases i <;> simp [squareHom, Hadic.inl_apply, Hadic.inr_apply,
        Hadic.completedTensorLift_tmul])
    (Hadic.completedTensor_algHom_ext k
      (fun a => by
        change squareInv k C (squareHom k C (Hadic.inl k _ _ a)) = _
        rw [squareHom, Hadic.inl_apply, Hadic.completedTensorLift_tmul, map_one, mul_one,
          squareInv, ← AlgHom.comp_apply, powerLift_comp_legHom]
        simp [Hadic.inl_apply])
      fun b => by
        change squareInv k C (squareHom k C (Hadic.inr k _ _ b)) = _
        rw [squareHom, Hadic.inr_apply, Hadic.completedTensorLift_tmul, map_one, one_mul,
          squareInv, ← AlgHom.comp_apply, powerLift_comp_legHom]
        simp [Hadic.inr_apply])

end Square

/-- The value of `square` on a pure tensor. -/
theorem square_tmul (x y : U k C) :
    square k C (Hadic.tmul k x y) = legHom C 0 x * legHom C 1 y :=
  Hadic.completedTensorLift_tmul k _ _ _ x y

section PowerEquiv

variable (k C n)

/-- The map of a completed tensor power to the completed power of the other part of the library. -/
def powerHom : Hadic.completedPower k (U k C) n →ₐ[k⟦X⟧] Power k C n :=
  Hadic.completionLift k
    (Canon.tensorPowerLift (fun i => legHom C i) fun _ _ hij => commute_legHom hij)

/-- `U_√h` in a factor of a completed tensor power. -/
def powerIncl (i : Fin n) : U k C →ₐ[k⟦X⟧] Hadic.completedPower k (U k C) n :=
  (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, U k C)).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => U k C) i)

omit [CharZero k] in
/-- The factors of a completed tensor power commute. -/
theorem commute_powerIncl (i j : Fin n) (hij : i ≠ j) (x y : U k C) :
    Commute (powerIncl k C n i x) (powerIncl k C n j y) :=
  (Canon.commute_singleAlgHom (k := k⟦X⟧) hij x y).map (Hadic.toCompletion k _)

/-- The map of a completed power of the other part of the library to the completed tensor power. -/
def powerInv : Power k C n →ₐ[k⟦X⟧] Hadic.completedPower k (U k C) n :=
  powerLift (powerIncl k C n) (commute_powerIncl k C n)

/-- The completed tensor powers are the completed powers of the other part of the library's. -/
def power : Hadic.completedPower k (U k C) n ≃ₐ[k⟦X⟧] Power k C n :=
  AlgEquiv.ofAlgHom (powerHom k C n) (powerInv k C n)
    (algHom_ext_legs fun i => by
      rw [AlgHom.comp_assoc, powerInv, powerLift_comp_legHom, AlgHom.id_comp]
      refine AlgHom.ext fun x => ?_
      rw [AlgHom.comp_apply, powerIncl, AlgHom.comp_apply, powerHom,
        Hadic.completionLift_toCompletion, Canon.tensorPowerLift_single])
    (Hadic.completion_algHom_ext k fun s => by
      refine DFunLike.congr_fun (f := ((powerInv k C n).comp (powerHom k C n)).comp
        (Hadic.toCompletion k _)) (g := (AlgHom.id k⟦X⟧ _).comp (Hadic.toCompletion k _))
        (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => ?_) s
      simp only [AlgHom.comp_apply, AlgHom.id_apply, powerHom,
        Hadic.completionLift_toCompletion, Canon.tensorPowerLift_single]
      rw [powerInv, ← AlgHom.comp_apply, powerLift_comp_legHom]
      rfl)

end PowerEquiv

/-- The value of `power` on a pure tensor. -/
theorem power_tprod (x : Fin n → U k C) :
    power k C n (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      (List.ofFn fun i => legHom C i (x i)).prod := by
  change powerHom k C n _ = _
  rw [powerHom, Hadic.completionLift_toCompletion]
  simp [Canon.tensorPowerLift]

end Bridge.UhFormal
