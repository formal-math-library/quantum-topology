import Canon.Other.Proofs.Algebra.CompletedRMatrix
import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAction

/-!
# Series in several legs acting on tensor products of modules over formal power series

Actions of an algebra `A` on modules over `k⟦ħ⟧`, a leg on each factor, give actions of the tensor
powers of `A` on tensor products, and so of the series over them. Exchanging the factors exchanges
the legs, and the legs of three factors restrict to those of two.

## Main definitions

* `Bridge.FockRosly.pairLegs`: the action of two legs.
* `Bridge.FockRosly.tripleLegs`: the action of three legs.

## Main results

* `Bridge.FockRosly.adicEval_extend`: evaluating a continuously extended map.
* `Bridge.FockRosly.adicEval_comp`: evaluation commutes with linear maps of the endomorphisms.
* `Bridge.FockRosly.comm_comp_adicEval_flip`: exchanging the factors.
-/

noncomputable section

open scoped TensorProduct
open PiTensorProduct (singleAlgHom)

set_option maxSynthPendingDepth 3

namespace Bridge.FockRosly

open Canon (adicEval tensorPowerLift tensorPowerLift_single placeLegs)
open Canon.WeightRepresentation (rightFactor leftFactor commute_factors)

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower

universe u

variable {k : Type u} [Field k] {A : Type*} [Ring A] [Algebra k A]
  {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
  {N : Type*} [AddCommGroup N] [Module (PowerSeries k) N]
  {P : Type*} [AddCommGroup P] [Module (PowerSeries k) P]
  (φ : A →ₐ[k] Module.End (PowerSeries k) M) (ψ : A →ₐ[k] Module.End (PowerSeries k) N)
  (χ : A →ₐ[k] Module.End (PowerSeries k) P)

/-- The action of two legs on a tensor product, a leg on each factor. -/
def pairLegs : (⨂[k] _ : Fin 2, A) →ₐ[k]
    Module.End (PowerSeries k) (M ⊗[PowerSeries k] N) :=
  tensorPowerLift ![rightFactor.comp φ, leftFactor.comp ψ] fun i j h x y => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact commute_factors _ _
    · exact (commute_factors _ _).symm
    · exact absurd rfl h

/-- The first leg acts on the first factor. -/
theorem pairLegs_zero (x : A) :
    pairLegs φ ψ (singleAlgHom (R := k) (A := fun _ : Fin 2 => A) 0 x) = (φ x).rTensor N :=
  tensorPowerLift_single _ _ 0 x

/-- The second leg acts on the second factor. -/
theorem pairLegs_one (x : A) :
    pairLegs φ ψ (singleAlgHom (R := k) (A := fun _ : Fin 2 => A) 1 x) = (ψ x).lTensor M :=
  tensorPowerLift_single _ _ 1 x

/-- The action of three legs on a tensor product, a leg on each factor. -/
def tripleLegs : (⨂[k] _ : Fin 3, A) →ₐ[k]
    Module.End (PowerSeries k) ((M ⊗[PowerSeries k] N) ⊗[PowerSeries k] P) :=
  tensorPowerLift ![rightFactor.comp (rightFactor.comp φ), rightFactor.comp (leftFactor.comp ψ),
    leftFactor.comp χ] fun i j h x y => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact (commute_factors _ _).map rightFactor
    · exact commute_factors _ _
    · exact (commute_factors _ _).symm.map rightFactor
    · exact absurd rfl h
    · exact commute_factors _ _
    · exact (commute_factors _ _).symm
    · exact (commute_factors _ _).symm
    · exact absurd rfl h

/-- The first of three legs acts on the first factor. -/
theorem tripleLegs_zero (x : A) :
    tripleLegs φ ψ χ (singleAlgHom (R := k) (A := fun _ : Fin 3 => A) 0 x) =
      ((φ x).rTensor N).rTensor P :=
  tensorPowerLift_single _ _ 0 x

/-- The second of three legs acts on the second factor. -/
theorem tripleLegs_one (x : A) :
    tripleLegs φ ψ χ (singleAlgHom (R := k) (A := fun _ : Fin 3 => A) 1 x) =
      ((ψ x).lTensor M).rTensor P :=
  tensorPowerLift_single _ _ 1 x

/-- The third of three legs acts on the third factor. -/
theorem tripleLegs_two (x : A) :
    tripleLegs φ ψ χ (singleAlgHom (R := k) (A := fun _ : Fin 3 => A) 2 x) =
      (χ x).lTensor (M ⊗[PowerSeries k] N) :=
  tensorPowerLift_single _ _ 2 x

/-- Maps that intertwine each leg intertwine the actions of a tensor power. -/
theorem intertwine_of_single {n : ℕ}
    {ρ : (⨂[k] _ : Fin n, A) →ₐ[k] Module.End (PowerSeries k) M}
    {ρ' : (⨂[k] _ : Fin n, A) →ₐ[k] Module.End (PowerSeries k) N} {f : M →ₗ[PowerSeries k] N}
    (h : ∀ i x, f ∘ₗ ρ (singleAlgHom (R := k) (A := fun _ : Fin n => A) i x) =
      ρ' (singleAlgHom (R := k) (A := fun _ : Fin n => A) i x) ∘ₗ f) (a : ⨂[k] _ : Fin n, A) :
    f ∘ₗ ρ a = ρ' a ∘ₗ f := by
  let S := Canon.WeightRepresentation.intertwiner f ρ ρ'
  have hsingle : ∀ i x, singleAlgHom (R := k) (A := fun _ : Fin n => A) i x ∈ S := h
  suffices a ∈ S from this
  induction a using PiTensorProduct.induction_on with
  | smul_tprod r g =>
    refine S.smul_mem ?_ r
    rw [Canon.tprod_eq_prod_single]
    exact list_prod_mem fun c hc => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
      exact hsingle i _
  | add x y hx hy => exact S.add_mem hx hy

variable [Module.Free (PowerSeries k) M] [Module.Finite (PowerSeries k) M]
  [Module.Free (PowerSeries k) N] [Module.Finite (PowerSeries k) N]
  [Module.Free (PowerSeries k) P] [Module.Finite (PowerSeries k) P]

/-- The value of a continuously extended map is the value at the composite. -/
theorem adicEval_extend {A' : Type*} [Ring A'] [Algebra k A'] (Δ : A' →ₐ[k] PowerSeries A)
    (u : PowerSeries A') :
    adicEval φ (Canon.HAdic.extend Δ u) = adicEval ((adicEval φ).comp Δ) u :=
  AlgHom.congr_fun (Canon.adicEval_eq ((adicEval φ).comp Δ)
    ((adicEval φ).comp (Canon.HAdic.extend Δ))
    (fun x => by rw [AlgHom.comp_apply, Canon.HAdic.extend_apply_C]; rfl)
    (by rw [AlgHom.comp_apply, Canon.HAdic.extend_X, Canon.adicEval_X])) u

/-- Evaluation commutes with algebra maps of endomorphisms that are linear over the series. -/
theorem adicEval_comp
    (f : Module.End (PowerSeries k) M →ₐ[k] Module.End (PowerSeries k) N)
    (hf : f ((PowerSeries.X : PowerSeries k) • 1) = (PowerSeries.X : PowerSeries k) • 1)
    (u : PowerSeries A) : adicEval (f.comp φ) u = f (adicEval φ u) :=
  (AlgHom.congr_fun (Canon.adicEval_eq (f.comp φ) (f.comp (adicEval φ))
    (fun x => by simp [Canon.adicEval_C])
    (by rw [AlgHom.comp_apply, Canon.adicEval_X, hf])) u).symm

/-- A series in the first leg acts on the first factor. -/
theorem adicEval_rightFactor (u : PowerSeries A) :
    adicEval (rightFactor (N := N).comp φ) u = (adicEval φ u).rTensor N :=
  adicEval_comp φ _ (LinearMap.ext fun z => by
    simp [Canon.WeightRepresentation.rightFactor_apply, LinearMap.rTensor_smul,
      Module.End.one_eq_id]) u

/-- A series in the second leg acts on the second factor. -/
theorem adicEval_leftFactor (u : PowerSeries A) :
    adicEval (leftFactor (M := N).comp φ) u = (adicEval φ u).lTensor N :=
  adicEval_comp φ _ (LinearMap.ext fun z => by
    simp [Canon.WeightRepresentation.leftFactor_apply, LinearMap.lTensor_smul,
      Module.End.one_eq_id]) u

/-- The first of two legs of a series. -/
theorem adicEval_pairLegs_legSeries_zero (u : PowerSeries A) :
    adicEval (pairLegs φ ψ) (Canon.legSeries 0 u) = (adicEval φ u).rTensor N := by
  rw [Canon.legSeries, Canon.adicEval_map,
    show (pairLegs φ ψ).comp (singleAlgHom 0) = rightFactor.comp φ from
      AlgHom.ext (pairLegs_zero φ ψ), adicEval_rightFactor]

/-- The second of two legs of a series. -/
theorem adicEval_pairLegs_legSeries_one (u : PowerSeries A) :
    adicEval (pairLegs φ ψ) (Canon.legSeries 1 u) = (adicEval ψ u).lTensor M := by
  rw [Canon.legSeries, Canon.adicEval_map,
    show (pairLegs φ ψ).comp (singleAlgHom 1) = leftFactor.comp ψ from
      AlgHom.ext (pairLegs_one φ ψ), adicEval_leftFactor]

/-- Exchanging the factors exchanges the legs. -/
theorem comm_comp_adicEval_flip (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    (TensorProduct.comm (PowerSeries k) M N).toLinearMap ∘ₗ
        adicEval (pairLegs φ ψ) (Canon.HAdic.flip u) =
      adicEval (pairLegs ψ φ) u ∘ₗ (TensorProduct.comm (PowerSeries k) M N).toLinearMap := by
  rw [Canon.HAdic.flip, Canon.adicEval_map]
  refine Canon.adicEval_intertwine _ _ _ (intertwine_of_single
    (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · rw [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_zero,
      show (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) 0 = 1 from rfl, pairLegs_one]
    exact TensorProduct.ext' fun a b => rfl
  · rw [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_one,
      show (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) 1 = 0 from rfl, pairLegs_zero]
    exact TensorProduct.ext' fun a b => rfl

/-- A series in the first two of three legs acts on the first two factors. -/
theorem adicEval_tripleLegs_leg12 (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    adicEval (tripleLegs φ ψ χ) (Canon.HAdic.leg12 u) = (adicEval (pairLegs φ ψ) u).rTensor P := by
  rw [Canon.HAdic.leg12, Canon.adicEval_map, ← adicEval_rightFactor]
  congr 2
  refine PiTensorProduct.algHom_ext (Fin.forall_fin_two.2
    ⟨AlgHom.ext fun x => ?_, AlgHom.ext fun x => ?_⟩)
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_zero]
    exact tripleLegs_zero φ ψ χ x
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_one]
    exact tripleLegs_one φ ψ χ x

/-- A series in the last two of three legs acts on the last two factors. -/
theorem assoc_comp_adicEval_leg23 (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ
        adicEval (tripleLegs φ ψ χ) (Canon.HAdic.leg23 u) =
      (adicEval (pairLegs ψ χ) u).lTensor M ∘ₗ
        (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap := by
  rw [Canon.HAdic.leg23, Canon.adicEval_map, ← adicEval_leftFactor]
  refine Canon.adicEval_intertwine _ _ _ (intertwine_of_single
    (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_zero]
    rw [show (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) 0 = 1 from rfl, tripleLegs_one]
    exact TensorProduct.ext_threefold fun a b c => rfl
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_one]
    rw [show (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) 1 = 2 from rfl, tripleLegs_two]
    exact TensorProduct.ext_threefold fun a b c => rfl

/-- A series in the outer two of three legs acts on the outer factors. -/
theorem rightComm_comp_adicEval_leg13 (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    (TensorProduct.rightComm (PowerSeries k) M N P).toLinearMap ∘ₗ
        adicEval (tripleLegs φ ψ χ) (Canon.HAdic.leg13 u) =
      (adicEval (pairLegs φ χ) u).rTensor N ∘ₗ
        (TensorProduct.rightComm (PowerSeries k) M N P).toLinearMap := by
  rw [Canon.HAdic.leg13, Canon.adicEval_map, ← adicEval_rightFactor]
  refine Canon.adicEval_intertwine _ _ _ (intertwine_of_single
    (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_zero]
    rw [show (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) 0 = 0 from rfl, tripleLegs_zero]
    exact TensorProduct.ext_threefold fun a b c => rfl
  · simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single, pairLegs_one]
    rw [show (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) 1 = 2 from rfl, tripleLegs_two]
    exact TensorProduct.ext_threefold fun a b c => rfl

/-- Doubling the first leg gives the action through the comultiplication on the first two
factors. -/
theorem adicEval_tripleLegs_comulFirst (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A))
    (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    adicEval (tripleLegs φ ψ χ) (Canon.HAdic.extend (Canon.comulFirst Δ) u) =
      adicEval (pairLegs ((adicEval (pairLegs φ ψ)).comp Δ) χ) u := by
  rw [adicEval_extend]
  congr 2
  refine PiTensorProduct.algHom_ext (Fin.forall_fin_two.2
    ⟨AlgHom.ext fun x => ?_, AlgHom.ext fun x => ?_⟩)
  · simp only [AlgHom.comp_apply, Canon.comulFirst, tensorPowerLift_single, pairLegs_zero,
      Matrix.cons_val_zero]
    exact adicEval_tripleLegs_leg12 φ ψ χ (Δ x)
  · simp only [AlgHom.comp_apply, Canon.comulFirst, tensorPowerLift_single, pairLegs_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Canon.legSeries]
    rw [Canon.adicEval_map]
    exact (Canon.adicEval_C _ x).trans (tripleLegs_two φ ψ χ x)

/-- Doubling the second leg gives the action through the comultiplication on the last two
factors. -/
theorem assoc_comp_adicEval_comulSecond (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A))
    (u : PowerSeries (⨂[k] _ : Fin 2, A)) :
    (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap ∘ₗ
        adicEval (tripleLegs φ ψ χ) (Canon.HAdic.extend (Canon.comulSecond Δ) u) =
      adicEval (pairLegs φ ((adicEval (pairLegs ψ χ)).comp Δ)) u ∘ₗ
        (TensorProduct.assoc (PowerSeries k) M N P).toLinearMap := by
  rw [adicEval_extend]
  refine Canon.adicEval_intertwine _ _ _ (intertwine_of_single
    (Fin.forall_fin_two.2 ⟨fun x => ?_, fun x => ?_⟩)) u
  · simp only [AlgHom.comp_apply, Canon.comulSecond, tensorPowerLift_single, pairLegs_zero,
      Matrix.cons_val_zero, Canon.legSeries]
    rw [Canon.adicEval_map, show adicEval ((tripleLegs φ ψ χ).comp (singleAlgHom 0))
      (Canon.constSeries k A x) = _ from (Canon.adicEval_C _ x).trans (tripleLegs_zero φ ψ χ x)]
    exact TensorProduct.ext_threefold fun a b c => rfl
  · simp only [AlgHom.comp_apply, Canon.comulSecond, tensorPowerLift_single, pairLegs_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact assoc_comp_adicEval_leg23 φ ψ χ (Δ x)

/-- A homomorphism of actions that kill a set kills the closed ideal of it placed in the legs. -/
theorem adicEval_eq_zero_of_mem_closedSpan_legs {n : ℕ} {S : Set (PowerSeries A)}
    (ρ : (⨂[k] _ : Fin n, A) →ₐ[k] Module.End (PowerSeries k) M)
    (h : ∀ i, ∀ r ∈ S,
      adicEval (ρ.comp (singleAlgHom (R := k) (A := fun _ : Fin n => A) i)) r = 0)
    {u : PowerSeries (⨂[k] _ : Fin n, A)}
    (hu : u ∈ Canon.HAdic.closedSpan
      {x | ∃ (i : Fin n) (r : _), r ∈ S ∧ Canon.legSeries i r = x}) :
    adicEval ρ u = 0 :=
  Canon.adicEval_eq_zero_of_mem_closedSpan ρ (by
    rintro _ ⟨i, r, hr, rfl⟩
    rw [Canon.legSeries, Canon.adicEval_map]
    exact h i r hr) hu

end Bridge.FockRosly

end
