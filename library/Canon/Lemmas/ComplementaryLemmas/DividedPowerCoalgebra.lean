/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
import Canon.RingTheory.Coalgebra.Smooth

/-!
# The divided power coalgebra in one variable

For a commutative ring `R` the module `Γ*_R(R)` is free on the divided powers `γₙ = 1 ⊗ ⋯ ⊗ 1`.
With `Δ γₙ = ∑ γₐ ⊗ γ_b`, summed over `a + b = n`, and `ε γₙ = 0` for `n ≠ 0`, it is a smooth
coalgebra of dimension one.

## Main definitions

* `ComplementaryLemmas.dividedPowerCoalg`: the divided power coalgebra in one variable.

## Main results

* `ComplementaryLemmas.isSmoothOfDim_dividedPowerCoalg`: it is smooth of dimension one.
-/

universe u

open Coalgebra TensorProduct CategoryTheory DirectSum PiTensorProduct Finset

noncomputable section

namespace ComplementaryLemmas

variable (R : Type u) [CommRing R]

/-- The isomorphism of the `n`-th tensor power of `R` with `R`, the product of the factors. -/
def tensorPowerSelf (n : ℕ) : ⨂[R]^n R →ₗ[R] R :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)

@[simp]
theorem tensorPowerSelf_tprod (n : ℕ) (f : Fin n → R) :
    tensorPowerSelf R n (tprod R f) = ∏ i, f i := by
  simp [tensorPowerSelf]

/-- Every element of a tensor power of `R` is a multiple of `1 ⊗ ⋯ ⊗ 1`. -/
theorem tensorPowerSelf_smul (n : ℕ) (x : ⨂[R]^n R) :
    tensorPowerSelf R n x • tprod R (fun _ => (1 : R)) = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have hf : tprod R f = (∏ i, f i) • tprod R (fun _ : Fin n => (1 : R)) := by
      rw [← MultilinearMap.map_smul_univ]
      exact congrArg (tprod R) (funext fun i => (mul_one (f i)).symm)
    rw [map_smul, tensorPowerSelf_tprod, smul_assoc, ← hf]
  | add x y hx hy => rw [map_add, add_smul, hx, hy]

/-- All tensors over `R` are symmetric. -/
theorem mem_symmetricTensors_self (n : ℕ) (x : ⨂[R]^n R) :
    x ∈ TensorPower.symmetricTensors R n R := by
  rw [← tensorPowerSelf_smul R n x, TensorPower.symmetricTensors, Submodule.mem_iInf]
  intro σ
  rw [LinearMap.mem_eqLocus]
  simp

/-- The divided power `γₙ = 1 ⊗ ⋯ ⊗ 1`. -/
def dividedPower (n : ℕ) : DividedPowerCoalgebra R R :=
  lof R ℕ _ n ⟨tprod R fun _ => 1, mem_symmetricTensors_self R n _⟩

/-- The homogeneous elements of degree `n` are the multiples of `γₙ`. -/
theorem lof_eq_smul_dividedPower (n : ℕ) (x : TensorPower.symmetricTensors R n R) :
    lof R ℕ (fun n => TensorPower.symmetricTensors R n R) n x =
      tensorPowerSelf R n x • dividedPower R n := by
  rw [dividedPower, ← map_smul]
  exact congrArg _ (Subtype.ext (tensorPowerSelf_smul R n x).symm)

variable {R} in
/-- Linear maps that agree on the divided powers are equal. -/
theorem dividedPower_hom_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : DividedPowerCoalgebra R R →ₗ[R] M}
    (h : ∀ n, f (dividedPower R n) = g (dividedPower R n)) : f = g :=
  DirectSum.linearMap_ext R fun n => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, lof_eq_smul_dividedPower, map_smul, h]

/-- The linear map with given values on the divided powers. -/
def dividedPowerLift {M : Type*} [AddCommMonoid M] [Module R M] (f : ℕ → M) :
    DividedPowerCoalgebra R R →ₗ[R] M :=
  toModule R ℕ M fun n => LinearMap.toSpanSingleton R M (f n) ∘ₗ tensorPowerSelf R n ∘ₗ
    (TensorPower.symmetricTensors R n R).subtype

@[simp]
theorem dividedPowerLift_apply {M : Type*} [AddCommMonoid M] [Module R M] (f : ℕ → M) (n : ℕ) :
    dividedPowerLift R f (dividedPower R n) = f n := by
  simp [dividedPowerLift, dividedPower]

/-- The comultiplication and counit of the divided power coalgebra in one variable. -/
@[instance_reducible]
def dividedPowerStruct : CoalgebraStruct R (DividedPowerCoalgebra R R) where
  comul := dividedPowerLift R fun n =>
    ∑ p ∈ antidiagonal n, dividedPower R p.1 ⊗ₜ dividedPower R p.2
  counit := dividedPowerLift R fun n => if n = 0 then 1 else 0

attribute [local instance] dividedPowerStruct

theorem comul_dividedPower (n : ℕ) : comul (R := R) (dividedPower R n) =
    ∑ p ∈ antidiagonal n, dividedPower R p.1 ⊗ₜ dividedPower R p.2 :=
  dividedPowerLift_apply R _ n

theorem counit_dividedPower (n : ℕ) :
    counit (R := R) (dividedPower R n) = if n = 0 then 1 else 0 :=
  dividedPowerLift_apply R _ n

/-- The divided power coalgebra in one variable, on the module `Γ*_R(R)`. -/
@[instance_reducible]
def dividedPowerCoalgebra : Coalgebra R (DividedPowerCoalgebra R R) where
  coassoc := dividedPower_hom_ext fun n => by
    simp only [LinearMap.comp_apply, comul_dividedPower, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul, Finset.sum_sigma']
    apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
      (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc])
  rTensor_counit_comp_comul := dividedPower_hom_ext fun n => by
    simp only [LinearMap.comp_apply, comul_dividedPower, map_sum, LinearMap.rTensor_tmul,
      counit_dividedPower, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · rintro ⟨a, b⟩ h h'
      have : a ≠ 0 := by
        rintro rfl
        simp_all
      simp [this]
    · simp
  lTensor_counit_comp_comul := dividedPower_hom_ext fun n => by
    simp only [LinearMap.comp_apply, comul_dividedPower, map_sum, LinearMap.lTensor_tmul,
      counit_dividedPower, TensorProduct.mk_apply, LinearMap.flip_apply]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · rintro ⟨a, b⟩ h h'
      have : b ≠ 0 := by
        rintro rfl
        simp_all
      simp [this]
    · simp

attribute [local instance] dividedPowerCoalgebra

theorem isCocomm_dividedPower : IsCocomm R (DividedPowerCoalgebra R R) where
  comm_comp_comul := dividedPower_hom_ext fun n => by
    simp only [LinearMap.comp_apply, comul_dividedPower, map_sum, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul]
    exact Finset.Nat.sum_antidiagonal_swap
      (f := fun p => dividedPower R p.1 ⊗ₜ[R] dividedPower R p.2)

/-- The homogeneous components of `γₙ`. -/
theorem component_dividedPower (n a : ℕ) :
    (component R ℕ _ a (dividedPower R n) : ⨂[R]^a R) =
      if n = a then tprod R fun _ => 1 else 0 := by
  rw [dividedPower, component.of]
  split_ifs with h
  · subst h
    rfl
  · rfl

theorem toTensorPower_comul_dividedPower (n a b : ℕ) :
    DividedPowerCoalgebra.toTensorPower R R a b (comul (dividedPower R n)) =
      if n = a + b then tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ : Fin b => (1 : R))
      else 0 := by
  have h (p : ℕ × ℕ) : DividedPowerCoalgebra.toTensorPower R R a b
      (dividedPower R p.1 ⊗ₜ dividedPower R p.2) = if p = (a, b) then
        tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ : Fin b => (1 : R)) else 0 := by
    rw [DividedPowerCoalgebra.toTensorPower, TensorProduct.map_tmul, LinearMap.comp_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, Submodule.subtype_apply,
      component_dividedPower, component_dividedPower]
    rcases p with ⟨i, j⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]
  rw [comul_dividedPower, map_sum, Finset.sum_congr rfl fun p _ => h p, Finset.sum_ite_eq']
  simp [eq_comm]

/-- Cutting `1 ⊗ ⋯ ⊗ 1` in two. -/
theorem mulEquiv_symm_one (a b : ℕ) :
    (TensorPower.mulEquiv (R := R) (M := R) (n := a) (m := b)).symm (tprod R fun _ => (1 : R)) =
      tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ : Fin b => (1 : R)) := by
  rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  refine congrArg (tprod R) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left (fun _ : Fin a => (1 : R)) (fun _ : Fin b => 1) i).symm
  | right i => exact (Fin.append_right (fun _ : Fin a => (1 : R)) (fun _ : Fin b => 1) i).symm

/-- The coalgebra of divided powers is the divided power coalgebra of the module `R`. -/
theorem isCoalgEquiv_refl :
    DividedPowerCoalgebra.IsCoalgEquiv R R (LinearEquiv.refl R (DividedPowerCoalgebra R R)) := by
  have hδ : TensorProduct.map (LinearEquiv.refl R (DividedPowerCoalgebra R R)).toLinearMap
      (LinearEquiv.refl R (DividedPowerCoalgebra R R)).toLinearMap ∘ₗ comul ∘ₗ
        (LinearEquiv.refl R (DividedPowerCoalgebra R R)).symm.toLinearMap = comul (R := R) :=
    LinearMap.ext fun x => by simp
  refine ⟨fun a b x => ?_, fun n a b h x => ?_, fun x => ?_, fun n h x => ?_⟩
  · rw [hδ, lof_eq_smul_dividedPower, map_smul, map_smul, toTensorPower_comul_dividedPower,
      if_pos rfl, ← mulEquiv_symm_one, ← map_smul, tensorPowerSelf_smul]
  · rw [hδ, lof_eq_smul_dividedPower, map_smul, map_smul, toTensorPower_comul_dividedPower,
      if_neg h.symm, smul_zero]
  · have hx := tensorPowerSelf_smul R 0 x
    rw [lof_eq_smul_dividedPower]
    conv_rhs => rw [← hx]
    simp [counit_dividedPower]
  · simp [lof_eq_smul_dividedPower, counit_dividedPower, h]

/-- The module of divided powers is free, hence flat. -/
theorem flat_dividedPower : Module.Flat R (DividedPowerCoalgebra R R) := by
  have (n : ℕ) : Module.Flat R (TensorPower.symmetricTensors R n R) := by
    refine Module.Flat.of_linearEquiv (M := R) (LinearEquiv.ofLinearMap
      (tensorPowerSelf R n ∘ₗ (TensorPower.symmetricTensors R n R).subtype)
      (LinearMap.toSpanSingleton R _ ⟨tprod R fun _ => 1, mem_symmetricTensors_self R n _⟩)
      (LinearMap.ext_ring ?_) (LinearMap.ext fun x => Subtype.ext ?_))
    · simp
    · exact tensorPowerSelf_smul R n x
  infer_instance

/-- The divided power coalgebra in one variable: free on elements `γₙ` with
`Δ γₙ = ∑ γₐ ⊗ γ_b` for `a + b = n`. -/
def dividedPowerCoalg : FlatCocommCoalgCat.{u, u} R :=
  letI : AddCommGroup (DividedPowerCoalgebra R R) := Module.addCommMonoidToAddCommGroup R
  ⟨CoalgCat.of R (DividedPowerCoalgebra R R), flat_dividedPower R, isCocomm_dividedPower R⟩

/-- **The divided power coalgebra in one variable is smooth of dimension one.** -/
theorem isSmoothOfDim_dividedPowerCoalg : IsSmoothOfDim R (dividedPowerCoalg R).obj 1 :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    funext fun p => by
      have := p.nontrivial
      simp [Module.rankAtStalk_eq_finrank_of_free], .refl R _, isCoalgEquiv_refl R⟩

end ComplementaryLemmas
