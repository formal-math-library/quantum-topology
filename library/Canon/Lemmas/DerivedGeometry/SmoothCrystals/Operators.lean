import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Projective
import Mathlib.LinearAlgebra.Contraction

/-!
# Differential operators as linear maps out of principal parts

For a `k`-algebra `R` and an `R`-module `N` the `k`-linear maps `R → N` of order at most `n` are
the `R`-linear maps out of the principal parts of order `n` (EGA IV 16.8.8). If these are finite
projective, as for smooth `R`, the operators with values in `N` are the tensor product of `N` with
the operators with values in `R`.

## Main results

* `isDifferentialOperatorLE_iff_liftBaseChange`: the order as a vanishing condition.
* `operatorEquiv`: operators of order at most `n` as linear maps out of principal parts.
* `contractLE_bijective`, `contract_bijective`: operators with values in a module.
-/

noncomputable section

open TensorProduct

namespace DerivedGeometry.SmoothCrystals

section Order

variable {k R N : Type*} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup N] [Module k N]
  [Module R N] [IsScalarTower k R N]

/-- The linear extension of a commutator is the linear extension precomposed with multiplication
by the difference of the two images of the scalar. -/
theorem liftBaseChange_scalarCommutator (P : R →ₗ[k] N) (a : R) (z : R ⊗[k] R) :
    (scalarCommutator P a).liftBaseChange R z =
      P.liftBaseChange R (z * ((1 : R) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : R))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul b m =>
    simp only [LinearMap.liftBaseChange_tmul, scalarCommutator_apply, mul_sub,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sub, smul_sub, smul_smul]
    rw [smul_eq_mul, mul_comm a m]

/-- An operator has order at most `n` when its linear extension to `R ⊗ R` kills the `n + 1`-st
power of the ideal of the diagonal. -/
theorem isDifferentialOperatorLE_iff_liftBaseChange {n : ℕ} {P : R →ₗ[k] N} :
    IsDifferentialOperatorLE R n P ↔
      ∀ z ∈ KaehlerDifferential.ideal k R ^ (n + 1), P.liftBaseChange R z = 0 := by
  have key : ∀ (P : R →ₗ[k] N) (J : Ideal (R ⊗[k] R)),
      (∀ z ∈ J * KaehlerDifferential.ideal k R, P.liftBaseChange R z = 0) ↔
        ∀ a : R, ∀ z ∈ J, (scalarCommutator P a).liftBaseChange R z = 0 := by
    intro P J
    refine ⟨fun h a z hz => ?_, fun h z hz => ?_⟩
    · rw [liftBaseChange_scalarCommutator]
      exact h _ (Ideal.mul_mem_mul hz
        (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a))
    · refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) fun x y hx hy => by simp [hx, hy]
      rw [← KaehlerDifferential.span_range_eq_ideal] at hy
      induction hy using Submodule.span_induction generalizing x with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        rw [← liftBaseChange_scalarCommutator]
        exact h a x hx
      | zero => simp
      | add y y' _ _ ih ih' => rw [mul_add, map_add, ih x hx, ih' x hx, add_zero]
      | smul w y _ ih =>
        rw [smul_eq_mul, ← mul_assoc]
        exact ih (x * w) (Ideal.mul_mem_right w J hx)
  induction n generalizing P with
  | zero =>
    rw [zero_add, pow_one, ← Ideal.top_mul (KaehlerDifferential.ideal k R), key]
    refine ⟨fun h a z _ => ?_, fun h a m => sub_eq_zero.1 ?_⟩
    · have hc : scalarCommutator P a = 0 := by
        ext m
        simp only [scalarCommutator_apply, LinearMap.zero_apply]
        exact sub_eq_zero.2 (h a m)
      simp [hc]
    · simpa using h a ((1 : R) ⊗ₜ[k] m) trivial
  | succ n ih =>
    rw [pow_succ _ (n + 1), key, isDifferentialOperatorLE_succ_iff]
    exact forall_congr' fun a => ih

variable (k R N)

/-- The operators of order at most `n` from `R` to `N`, as a submodule for the action on `N`. -/
def operatorsLE (n : ℕ) : Submodule R (R →ₗ[k] N) where
  carrier := {P | IsDifferentialOperatorLE R n P}
  add_mem' hP hQ := IsDifferentialOperatorLE.add hP hQ
  zero_mem' := IsDifferentialOperatorLE.zero n
  smul_mem' r P hP := by
    have h := (IsDifferentialOperatorLE.lsmul (k := k) (M := N) r).comp hP
    rw [zero_add] at h
    exact h

/-- Membership in the operators of order at most `n`. -/
@[simp]
theorem mem_operatorsLE {n : ℕ} {P : R →ₗ[k] N} :
    P ∈ operatorsLE k R N n ↔ IsDifferentialOperatorLE R n P :=
  Iff.rfl

/-- The operators of order at most `n` grow with `n`. -/
theorem operatorsLE_mono : Monotone (operatorsLE k R N) :=
  fun _ _ h _ hP => IsDifferentialOperatorLE.mono h hP

/-- The operators of finite order from `R` to `N`. -/
def operators : Submodule R (R →ₗ[k] N) :=
  ⨆ n, operatorsLE k R N n

/-- The operators of order at most `n` have finite order. -/
theorem operatorsLE_le (n : ℕ) : operatorsLE k R N n ≤ operators k R N :=
  le_iSup (operatorsLE k R N) n

/-- An operator has finite order when it lies in some order piece. -/
@[simp]
theorem mem_operators {P : R →ₗ[k] N} :
    P ∈ operators k R N ↔ ∃ n, IsDifferentialOperatorLE R n P := by
  rw [operators, Submodule.mem_iSup_of_directed _ (operatorsLE_mono k R N).directed_le]
  rfl

variable {k R N}

/-- The restriction of a linear map out of the principal parts to the second factor. -/
def restrictSecond (n : ℕ) :
    (PrincipalParts k R n →ₗ[R] N) →ₗ[R] (R →ₗ[k] N) where
  toFun φ := (φ.restrictScalars k).comp (PrincipalParts.incl k R n).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `restrictSecond` evaluates at the second structure map. -/
@[simp]
theorem restrictSecond_apply (n : ℕ) (φ : PrincipalParts k R n →ₗ[R] N) (r : R) :
    restrictSecond n φ r = φ (PrincipalParts.incl k R n r) :=
  rfl

/-- The linear extension of the restriction of a map out of the principal parts. -/
theorem liftBaseChange_restrictSecond (n : ℕ) (φ : PrincipalParts k R n →ₗ[R] N)
    (z : R ⊗[k] R) :
    (restrictSecond n φ).liftBaseChange R z = φ (PrincipalParts.mk k R n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    rw [LinearMap.liftBaseChange_tmul, restrictSecond_apply, ← map_smul,
      PrincipalParts.mk_tmul, Algebra.smul_def]

/-- Restriction identifies the linear maps out of the principal parts with the operators. -/
theorem restrictSecond_bijOn (n : ℕ) :
    Function.Injective (restrictSecond (k := k) (R := R) (N := N) n) ∧
      LinearMap.range (restrictSecond (k := k) (R := R) (N := N) n) = operatorsLE k R N n := by
  refine ⟨fun φ ψ h => LinearMap.ext fun x => ?_, le_antisymm ?_ fun P hP => ?_⟩
  · obtain ⟨z, rfl⟩ := PrincipalParts.mk_surjective k R n x
    rw [← liftBaseChange_restrictSecond, ← liftBaseChange_restrictSecond, h]
  · rintro _ ⟨φ, rfl⟩
    rw [mem_operatorsLE, isDifferentialOperatorLE_iff_liftBaseChange]
    intro z hz
    rw [← PrincipalParts.ker_mk, RingHom.mem_ker] at hz
    rw [liftBaseChange_restrictSecond, hz, map_zero]
  · rw [mem_operatorsLE, isDifferentialOperatorLE_iff_liftBaseChange] at hP
    have hle : LinearMap.ker (PrincipalParts.mk k R n).toLinearMap ≤
        LinearMap.ker (P.liftBaseChange R) := fun z hz => by
      refine hP z ?_
      rw [← PrincipalParts.ker_mk]
      exact hz
    refine ⟨(Submodule.liftQ _ _ hle).comp
      ((PrincipalParts.mk k R n).toLinearMap.quotKerEquivOfSurjective
        (PrincipalParts.mk_surjective k R n)).symm.toLinearMap, LinearMap.ext fun r => ?_⟩
    rw [restrictSecond_apply, PrincipalParts.incl_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have : ((PrincipalParts.mk k R n).toLinearMap.quotKerEquivOfSurjective
        (PrincipalParts.mk_surjective k R n)).symm (PrincipalParts.mk k R n (1 ⊗ₜ[k] r)) =
        Submodule.Quotient.mk ((1 : R) ⊗ₜ[k] r) := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [this, Submodule.liftQ_apply, LinearMap.liftBaseChange_tmul, one_smul]

variable (k R N) in
/-- The operators of order at most `n` are the linear maps out of the principal parts of
order `n`. -/
def operatorEquiv (n : ℕ) : (PrincipalParts k R n →ₗ[R] N) ≃ₗ[R] operatorsLE k R N n :=
  (LinearEquiv.ofInjective _ (restrictSecond_bijOn n).1).trans
    (LinearEquiv.ofEq _ _ (restrictSecond_bijOn n).2)

/-- `operatorEquiv` evaluates at the second structure map. -/
@[simp]
theorem operatorEquiv_apply (n : ℕ) (φ : PrincipalParts k R n →ₗ[R] N) (r : R) :
    (operatorEquiv k R N n φ : R →ₗ[k] N) r = φ (PrincipalParts.incl k R n r) :=
  rfl

end Order

section Contraction

variable (k R N : Type*) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup N] [Module k N]
  [Module R N] [IsScalarTower k R N]

/-- `c ⊗ P ↦ (r ↦ P r • c)` on the operators in a submodule. -/
def contractOn (D : Submodule R (R →ₗ[k] R)) : N ⊗[R] D →ₗ[R] (R →ₗ[k] N) :=
  TensorProduct.lift
    { toFun := fun c =>
        { toFun := fun P => ((LinearMap.toSpanSingleton R N c).restrictScalars k).comp P.1
          map_add' := fun P Q => by ext r; simp [add_smul]
          map_smul' := fun a P => by ext r; simp [mul_smul] }
      map_add' := fun c c' => by ext P r; simp
      map_smul' := fun a c => by ext P r; simp [smul_comm a] }

/-- `contractOn` on pure tensors. -/
@[simp]
theorem contractOn_tmul (D : Submodule R (R →ₗ[k] R)) (c : N) (P : D) (r : R) :
    contractOn k R N D (c ⊗ₜ[R] P) r = P.1 r • c :=
  rfl

/-- Contraction of operators of order at most `n`. -/
abbrev contractLE (n : ℕ) : N ⊗[R] operatorsLE k R R n →ₗ[R] (R →ₗ[k] N) :=
  contractOn k R N (operatorsLE k R R n)

/-- Contraction of operators of finite order. -/
abbrev contract : N ⊗[R] operators k R R →ₗ[R] (R →ₗ[k] N) :=
  contractOn k R N (operators k R R)

variable [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- With finite projective principal parts, `N ⊗ D` of order at most `n` consists of the operators
of order at most `n` with values in `N`. -/
theorem contractLE_bijective (n : ℕ) :
    Function.Injective (contractLE k R N n) ∧
      LinearMap.range (contractLE k R N n) = operatorsLE k R N n := by
  let e : N ⊗[R] operatorsLE k R R n ≃ₗ[R] (PrincipalParts k R n →ₗ[R] N) :=
    (TensorProduct.comm R N (operatorsLE k R R n)).trans
      ((TensorProduct.congr (operatorEquiv k R R n).symm (LinearEquiv.refl R N)).trans
        (dualTensorHomEquiv R (PrincipalParts k R n) N))
  have h : contractLE k R N n = (restrictSecond n).comp e.toLinearMap := by
    refine TensorProduct.ext' fun c P => LinearMap.ext fun r => ?_
    obtain ⟨φ, rfl⟩ := (operatorEquiv k R R n).surjective P
    simp [e]
  rw [h]
  exact ⟨(restrictSecond_bijOn n).1.comp e.injective, by
    rw [LinearEquiv.range_comp, (restrictSecond_bijOn n).2]⟩

/-- With finite projective principal parts, `N ⊗ D` consists of the operators of finite order with
values in `N`. -/
theorem contract_bijective :
    Function.Injective (contract k R N) ∧
      LinearMap.range (contract k R N) = operators k R N := by
  have hcomp : ∀ n, contract k R N ∘ₗ LinearMap.lTensor N
      (Submodule.inclusion (operatorsLE_le k R R n)) = contractLE k R N n := fun n =>
    TensorProduct.ext' fun c P => rfl
  have hex : ∀ x : N ⊗[R] operators k R R, ∃ (n : ℕ) (y : N ⊗[R] operatorsLE k R R n),
      LinearMap.lTensor N (Submodule.inclusion (operatorsLE_le k R R n)) y = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, map_zero _⟩
    | tmul c P =>
      obtain ⟨n, hn⟩ := (mem_operators k R R).1 P.2
      exact ⟨n, c ⊗ₜ[R] ⟨P.1, hn⟩, rfl⟩
    | add x y hx hy =>
      obtain ⟨a, u, rfl⟩ := hx
      obtain ⟨b, v, rfl⟩ := hy
      refine ⟨max a b,
        LinearMap.lTensor N (Submodule.inclusion (operatorsLE_mono k R R (le_max_left a b))) u +
          LinearMap.lTensor N (Submodule.inclusion (operatorsLE_mono k R R (le_max_right a b))) v,
        ?_⟩
      rw [map_add, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
      rfl
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨n, y, rfl⟩ := hex x
    have hy : contractLE k R N n y = 0 := by rw [← hcomp n, LinearMap.comp_apply, hx]
    rw [(contractLE_bijective k R N n).1 (hy.trans (map_zero _).symm), map_zero]

  · refine le_antisymm ?_ (iSup_le fun n => ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨n, y, rfl⟩ := hex x
      refine operatorsLE_le k R N n ?_
      rw [← (contractLE_bijective k R N n).2]
      exact ⟨y, by rw [← hcomp n]; rfl⟩
    · rw [← (contractLE_bijective k R N n).2, ← hcomp n]
      exact LinearMap.range_comp_le_range _ _

end Contraction

end DerivedGeometry.SmoothCrystals
