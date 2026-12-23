/-
Algebraic actions of the multiplicative group are gradings.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Algebraic actions of the multiplicative group

An action of the multiplicative group on a module `V` over `k` is an action of `Rˣ` on `R ⊗ V` for
every `k`-algebra `R`, natural in `R`.  It is the same as a grading of `V` by the integers: a unit
`u` acts on `R ⊗ Vₙ` by `uⁿ`.

## Main results

All names are in `ComplementaryLemmas.UnitsAction`.

* `apply_one_tmul`: a unit `u` acts by `∑ uⁿ ⊗ (part n)`.
* `isInternal`: `V` is the direct sum of the parts.
* `ofGrading`: the action of a grading.
-/

universe u v

open CategoryTheory TensorProduct AddMonoidAlgebra

noncomputable section

namespace ComplementaryLemmas.UnitsAction

variable {k : Type u} [CommRing k] {V : Type v} [AddCommGroup V] [Module k V]

/-- The unit `single g 1` of a group algebra. -/
def unitOf {G : Type*} [AddCommGroup G] (g : G) : (AddMonoidAlgebra k G)ˣ :=
  (AddMonoidAlgebra.of k G).toHomUnits (Multiplicative.ofAdd g)

/-- The unit `single g 1` as an element. -/
theorem val_unitOf {G : Type*} [AddCommGroup G] (g : G) :
    (unitOf g : (AddMonoidAlgebra k G)ˣ).val = single g 1 := rfl

/-- The powers of the unit `single g 1`. -/
theorem unitOf_zpow {G : Type*} [AddCommGroup G] (g : G) (n : ℤ) :
    (unitOf g : (AddMonoidAlgebra k G)ˣ) ^ n = unitOf (n • g) :=
  (map_zpow (AddMonoidAlgebra.of k G).toHomUnits (Multiplicative.ofAdd g) n).symm

/-- The product of two units `single g 1`. -/
theorem unitOf_mul {G : Type*} [AddCommGroup G] (g h : G) :
    (unitOf g * unitOf h : (AddMonoidAlgebra k G)ˣ) = unitOf (g + h) :=
  (map_mul (AddMonoidAlgebra.of k G).toHomUnits (Multiplicative.ofAdd g) _).symm

variable (k V) in
/-- The expansion of an element of `k[G] ⊗ V`. -/
abbrev expand (G : Type*) [AddCommGroup G] [DecidableEq G] :
    AddMonoidAlgebra k G ⊗[k] V ≃ₗ[k] G →₀ V :=
  TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis G k)

/-- The coefficients of a monomial. -/
theorem expand_single {G : Type*} [AddCommGroup G] [DecidableEq G] (g h : G) (v : V) :
    expand k V G (single g (1 : k) ⊗ₜ v) h = if g = h then v else 0 := by
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, ← AddMonoidAlgebra.basis_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1
  · rw [one_smul]
  · rw [zero_smul]

/-- The homomorphism from the Laurent polynomials that sends the variable to a unit. -/
def evalUnit {R : Type*} [CommRing R] [Algebra k R] (r : Rˣ) : AddMonoidAlgebra k ℤ →ₐ[k] R :=
  AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ r))

/-- The value at a monomial. -/
theorem evalUnit_single {R : Type*} [CommRing R] [Algebra k R] (r : Rˣ) (n : ℤ) :
    evalUnit (k := k) r (single n 1) = ((r ^ n : Rˣ) : R) := by
  rw [evalUnit, AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable (ρ : ∀ R : CommAlgCat.{u} k, (R : Type u)ˣ →* Module.End R (R ⊗[k] V))

/-- The part of degree `n` of a vector: the coefficient of `Tⁿ` when the variable `T` acts. -/
def part (n : ℤ) : V →ₗ[k] V :=
  Finsupp.lapply n ∘ₗ (expand k V ℤ).toLinearMap ∘ₗ
    (ρ (.of k (AddMonoidAlgebra k ℤ)) (unitOf 1)).restrictScalars k ∘ₗ TensorProduct.mk k _ V 1

/-- The parts of a vector. -/
def parts (v : V) : ℤ →₀ V :=
  expand k V ℤ (ρ (.of k (AddMonoidAlgebra k ℤ)) (unitOf 1) (1 ⊗ₜ v))

/-- The parts of a vector have finite support. -/
theorem parts_apply (v : V) (n : ℤ) : parts ρ v n = part ρ n v := rfl

variable {ρ}

/-- Naturality of the action in the algebra. -/
def IsNatural (ρ : ∀ R : CommAlgCat.{u} k, (R : Type u)ˣ →* Module.End R (R ⊗[k] V)) : Prop :=
  ∀ (R S : CommAlgCat.{u} k) (f : R →ₐ[k] S) (r : (R : Type u)ˣ) (x : R ⊗[k] V),
    ρ S (Units.map f r) (f.toLinearMap.rTensor V x) = f.toLinearMap.rTensor V (ρ R r x)

variable (ρ) in
/-- The variable acts by its powers on the parts. -/
theorem apply_variable (v : V) :
    ρ (.of k (AddMonoidAlgebra k ℤ)) (unitOf 1) (1 ⊗ₜ v) =
      (parts ρ v).sum fun n w => single n (1 : k) ⊗ₜ[k] w := by
  rw [← (expand k V ℤ).symm_apply_apply (ρ (.of k (AddMonoidAlgebra k ℤ)) (unitOf 1) (1 ⊗ₜ v))]
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  simp only [AddMonoidAlgebra.basis_apply]
  rfl

/-- **A unit acts by its powers on the parts**. -/
theorem apply_one_tmul (hρ : IsNatural ρ) (R : CommAlgCat.{u} k) (r : (R : Type u)ˣ) (v : V) :
    ρ R r (1 ⊗ₜ v) = (parts ρ v).sum fun n w => ((r ^ n : (R : Type u)ˣ) : R) ⊗ₜ w := by
  have h := hρ (.of k (AddMonoidAlgebra k ℤ)) R (evalUnit r) (unitOf (1 : ℤ)) (1 ⊗ₜ v)
  have h1 : Units.map (evalUnit (k := k) r).toMonoidHom (unitOf (1 : ℤ)) = r := Units.ext (by
    change evalUnit r (single 1 1) = _
    rw [evalUnit_single, zpow_one])
  rw [apply_variable, LinearMap.rTensor_tmul, Finsupp.sum, map_sum] at h
  refine (Eq.trans ?_ h).trans (Finset.sum_congr rfl fun n _ => ?_)
  · exact congrArg₂ (fun x y => ρ R x (y ⊗ₜ v)) h1.symm (map_one (evalUnit (k := k) r)).symm
  · rw [LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[k] parts ρ v n) (evalUnit_single r n)

/-- **A vector is the sum of its parts**. -/
theorem sum_parts (hρ : IsNatural ρ) (v : V) : (parts ρ v).sum (fun _ w => w) = v := by
  have h := apply_one_tmul hρ (.of k k) 1 v
  rw [map_one, Module.End.one_apply] at h
  have h' := congrArg (TensorProduct.lid k V) h
  rw [Finsupp.sum, map_sum] at h'
  refine (Finset.sum_congr rfl fun n _ => ?_).trans (h'.symm.trans ?_)
  · rw [one_zpow]
    exact ((TensorProduct.lid_tmul _ _).trans (one_smul _ _)).symm
  · exact (TensorProduct.lid_tmul _ _).trans (one_smul _ _)

/-- The parts of a part. -/
theorem part_part (hρ : IsNatural ρ) (m n : ℤ) (v : V) :
    part ρ m (part ρ n v) = if m = n then part ρ n v else 0 := by
  have h := apply_one_tmul hρ (.of k (AddMonoidAlgebra k (ℤ × ℤ)))
    (unitOf (1, 0) * unitOf (0, 1)) v
  rw [map_mul, Module.End.mul_apply, apply_one_tmul hρ, Finsupp.sum, Finsupp.sum, map_sum] at h
  have h' := congrArg (fun x => expand k V (ℤ × ℤ) x (m, n)) h
  simp only [map_sum, Finsupp.finsetSum_apply] at h'
  have e1 (i : ℤ) : expand k V (ℤ × ℤ) (ρ (.of k (AddMonoidAlgebra k (ℤ × ℤ))) (unitOf (1, 0))
      (((unitOf (0, 1) ^ i : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) : AddMonoidAlgebra k (ℤ × ℤ)) ⊗ₜ
        parts ρ v i)) (m, n) = if i = n then part ρ m (part ρ i v) else 0 := by
    have h1 :
        ((unitOf (0, 1) ^ i : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) : AddMonoidAlgebra k (ℤ × ℤ)) ⊗ₜ
          parts ρ v i = (single (0, i) (1 : k) : AddMonoidAlgebra k (ℤ × ℤ)) •
          ((1 : AddMonoidAlgebra k (ℤ × ℤ)) ⊗ₜ[k] part ρ i v) := by
      rw [unitOf_zpow, val_unitOf, TensorProduct.smul_tmul', smul_eq_mul, mul_one, parts_apply]
      congr 3
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero]
    have h2 (j : ℤ) : (single (0, i) (1 : k) : AddMonoidAlgebra k (ℤ × ℤ)) •
        (((unitOf (1, 0) ^ j : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) : AddMonoidAlgebra k (ℤ × ℤ)) ⊗ₜ[k]
          parts ρ (part ρ i v) j) = single (j, i) (1 : k) ⊗ₜ part ρ j (part ρ i v) := by
      rw [unitOf_zpow, val_unitOf, TensorProduct.smul_tmul', smul_eq_mul, single_mul_single,
        mul_one, parts_apply]
      congr 2
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add, add_zero]
    rw [h1, map_smul, apply_one_tmul hρ, Finsupp.sum, Finset.smul_sum, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · rw [h2, expand_single]
      simp only [Prod.mk.injEq, true_and]
    · intro j _ hj
      rw [h2, expand_single, if_neg fun h => hj (congrArg Prod.fst h)]
    · intro hm
      rw [Finsupp.notMem_support_iff.1 hm, tmul_zero, smul_zero, map_zero, Finsupp.zero_apply]
  have e2 (i : ℤ) : expand k V (ℤ × ℤ)
      ((((unitOf (1, 0) * unitOf (0, 1)) ^ i : (AddMonoidAlgebra k (ℤ × ℤ))ˣ) :
        AddMonoidAlgebra k (ℤ × ℤ)) ⊗ₜ parts ρ v i) (m, n) =
      if i = m ∧ i = n then part ρ i v else 0 := by
    rw [unitOf_mul, unitOf_zpow, val_unitOf, expand_single, parts_apply]
    simp only [Prod.mk_add_mk, zero_add, add_zero, Prod.smul_mk, smul_eq_mul, mul_one,
      Prod.mk.injEq]
  simp only [e1, e2] at h'
  have e3 : ∀ i ∉ (parts ρ v).support, part ρ i v = 0 := fun i hi => Finsupp.notMem_support_iff.1 hi
  rw [Finset.sum_eq_single n (fun i _ hi => if_neg hi) fun hn => by
      rw [if_pos rfl, e3 n hn, map_zero], if_pos rfl] at h'
  rw [h', Finset.sum_eq_single n (fun i _ hi => if_neg fun h => hi h.2) fun hn => by
      rw [e3 n hn, ite_self]]
  simp only [and_true, eq_comm]

variable (ρ) in
/-- The vectors of weight `n`: those whose only part is the one of degree `n`. -/
def weight (n : ℤ) : Submodule k V := LinearMap.range (part ρ n)

/-- The parts of a vector of weight `n`. -/
theorem part_of_mem_weight (hρ : IsNatural ρ) {n : ℤ} {v : V} (hv : v ∈ weight ρ n) (m : ℤ) :
    part ρ m v = if m = n then v else 0 := by
  obtain ⟨w, rfl⟩ := hv
  exact part_part hρ m n w

/-- **A module with an algebraic action of the multiplicative group is graded by the weights**. -/
theorem isInternal (hρ : IsNatural ρ) : DirectSum.IsInternal (weight ρ) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine fun i => Submodule.disjoint_def.2 fun v hv hv' => ?_
    have h : ⨆ (j : ℤ) (_ : j ≠ i), weight ρ j ≤ LinearMap.ker (part ρ i) :=
      iSup₂_le fun j hj w hw => LinearMap.mem_ker.2 <| by
        rw [part_of_mem_weight hρ hw, if_neg hj.symm]
    rw [← LinearMap.mem_ker.1 (h hv'), part_of_mem_weight hρ hv, if_pos rfl]
  · refine eq_top_iff.2 fun v _ => ?_
    rw [← sum_parts hρ v]
    exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n ⟨v, rfl⟩

section Grading

variable (𝒱 : ℤ → Submodule k V) [DirectSum.Decomposition 𝒱]

/-- The action of a unit on the elements `1 ⊗ v`, for a grading: by `rⁿ` in degree `n`. -/
def gradedMap (R : CommAlgCat.{u} k) (r : (R : Type u)ˣ) : V →ₗ[k] R ⊗[k] V :=
  DirectSum.toModule k ℤ _ (fun n => TensorProduct.mk k R V ((r ^ n : (R : Type u)ˣ) : R) ∘ₗ
    (𝒱 n).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv 𝒱).toLinearMap

/-- The value on a homogeneous vector. -/
theorem gradedMap_apply (R : CommAlgCat.{u} k) (r : (R : Type u)ˣ) {n : ℤ} {v : V} (hv : v ∈ 𝒱 n) :
    gradedMap 𝒱 R r v = ((r ^ n : (R : Type u)ˣ) : R) ⊗ₜ v := by
  rw [gradedMap, LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem _ hv]
  exact DirectSum.toModule_lof (M := fun i => 𝒱 i) k n ⟨v, hv⟩

/-- **A grading by the integers gives an action of the multiplicative group**. -/
def ofGrading (R : CommAlgCat.{u} k) : (R : Type u)ˣ →* Module.End R (R ⊗[k] V) where
  toFun r := (gradedMap 𝒱 R r).liftBaseChange R
  map_one' := by
    refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
    rw [LinearMap.liftBaseChange_tmul, Module.End.one_apply]
    induction v using DirectSum.Decomposition.inductionOn 𝒱 with
    | zero => rw [map_zero, smul_zero, tmul_zero]
    | homogeneous v =>
      rw [gradedMap_apply 𝒱 R 1 v.2, one_zpow, TensorProduct.smul_tmul', smul_eq_mul, Units.val_one,
        mul_one]
    | add v w hv hw => rw [map_add, smul_add, hv, hw, tmul_add]
  map_mul' r r' := by
    refine TensorProduct.AlgebraTensorModule.ext fun s v => ?_
    rw [LinearMap.liftBaseChange_tmul, Module.End.mul_apply, LinearMap.liftBaseChange_tmul]
    induction v using DirectSum.Decomposition.inductionOn 𝒱 with
    | zero => simp only [map_zero, smul_zero]
    | homogeneous v =>
      rw [gradedMap_apply 𝒱 R _ v.2, gradedMap_apply 𝒱 R _ v.2, map_smul,
        LinearMap.liftBaseChange_tmul, gradedMap_apply 𝒱 R _ v.2, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_zpow, Units.val_mul]
      congr 2
      exact mul_comm _ _
    | add v w hv hw => rw [map_add, smul_add, hv, hw, map_add, smul_add, map_add]

/-- The action of a unit on a homogeneous vector. -/
theorem ofGrading_apply (R : CommAlgCat.{u} k) (r : (R : Type u)ˣ) (s : R) {n : ℤ} {v : V}
    (hv : v ∈ 𝒱 n) : ofGrading 𝒱 R r (s ⊗ₜ v) = (s * (r ^ n : (R : Type u)ˣ) : R) ⊗ₜ v := by
  change (gradedMap 𝒱 R r).liftBaseChange R (s ⊗ₜ v) = _
  rw [LinearMap.liftBaseChange_tmul, gradedMap_apply 𝒱 R r hv, TensorProduct.smul_tmul',
    smul_eq_mul]

/-- The action of a grading is natural. -/
theorem isNatural_ofGrading : IsNatural (ofGrading 𝒱) := fun R S f r x => by
  induction x with
  | zero => simp only [map_zero]
  | tmul s v =>
    induction v using DirectSum.Decomposition.inductionOn 𝒱 with
    | zero => simp only [tmul_zero, map_zero]
    | homogeneous v =>
      rw [LinearMap.rTensor_tmul, ofGrading_apply 𝒱 S _ _ v.2, ofGrading_apply 𝒱 R _ _ v.2,
        LinearMap.rTensor_tmul]
      refine congrArg (· ⊗ₜ[k] (v : V)) ?_
      change f s * _ = f (s * _)
      rw [map_mul, ← map_zpow]
      rfl
    | add v w hv hw => rw [tmul_add, map_add, map_add, hv, hw, map_add, map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Grading

end ComplementaryLemmas.UnitsAction
