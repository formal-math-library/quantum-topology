import Canon.Lemmas.ComplementaryLemmas.SpinField.Sector
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Vacuum expectation values of a free fermion

The states of a sector of a free fermion map to the exterior algebra on the creation modes. The
scalar part is the vacuum expectation value.

## Main results

* `ComplementaryLemmas.SpinField.expectation`: the vacuum expectation value.
* `ComplementaryLemmas.SpinField.vacuum_ne_zero`: the vacuum is not zero.
-/

open MajoranaFermion

noncomputable section

namespace ComplementaryLemmas.SpinField

/-- The factor of the creation part of a mode. -/
def creationFactor (t k : ℤ) : ℂ := if 2 * k + t ≤ 0 then 1 else 0

/-- The factor of the annihilation part of a mode. -/
def annihilationFactor (t k : ℤ) : ℂ :=
  if 2 * k + t < 0 then 0 else if 2 * k + t = 0 then 2⁻¹ else 1

/-- Multiplication by the creation mode `k` on the exterior algebra. -/
def create (k : ℤ) : Module.End ℂ (ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Finsupp.single k 1))

/-- Removal of the creation mode `k` on the exterior algebra. -/
def remove (k : ℤ) : Module.End ℂ (ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :=
  CliffordAlgebra.contractLeft (Finsupp.lapply k)

/-- Creation modes anticommute. -/
theorem create_create (j k : ℤ) (x : ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :
    create j (create k x) = -create k (create j x) := by
  rw [eq_neg_iff_add_eq_zero]
  change _ * (_ * x) + _ * (_ * x) = 0
  rw [← mul_assoc, ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul]

/-- Removals of creation modes anticommute. -/
theorem remove_remove (j k : ℤ) (x : ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :
    remove j (remove k x) = -remove k (remove j x) :=
  CliffordAlgebra.contractLeft_comm _ _ _

/-- The anticommutator of the removal of a mode with the creation of a mode. -/
theorem remove_create (j k : ℤ) (x : ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :
    remove j (create k x) = (if k = j then 1 else 0 : ℂ) • x - create k (remove j x) := by
  refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
  rw [Finsupp.lapply_apply, Finsupp.single_apply]
  rfl

/-- The modes of a free fermion on the exterior algebra. -/
def exteriorMode (t k : ℤ) : Module.End ℂ (ExteriorAlgebra ℂ (ℤ →₀ ℂ)) :=
  creationFactor t k • create k + annihilationFactor t k • remove (-k - t)

/-- The anticommutators of the modes on the exterior algebra. -/
theorem exteriorMode_mul_add_swap (t j k : ℤ) :
    exteriorMode t j * exteriorMode t k + exteriorMode t k * exteriorMode t j =
      if j + k + t = 0 then 1 else 0 := by
  refine LinearMap.ext fun x => ?_
  have h1 : (if j + k + t = 0 then 1 else 0 : Module.End ℂ (ExteriorAlgebra ℂ (ℤ →₀ ℂ))) x =
      (annihilationFactor t j * creationFactor t k * (if k = -j - t then 1 else 0) +
        annihilationFactor t k * creationFactor t j * (if j = -k - t then 1 else 0)) • x := by
    unfold annihilationFactor creationFactor
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [h1]
  simp only [exteriorMode, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, map_add,
    map_smul, remove_create, create_create j k, remove_remove (-j - t)]
  module

/-- The vacuum expectation value of the states of a sector. -/
def expectation (s : FermionSector) : SectorSpace s →ₗ[ℂ] ℂ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    liftSector (s := s) (m := 1) (exteriorMode_mul_add_swap s.shift) (fun k hk => by
      have h : remove (-k - s.shift) 1 = 0 := CliffordAlgebra.contractLeft_one _ _
      rw [exteriorMode, creationFactor, if_neg (by omega), zero_smul, zero_add,
        LinearMap.smul_apply, h, smul_zero])

/-- The expectation value of the vacuum is one. -/
theorem expectation_vacuum (s : FermionSector) : expectation s (vacuum s) = 1 := by
  rw [expectation, LinearMap.comp_apply, liftSector_vacuum]
  exact map_one ExteriorAlgebra.algebraMapInv

/-- The vacuum is not zero. -/
theorem vacuum_ne_zero (s : FermionSector) : vacuum s ≠ 0 := fun h =>
  one_ne_zero ((expectation_vacuum s).symm.trans ((congrArg _ h).trans (map_zero _)))

/-- Created states have expectation value zero. -/
theorem expectation_mode_smul {s : FermionSector} {k : ℤ} (hk : 2 * k + s.shift < 0)
    (v : SectorSpace s) : expectation s (mode s k • v) = 0 := by
  have h : ∀ x, ExteriorAlgebra.algebraMapInv (create k x) = (0 : ℂ) := fun x => by
    rw [create, LinearMap.mulLeft_apply, map_mul, ExteriorAlgebra.algebraMapInv,
      ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]
  rw [expectation, LinearMap.comp_apply, liftSector_mode_smul, exteriorMode, annihilationFactor,
    if_pos hk, zero_smul, add_zero, LinearMap.smul_apply, map_smul, AlgHom.toLinearMap_apply, h,
    smul_zero]

/-- The expectation value of a mode is zero. -/
theorem expectation_mode_smul_vacuum (s : FermionSector) (k : ℤ) :
    expectation s (mode s k • vacuum s) = 0 := by
  have h : ExteriorAlgebra.algebraMapInv (create k 1) = (0 : ℂ) := by
    rw [create, LinearMap.mulLeft_apply, map_mul, ExteriorAlgebra.algebraMapInv,
      ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, zero_mul]
  have h' : remove (-k - s.shift) 1 = 0 := CliffordAlgebra.contractLeft_one _ _
  rw [expectation, LinearMap.comp_apply, liftSector_mode_smul, liftSector_vacuum, exteriorMode,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h', smul_zero, add_zero,
    map_smul, AlgHom.toLinearMap_apply, h, smul_zero]

end ComplementaryLemmas.SpinField
