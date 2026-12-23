import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Cohomology of 2-periodic complexes with zero or invertible differentials

Support for the tests of the cohomology and of the dimension of a matrix factorization: the
cohomology of a 2-periodic complex whose differentials vanish is the complex itself, it vanishes
when one differential is bijective, and multiplication by an element `a` of a local ring becomes
zero, respectively bijective, over the residue field when `a` lies in the maximal ideal,
respectively is a unit.
-/

universe v u

open TensorProduct IsLocalRing

namespace TwoPeriodicComplex

variable {k : Type u} [CommRing k] (N : TwoPeriodicComplex.{v} k)

/-- If both differentials of a 2-periodic complex vanish, its cohomology in degree `0` is the
module in degree `0`. -/
noncomputable def cohomologyZeroEquivOfEqZero (h₀ : N.d₀ = 0) (h₁ : N.d₁ = 0) :
    N.cohomologyZero ≃ₗ[k] N.X₀ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₁, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ (by rw [h₀, LinearMap.ker_zero]))

/-- If both differentials of a 2-periodic complex vanish, its cohomology in degree `1` is the
module in degree `1`. -/
noncomputable def cohomologyOneEquivOfEqZero (h₀ : N.d₀ = 0) (h₁ : N.d₁ = 0) :
    N.cohomologyOne ≃ₗ[k] N.X₁ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [h₀, LinearMap.range_zero, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ (by rw [h₁, LinearMap.ker_zero]))

/-- If the differential leaving degree `0` is injective, the cohomology in degree `0`
vanishes. -/
theorem subsingleton_cohomologyZero_of_injective (h : Function.Injective N.d₀) :
    Subsingleton N.cohomologyZero := by
  have : Subsingleton (LinearMap.ker N.d₀) := by
    rw [LinearMap.ker_eq_bot.2 h]
    infer_instance
  infer_instance

/-- If the differential leaving degree `0` is surjective, the cohomology in degree `1`
vanishes. -/
theorem subsingleton_cohomologyOne_of_surjective (h : Function.Surjective N.d₀) :
    Subsingleton N.cohomologyOne := by
  refine Submodule.Quotient.subsingleton_iff.2 ?_
  rw [LinearMap.range_eq_top.2 h, Submodule.comap_top]

/-- Over a field, if both differentials vanish, the cohomology has the rank of the two modules
together. -/
theorem rank_cohomology_of_zero {K : Type u} [Field K] (N : TwoPeriodicComplex.{v} K)
    (h₀ : N.d₀ = 0) (h₁ : N.d₁ = 0) :
    Module.rank K N.cohomology = Module.rank K N.X₀ + Module.rank K N.X₁ := by
  rw [rank_prod', (N.cohomologyZeroEquivOfEqZero h₀ h₁).rank_eq,
    (N.cohomologyOneEquivOfEqZero h₀ h₁).rank_eq]

/-- If the differential leaving degree `0` is bijective, the cohomology vanishes. -/
theorem subsingleton_cohomology_of_bijective (h : Function.Bijective N.d₀) :
    Subsingleton N.cohomology := by
  have := N.subsingleton_cohomologyZero_of_injective h.1
  have := N.subsingleton_cohomologyOne_of_surjective h.2
  infer_instance

end TwoPeriodicComplex

namespace MatrixFactorization

variable {R : Type u} [CommRing R]

/-- The rank-one Koszul factorization `{a, b}` of `a * b`: the modules are `R` and `R`, the
differentials are multiplication by `a` and by `b`. -/
def rankOneKoszul (a b : R) : MatrixFactorization.{u} R (a * b) :=
  ⟨{ X₀ := ModuleCat.of R R
     X₁ := ModuleCat.of R R
     d₀ := a • LinearMap.id
     d₁ := b • LinearMap.id
     d₁_comp_d₀ := by
       ext
       simp [mul_comm]
     d₀_comp_d₁ := by
       ext
       simp },
    (inferInstance : Module.Free R R), (inferInstance : Module.Free R R)⟩

/-- The factorization of `0` with the free module `X` in degree `0`, the free module `Y` in
degree `1` and zero differentials. -/
def zeroOn (X Y : Type u) [AddCommGroup X] [Module R X] [Module.Free R X] [AddCommGroup Y]
    [Module R Y] [Module.Free R Y] : MatrixFactorization.{u} R 0 :=
  ⟨{ X₀ := ModuleCat.of R X
     X₁ := ModuleCat.of R Y
     d₀ := 0
     d₁ := 0
     d₁_comp_d₀ := by simp
     d₀_comp_d₁ := by simp },
    (inferInstance : Module.Free R X), (inferInstance : Module.Free R Y)⟩

/-- The contractible factorization of `0` on a free module `X`: both modules are `X`, the
differential leaving degree `0` is the identity and the other one is zero. -/
def contractibleOn (X : Type u) [AddCommGroup X] [Module R X] [Module.Free R X] :
    MatrixFactorization.{u} R 0 :=
  ⟨{ X₀ := ModuleCat.of R X
     X₁ := ModuleCat.of R X
     d₀ := LinearMap.id
     d₁ := 0
     d₁_comp_d₀ := by simp
     d₀_comp_d₁ := by simp },
    (inferInstance : Module.Free R X), (inferInstance : Module.Free R X)⟩

end MatrixFactorization

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R] (X : Type v) [AddCommGroup X] [Module R X]

/-- Over the residue field, multiplication by an element of the maximal ideal is zero. -/
theorem baseChange_smul_id_eq_zero {a : R} (ha : a ∈ maximalIdeal R) :
    (a • (LinearMap.id : X →ₗ[R] X)).baseChange (ResidueField R) = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply, ← algebraMap_smul (ResidueField R) a x,
    ResidueField.algebraMap_eq, (residue_eq_zero_iff a).mpr ha, zero_smul]

/-- Over the residue field, multiplication by a unit is bijective. -/
theorem bijective_baseChange_smul_id {a : R} (ha : IsUnit a) :
    Function.Bijective ((a • (LinearMap.id : X →ₗ[R] X)).baseChange (ResidueField R)) := by
  obtain ⟨u, rfl⟩ := ha
  refine Function.bijective_iff_has_inverse.2
    ⟨(((↑u⁻¹ : R)) • (LinearMap.id : X →ₗ[R] X)).baseChange (ResidueField R), fun x => ?_,
      fun x => ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : ((↑u⁻¹ : R) • (LinearMap.id : X →ₗ[R] X)) ∘ₗ ((u : R) • LinearMap.id) =
        LinearMap.id := by
      ext y
      simp [smul_smul]
    rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    have : ((u : R) • (LinearMap.id : X →ₗ[R] X)) ∘ₗ ((↑u⁻¹ : R) • LinearMap.id) =
        LinearMap.id := by
      ext y
      simp [smul_smul]
    rw [this, LinearMap.baseChange_id, LinearMap.id_apply]

/-- The residue field tensored with the ring has rank one over the residue field. -/
theorem rank_residueField_tensor_self :
    Module.rank (ResidueField R) (ResidueField R ⊗[R] R) = 1 := by
  rw [(TensorProduct.AlgebraTensorModule.rid R (ResidueField R) (ResidueField R)).rank_eq,
    Module.rank_self]

/-- The residue field tensored with a free module has the rank of the module. -/
theorem rank_residueField_tensor (Y : Type u) [AddCommGroup Y] [Module R Y] [Module.Free R Y] :
    Module.rank (ResidueField R) (ResidueField R ⊗[R] Y) = Module.rank R Y := by
  rw [Module.rank_baseChange, Cardinal.lift_id]

/-- The residue field tensored with the zero module is zero. -/
theorem subsingleton_residueField_tensor_punit :
    Subsingleton (ResidueField R ⊗[R] PUnit.{u + 1}) :=
  ⟨fun x y => by
    have h : ∀ z : ResidueField R ⊗[R] PUnit.{u + 1}, z = 0 := fun z =>
      TensorProduct.induction_on z rfl (fun a b => by rw [Subsingleton.elim b 0, tmul_zero])
        (fun a b ha hb => by rw [ha, hb, add_zero])
    rw [h x, h y]⟩

/-- The free module on the natural numbers over a local ring is not finitely generated. -/
theorem not_finite_finsupp_nat : ¬ Module.Finite R (ℕ →₀ R) := fun _ =>
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := R) (ι := ℕ))
  not_finite ℕ

end IsLocalRing
