/-
Lagrangian algebras are the condensable algebras without non-trivial local modules.
-/
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.WittGroup.FermionCondensation
import Canon.TensorCat.LagrangianAlgebra

/-!
# Lagrangian algebras by their local modules

Let `A` be a condensable algebra of a non-degenerate braided fusion category `C`.  Davydov,
Müger, Nikshych and Ostrik remark that `FPdim(A)² = FPdim(C)`, the condition on a Lagrangian
algebra, holds exactly when the local `A`-modules are vector spaces.

* `Checks.isLagrangianAlgebra_iff_isBraidedEquivalent`: `A` is Lagrangian if and only if its local
  modules are braided equivalent to the finite-dimensional vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace Checks

variable (k : Type v) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A braided fusion category is braided equivalent to the finite-dimensional vector spaces exactly
when its Frobenius–Perron dimension is `1`. -/
theorem isBraidedEquivalent_fgModuleCat_iff_FPdimCat_eq_one :
    IsBraidedEquivalent k C (FGModuleCat.{v} k) ↔ FPdimCat k C = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.isTensorEquivalent.isFusion
    rw [FPdimCat_eq_of_isTensorEquivalent k h.isTensorEquivalent,
      FrobeniusPerron.FPdimCat_fgModuleCat]
  · have := IsMultitensor.monoidalPreadditiveB k (C := C)
    have := IsMultitensor.monoidalLinear (k := k) (C := C)
    have := IsLocallyFinite.hasFiniteBiproducts k C
    exact isBraidedEquivalent_fgModuleCat_of_unit IsFusion.unit_end
      (exists_sum_comp_eq_id_of_FPdimCat_eq_one k h)

variable [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [MonObj A]
  [IsCommMonObj A] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A condensable algebra of a non-degenerate braided fusion category is Lagrangian exactly when
its local modules are braided equivalent to the finite-dimensional vector spaces. -/
theorem isLagrangianAlgebra_iff_isBraidedEquivalent (hC : HasTrivialMugerCenter C)
    (hA : IsCondensable k A) :
    IsLagrangianAlgebra k A ↔ IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k) := by
  have : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  rw [isBraidedEquivalent_fgModuleCat_iff_FPdimCat_eq_one, IsLagrangianAlgebra, and_iff_right hA,
    ← LocalMod.FPdimCat_mul_FPdim_sq k hC hA]
  have h : FPdim A ^ 2 ≠ 0 := fun h => by
    have h1 := LocalMod.FPdimCat_mul_FPdim_sq k hC hA
    rw [h, mul_zero] at h1
    exact absurd (one_le_FPdimCat_of_isFusion k C) (by rw [← h1]; norm_num)
  rw [eq_comm, mul_eq_right₀ h]

end Checks
