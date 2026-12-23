import Canon.CategoryTheory.Linear.FiniteAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace CategoryTheory.AbsolutelySimpleModuleCat

open CategoryTheory Limits

theorem isAbsolutelySimple_rat_self : IsAbsolutelySimple ℚ (ModuleCat.of ℚ ℚ) where
  toSimple := simple_iff_isSimpleModule.2 inferInstance
  surjective_algebraMap f := by
    refine ⟨f.hom 1, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    have hx : f.hom x = x • f.hom 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [hx, Algebra.algebraMap_eq_smul_one]
    change f.hom 1 * x = x * f.hom 1
    exact mul_comm _ _

theorem not_isFiniteAbelian_moduleCat_rat : ¬ IsFiniteAbelian ℚ (ModuleCat.{0} ℚ) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ (ℕ →₀ ℚ))
  have e : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (ℕ →₀ ℚ)) ≃ₗ[ℚ] (ℕ →₀ ℚ) :=
    (ModuleCat.homLinearEquiv (S := ℚ)).trans (LinearMap.ringLmapEquivSelf ℚ ℚ (ℕ →₀ ℚ))
  have : FiniteDimensional ℚ (ℕ →₀ ℚ) := LinearEquiv.finiteDimensional e
  have h2 := Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ)
  simp at h2

end CategoryTheory.AbsolutelySimpleModuleCat
