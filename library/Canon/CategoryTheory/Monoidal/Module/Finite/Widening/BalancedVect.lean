import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

universe u

namespace CategoryTheory.FiniteModuleWideningBalanced

open Limits MonoidalCategory

variable (k : Type u) [Field k]

theorem not_isFiniteAbelian_moduleCat : ¬ IsFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
    (ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))
  have : FiniteDimensional k (ℕ →₀ k) := LinearEquiv.finiteDimensional e
  have h2 := Module.rank_lt_aleph0 k (ℕ →₀ k)
  simp at h2

end CategoryTheory.FiniteModuleWideningBalanced
