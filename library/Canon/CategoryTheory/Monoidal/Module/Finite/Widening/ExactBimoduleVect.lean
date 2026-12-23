import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective

universe u

namespace CategoryTheory.FiniteModuleWideningExact

open MonoidalCategory

variable (k : Type u) [Field k]

theorem nonempty_bimoduleAction_moduleCat :
    Nonempty (BimoduleAction (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)) :=
  ⟨{ middleAssoc := fun c m d => α_ c m d
     middleAssoc_naturality_left := fun f m d => by simp
     middleAssoc_naturality_mid := fun c m _ g d => by simp
     middleAssoc_naturality_right := fun c m _ _ h => by simp
     pentagon_left := fun a a' m b => by simp
     pentagon_right := fun a m b b' => by simp
     triangle_left := fun m b => by simp
     triangle_right := fun a m => by simp }⟩

theorem isExactBimoduleCategory_moduleCat
    [BimoduleAction (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)] :
    IsExactBimoduleCategory (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k) :=
  fun _ _ _ _ _ => ModuleCat.projective_of_free (Module.Free.chooseBasis k _)

theorem not_isFiniteAbelian_moduleCat : ¬ IsFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
    (ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))
  have : FiniteDimensional k (ℕ →₀ k) := LinearEquiv.finiteDimensional e
  have h2 := Module.rank_lt_aleph0 k (ℕ →₀ k)
  simp at h2

end CategoryTheory.FiniteModuleWideningExact
