import Canon.CategoryTheory.Monoidal.Module.Finite
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

universe u

namespace CategoryTheory.FiniteModuleWideningFunctor

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable (k : Type u) [Field k]

theorem exists_leftModuleFunctor_tensorRight (V : ModuleCat.{u} k) :
    ∃ F : LeftModuleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k),
      F.functor = tensorRight V :=
  ⟨{ functor := tensorRight V
     leftLinear :=
      { μₗ := fun c m => (α_ c m V).inv
        δₗ := fun c m => (α_ c m V).hom
        μₗ_naturality_left := by intros; simp
        μₗ_naturality_right := by intros; simp
        μₗ_associativity := by intros; simp
        μₗ_unitality := by intros; simp
        δₗ_naturality_left := by intros; simp
        δₗ_naturality_right := by intros; simp
        δₗ_associativity := by intros; simp
        δₗ_unitality_inv := by intros; simp
        μₗ_comp_δₗ := by intros; simp
        δₗ_comp_μₗ := by intros; simp }
     isRightExactLinear := ⟨inferInstance, inferInstance,
       preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight V)⟩ }, rfl⟩

theorem exists_rightModuleFunctor_tensorLeft (V : ModuleCat.{u} k) :
    ∃ F : RightModuleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k),
      F.functor = tensorLeft V :=
  ⟨{ functor := tensorLeft V
     rightLinear :=
      { μᵣ := fun m c => (α_ V m c).hom
        δᵣ := fun m c => (α_ V m c).inv
        μᵣ_naturality_right := by intros; simp
        μᵣ_naturality_left := by intros; simp
        μᵣ_associativity := by intros; simp
        μᵣ_unitality := by intros; simp
        δᵣ_naturality_right := by intros; simp
        δᵣ_naturality_left := by intros; simp
        δᵣ_associativity := by intros; simp
        δᵣ_unitality_inv := by intros; simp
        μᵣ_comp_δᵣ := by intros; simp
        δᵣ_comp_μᵣ := by intros; simp }
     isRightExactLinear := ⟨inferInstance, inferInstance,
       (inferInstance : PreservesFiniteColimits (tensorLeft V))⟩ }, rfl⟩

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

theorem exists_bimoduleFunctor_id
    [BimoduleAction (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)] :
    ∃ F : BimoduleFunctor k (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)
        (ModuleCat.{u} k),
      F.functor = 𝟭 (ModuleCat.{u} k) :=
  ⟨{ functor := 𝟭 (ModuleCat.{u} k)
     isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩
     μ_middleAssoc := fun c m d => by
       change (𝟙 _ ⊵ᵣ d) ≫ 𝟙 _ ≫ _ = _ ≫ (c ⊴ₗ 𝟙 _) ≫ 𝟙 _
       simp }, rfl⟩

theorem not_isFiniteAbelian_moduleCat : ¬ IsFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have e : (ModuleCat.of k k ⟶ ModuleCat.of k (ℕ →₀ k)) ≃ₗ[k] (ℕ →₀ k) :=
    (ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k))
  have : FiniteDimensional k (ℕ →₀ k) := LinearEquiv.finiteDimensional e
  have h2 := Module.rank_lt_aleph0 k (ℕ →₀ k)
  simp at h2

end CategoryTheory.FiniteModuleWideningFunctor
