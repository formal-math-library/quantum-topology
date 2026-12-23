/-
Group elements that act on a simple representation by a scalar, and the upper central series
of the group.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.TrivialAction
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# Scalar actions on simple representations

Over an algebraically closed field a group element whose action on a simple
finite-dimensional representation `X` commutes with the whole action acts by a scalar, by
Schur's lemma (`exists_ρ_eq_smul_id_of_simple`), and then it acts as the identity on
`X ⊗ Xᘁ` (`tensor_rightDual_ρ_eq_id_of_smul`, `tensor_rightDual_ρ_eq_id_of_commute`).

This applies to the elements of the term `Zₙ₊₁` of the upper central series of the group on a
simple representation on which `Zₙ` acts trivially
(`tensor_rightDual_ρ_eq_id_of_mem_upperCentralSeries_succ`).

This file supplies facts about representations for the tests
of the upper central series of a tensor category.
-/

open CategoryTheory MonoidalCategory Limits

open scoped commutatorElement

namespace CategoryTheory.RepSeries

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k] {G : Type} [Group G]

/-- A group element that acts on a finite-dimensional representation `X` by a scalar acts as
the identity on the tensor product of `X` with its right dual. -/
theorem tensor_rightDual_ρ_eq_id_of_smul (X : Action (FGModuleCat k) G) (g : G) (c : k)
    (hg : X.ρ g = c • 𝟙 X.V) : (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V := by
  have h1 : X.ρ g ≫ X.ρ g⁻¹ = 𝟙 X.V := by
    rw [← End.mul_def, ← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [hg, Linear.smul_comp, Category.id_comp] at h1
  rw [Action.tensor_ρ, Action.rightDual_ρ, hg]
  by_cases hc : c = 0
  · have h0 : 𝟙 X.V = 0 := by rw [← h1, hc, zero_smul]
    change (c • 𝟙 X.V) ⊗ₘ (X.ρ g⁻¹)ᘁ = 𝟙 (X.V ⊗ (X.V)ᘁ)
    rw [← id_tensorHom_id, h0, smul_zero, tensorHom_def, tensorHom_def,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.zero_comp]
  · have hinv : X.ρ g⁻¹ = c⁻¹ • 𝟙 X.V := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hinv, rightAdjointMate_smul_id]
    change (c • 𝟙 X.V) ⊗ₘ (c⁻¹ • 𝟙 (X.V)ᘁ) = 𝟙 (X.V ⊗ (X.V)ᘁ)
    rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- Schur's lemma: over an algebraically closed field, a group element whose action on a simple
finite-dimensional representation commutes with the action of every group element acts by a
scalar. -/
theorem exists_ρ_eq_smul_id_of_simple [IsAlgClosed k] (X : Action (FGModuleCat.{0} k) G)
    [Simple X] (g : G) (hcomm : ∀ h : G, X.ρ h ≫ X.ρ g = X.ρ g ≫ X.ρ h) :
    ∃ c : k, X.ρ g = c • 𝟙 X.V := by
  let φ : X ⟶ X := ⟨X.ρ g, hcomm⟩
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k φ
  exact ⟨c, (congrArg Action.Hom.hom hc).symm⟩

/-- Over an algebraically closed field, a group element whose action on a simple
finite-dimensional representation `X` commutes with the action of every group element acts as
the identity on `X ⊗ Xᘁ`. -/
theorem tensor_rightDual_ρ_eq_id_of_commute [IsAlgClosed k] (X : Action (FGModuleCat k) G)
    [Simple X] (g : G) (hcomm : ∀ h : G, X.ρ h ≫ X.ρ g = X.ρ g ≫ X.ρ h) :
    (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V := by
  obtain ⟨c, hc⟩ := exists_ρ_eq_smul_id_of_simple X g hcomm
  exact tensor_rightDual_ρ_eq_id_of_smul X g c hc

/-- Over an algebraically closed field, let `X` be a simple finite-dimensional representation
on which the term `Zₙ` of the upper central series of the group acts trivially. Then every
element of `Zₙ₊₁` acts as the identity on `X ⊗ Xᘁ`: its commutators with the group lie in
`Zₙ`, so its action on `X` commutes with the whole action. -/
theorem tensor_rightDual_ρ_eq_id_of_mem_upperCentralSeries_succ [IsAlgClosed k] {n : ℕ}
    (X : Action (FGModuleCat k) G) [Simple X]
    (hX : trivialOn (Subgroup.upperCentralSeries G n) X)
    {g : G} (hg : g ∈ Subgroup.upperCentralSeries G (n + 1)) :
    (X ⊗ Xᘁ).ρ g = 𝟙 (X ⊗ Xᘁ).V := by
  refine tensor_rightDual_ρ_eq_id_of_commute X g fun h => ?_
  have hc := hX _ (Subgroup.mem_upperCentralSeries_succ_iff.1 hg h)
  have hgh : g * h = ⁅g, h⁆ * (h * g) := by
    rw [commutatorElement_def]
    group
  rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, hgh, map_mul, hc]
  exact (Category.comp_id _).symm

end CategoryTheory.RepSeries
