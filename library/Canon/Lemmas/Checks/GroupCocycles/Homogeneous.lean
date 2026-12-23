import Canon.GroupCohomology.Cocycle
import Mathlib.Algebra.BigOperators.Fin

/-!
# Group cocycles are the homogeneous cocycles of the standard resolution

The cohomology of a group `G` with coefficients in a `G`-module `M` is computed by the homogeneous
cochains: the functions `φ` of `n + 1` elements of `G` with `φ (h g₀, …, h gₙ) = h φ (g₀, …, gₙ)`.
The boundary of `φ` is the alternating product of the values with one argument left out. The
library's cocycles are functions of `n` elements, and their coboundary multiplies adjacent
arguments. This file proves that the two agree under
`ω (g₁, …, gₙ) = φ (1, g₁, g₁ g₂, …, g₁ ⋯ gₙ)`.

* `existsUnique_isHomogeneous`: each function of `n` elements comes from one homogeneous cochain.
* `prod_eq_mulCoboundaryOf`: the boundary of `φ` corresponds to the coboundary of `ω`.
* `isMulCocycleOf_iff`: `ω` is a cocycle exactly when the boundary of `φ` is trivial.
-/

open groupCohomology

namespace Checks.GroupCocycles

variable {G M : Type*} [Group G] [CommGroup M] {ρ : G →* MulAut M} {n : ℕ}

/-- The homogeneous cochains: `φ (h g₀, …, h gₙ) = h φ (g₀, …, gₙ)`. -/
def IsHomogeneous (ρ : G →* MulAut M) (φ : (Fin (n + 1) → G) → M) : Prop :=
  ∀ h g, φ (h • g) = ρ h (φ g)

/-- A function `ω` of `n` elements comes from exactly one homogeneous cochain. -/
theorem existsUnique_isHomogeneous (ρ : G →* MulAut M) (ω : (Fin n → G) → M) :
    ∃! φ : (Fin (n + 1) → G) → M, IsHomogeneous ρ φ ∧ ∀ g, φ (Fin.partialProd g) = ω g := by
  refine ⟨fun g => ρ (g 0) (ω fun i => (g i.castSucc)⁻¹ * g i.succ), ⟨fun h g => ?_, fun g => ?_⟩,
    fun φ hφ => funext fun g => ?_⟩
  · simp [mul_assoc]
  · simp [Fin.partialProd_right_inv]
  · rw [← hφ.2, ← hφ.1, Fin.partialProd_left_inv]

/-- **The boundary of a homogeneous cochain**, at `(1, g₁, g₁ g₂, …)`, is the coboundary. -/
theorem prod_eq_mulCoboundaryOf {φ : (Fin (n + 1) → G) → M} (hφ : IsHomogeneous ρ φ)
    (g : Fin (n + 1) → G) :
    ∏ i : Fin (n + 2), φ (Fin.partialProd g ∘ i.succAbove) ^ ((-1 : ℤ) ^ (i : ℕ)) =
      mulCoboundaryOf ρ (fun f => φ (Fin.partialProd f)) g := by
  have h0 : Fin.partialProd g ∘ Fin.succAbove 0 = g 0 • Fin.partialProd fun i => g i.succ :=
    funext fun j => Fin.partialProd_succ' g j
  rw [Fin.prod_univ_succ, mulCoboundaryOf, h0, hφ]
  simp [Fin.partialProd_contractNth]

/-- **The cocycles are the homogeneous cocycles**: `ω` is a cocycle exactly when the alternating
product of the values of its homogeneous cochain `φ` with one argument left out is trivial. -/
theorem isMulCocycleOf_iff {φ : (Fin (n + 1) → G) → M} (hφ : IsHomogeneous ρ φ) :
    IsMulCocycleOf ρ (fun f => φ (Fin.partialProd f)) ↔
      ∀ g : Fin (n + 2) → G,
        ∏ i : Fin (n + 2), φ (g ∘ i.succAbove) ^ ((-1 : ℤ) ^ (i : ℕ)) = 1 := by
  constructor
  · intro h g
    let f : Fin (n + 1) → G := fun i => (g i.castSucc)⁻¹ * g i.succ
    have h' := congrArg (ρ (g 0)) ((prod_eq_mulCoboundaryOf hφ f).trans (h f))
    rw [map_one, map_prod] at h'
    refine (Finset.prod_congr rfl fun i _ => ?_).trans h'
    rw [map_zpow, ← hφ]
    exact congrArg (fun x => φ (x ∘ i.succAbove) ^ ((-1 : ℤ) ^ (i : ℕ)))
      (Fin.partialProd_left_inv g).symm
  · exact fun h g => (prod_eq_mulCoboundaryOf hφ g).symm.trans (h _)

end Checks.GroupCocycles
