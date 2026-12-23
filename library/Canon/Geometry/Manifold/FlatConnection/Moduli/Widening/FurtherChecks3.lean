import Canon.Geometry.Manifold.FlatConnection.Moduli

namespace FlatConnection.FurtherChecks3

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The surface relator evaluated at `ρ` is the ordered product of Mathlib's commutators
`⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆` over `List.finRange g`, with `aᵢ = ρ (i, 0)`, `bᵢ = ρ (i, 1)`
and `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`.
See more: teleman-five-lectures-tft, equation (1.13), §1.12.
Catalogue: qt-con-moduli-space-of-flat-connections. -/
theorem lift_surfaceWord_commutator {g : ℕ} (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅ρ (i,0), ρ (i,1)⁆).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  induction List.finRange g with
  | nil => rfl
  | cons i l ih => simp [ih, commutatorElement_def, mul_assoc]

end FlatConnection.FurtherChecks3
