import Canon.Geometry.Manifold.FlatConnection.Moduli
import Mathlib.Algebra.Group.Commutator

open scoped commutatorElement

namespace FlatConnection.FurtherChecks3

variable {G : Type*} [Group G]

/-- The surface relator evaluated at `ρ` is the ordered product of commutators
`⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆` over `List.finRange g`, with `aᵢ = ρ (i, 0)`, `bᵢ = ρ (i, 1)`
and Mathlib's `⁅a, b⁆ = a b a⁻¹ b⁻¹`.
Catalogue: qt-con-moduli-space-of-flat-connections. -/
theorem lift_mk_surfaceWord {g : ℕ} (ρ : Fin g × Fin 2 → G) :
    FreeGroup.lift ρ (FreeGroup.mk (surfaceWord g)) =
      ((List.finRange g).map fun i => ⁅ρ (i,0), ρ (i,1)⁆).prod := by
  rw [FreeGroup.lift_mk, surfaceWord]
  generalize List.finRange g = L
  induction L with
  | nil => rfl
  | cons i L ih => simp [List.flatMap_cons, ih, mul_assoc, commutatorElement_def]

end FlatConnection.FurtherChecks3
