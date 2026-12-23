/-
Well-definedness of the Witten–Reshetikhin–Turaev `SU(n)` invariants: proof.
-/
import Canon.Export.Invariant.ExistsUniqueWittenSUValue.Statements
import Canon.Bridge.Proofs.Export.Invariant.LevelValue
import Canon.Lemmas.Tilting.LowRank.CartanData

/-!
# Existence and uniqueness of the `SU(n)` invariant: proof
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Exactly one number is a value of the `SU(n)` invariant of a closed connected oriented
3-manifold at a level.

Route: existence is the presentation of a manifold by surgery on a braid closure. Uniqueness is
the invariance under Kirby moves of the surgery formula of a level,
`Export.formula_eq_of_isClosureSurgery`. -/
theorem existsUnique_isWittenSUValue_proved (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    ∃! z : ℂ, IsWittenSUValue n k M.carrier M.orientation z := by
  have hC := QuantumGroup.CartanDatum.isSimple_typeA (n := n - 1) (by omega)
  obtain ⟨N, ρ, col, w₀, m, w, hmod, hw⟩ :=
    exists_isModule_isClosureSurgery hC k M.orientation
  refine ⟨_, ⟨hn, N, ρ, col, w₀, m, w, hmod, hw, rfl⟩, ?_⟩
  rintro y ⟨-, N', ρ', col', w₀', m', w', hmod', hw', rfl⟩
  exact formula_eq_of_isClosureSurgery hC hmod' hmod hw' hw

end Export

end
