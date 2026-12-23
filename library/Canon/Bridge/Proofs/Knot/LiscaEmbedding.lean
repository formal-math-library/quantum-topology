/-
The strings of slice two-bridge knots embed.
-/
import Canon.Bridge.Proofs.Knot.LiscaAssembly
import Canon.Bridge.Proofs.Knot.LiscaChessboard
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Definiteness
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Proofs.Definite.Main

/-!
# The strings of slice two-bridge knots embed

A chain with weights at least two and the value of a two-bridge knot is the Gordon–Litherland
matrix, up to sign, of a spanning surface of the knot up to direction, and it is positive
definite; so for a slice knot it embeds.

## Main results

* `Knot.SliceRibbon.Lisca.embeds_of_isSlice`
-/

open Metric
open scoped Manifold

namespace Knot.SliceRibbon.Lisca

/-- **Slice two-bridge knots have embedded strings**, if negative definite intersection forms are
diagonal. -/
theorem embeds_of_isSlice (hDiag : Definite.DiagonalForms)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {p : ℕ} {m : ℤ} (hp : 1 < p)
    (hL : IsSlice L.toSphere) (hK : L.toPeriodOneKnot.1.IsTwoBridgeOfType p m) (a : List ℤ)
    (ha : ∀ x ∈ a, 2 ≤ x) (h1 : (ncfPair a).1 = p)
    (h2 : (ncfPair a).2 ≡ m [ZMOD p] ∨ (ncfPair a).2 ≡ -m [ZMOD p]) : Embeds a := by
  obtain ⟨L', F, hLL', hF, hconn, G, v, ε, hG, hmat⟩ :=
    exists_spanningSurface_chainGram hp hK a h1 h2
  exact Definite.exists_mul_transpose_eq_of_isSlice hDiag
    (hL.toSphere_of_unorientedEquivalent hLL') (Link.IsotopicB.refl _) hF hconn hG v
    (chainGram_isSymm a) (fun u hu => chainGram_pos ha hu)
    ((Int.units_eq_one_or ε).imp (fun h => by simp [h]) fun h => by simp [h]) hmat

end Knot.SliceRibbon.Lisca
