/-
The hat homology of a code glued from codes of nice diagrams.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Shape

/-!
# Gluing nice codes

For two loop codes whose β-arcs stay on their circles the structures have the nice shape, so the
hat homology of the glued code is the glued complex of the first structure with any structure
homotopy equivalent to the second.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.finrank_hatHomology_eq_glue`: the homology.
-/

namespace BorderedFloer.CodeGluing

open HeegaardFloer CurveTwist CurvePairing

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {K : Type*} [Fintype K] [DecidableEq K] {Y : TypeD K}
  {N : TypeD (BorderedGenerators p₁ low₁ up₁)} {X : TypeD (BorderedGenerators p₂ low₂ up₂)}

/-- **The hat homology of a code glued from nice codes, up to homotopy in the second piece.** -/
theorem IsGluedCode.finrank_hatHomology_eq_glue
    (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
    (hup₁ : ∀ d, ¬IsAlphaEnd p₁ d → up₁ (edge₁ d).1 = up₁ d.1)
    (hN : N.δ = typeDMatrix p₁ edge₁ low₁ up₁ P₁) (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
    (hNi : ∀ x, N.idem x = generatorIdem low₁ x.1) (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1)
    (hY : X.IsHomotopyEquivalent Y) :
    Module.finrank (ZMod 2) (hatHomology edge circ P) =
      Module.finrank (ZMod 2) (CurvePairing.homology (glueDiff N Y)) := by
  have hnice : IsNice N := isNice_of_isLoopCode h₁ hup₁ hN
  rw [H.finrank_hatHomology_eq h₁ h₂ hN hX hnice (by rw [hX]; exact block_02_eq_zero h₂)
      (by rw [hX]; exact block_13_eq_zero h₂) hNi hXi,
    finrank_glueHomology_congr_right hnice hY]

end BorderedFloer.CodeGluing
