import Canon.AlgebraicTopology.Spectrum.Orthogonal.Examples

open OnePoint CoordinateFreeThomSpectrum
open scoped Matrix

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.Examples

/-- The relation of `M'O(ℝⁿ) = L(ℝⁿ, ℝⁿ ⊗ ℝ^∞)₊ ∧_{O(n)} Sⁿ`: `[φ, ∞] = *` and
`[φ ∘ A, w] = [φ, Aw]`. Schwede, Symmetric spectra, Example 1.17. -/
def thomRel (n : ℕ) (p q : Embedding n × OnePoint (Fin n → ℝ)) : Prop :=
  (p.2 = ∞ ∧ q.2 = ∞) ∨ ∃ v w : Fin n → ℝ, p.2 = v ∧ q.2 = w ∧
    ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ y, q.1.1 y = p.1.1 (A *ᵥ y)) ∧ v = A *ᵥ w

end HT.Witnesses.AlgebraicTopology.Spectrum.Orthogonal.Examples
