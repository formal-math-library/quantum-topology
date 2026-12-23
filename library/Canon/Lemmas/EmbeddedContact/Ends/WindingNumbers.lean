/-
Winding numbers of the eigenvectors of the operators of closed orbits.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.Ends.WindingOrder
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules

/-!
# Winding numbers of eigenvectors

The winding numbers of the eigenvectors of the operators of closed orbits grow with the eigenvalue
and give bounds for the Conley–Zehnder index.

## Main results

* `EmbeddedContact.Ends.HasWinding.two_mul_le`: the bound for negative eigenvalues.
* `EmbeddedContact.Ends.HasWinding.le_of_le`: comparison of eigenvectors.
-/

open Complex Manifold3

noncomputable section

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ} (hS : IsSymmetricLoop S) {e e' : loops} {μ μ' : ℝ} {k k' : ℤ}
include hS

theorem exists_hasWinding_eigenvector (he : e ≠ 0) (heμ : loopOperator hS e = μ • e) :
    ∃ k, HasWinding (e : ℝ → ℂ) 1 k :=
  exists_hasWinding (contDiff_loop e).continuous (eigenvector_ne_zero hS he heμ)
    (by simpa using periodic_loop e 0)

/-- The winding number of an eigenvector for a negative eigenvalue bounds the Conley–Zehnder
index. -/
theorem HasWinding.two_mul_le {Φ : ℝ → ℂ →L[ℝ] ℂ} (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) (he : e ≠ 0)
    (heμ : loopOperator hS e = μ • e) (hμ : μ < 0) (hk : HasWinding (e : ℝ → ℂ) 1 k) :
    2 * k ≤ conleyZehnderIndex Φ 1 := by
  obtain ⟨-, φ, hφ, hφe, h⟩ := hk
  exact (two_mul_le_conleyZehnderIndex hS h0 hΦ he heμ hφ hφe h).1 hμ

/-- Winding numbers grow with the eigenvalue. -/
theorem HasWinding.le_of_le (he : e ≠ 0) (he' : e' ≠ 0) (hμ : loopOperator hS e = μ • e)
    (hμ' : loopOperator hS e' = μ' • e') (hle : μ ≤ μ') (hk : HasWinding (e : ℝ → ℂ) 1 k)
    (hk' : HasWinding (e' : ℝ → ℂ) 1 k') : k ≤ k' := by
  obtain ⟨-, φ, hφ, hφe, h⟩ := hk
  obtain ⟨-, φ', hφ', hφe', h'⟩ := hk'
  have := winding_le_of_le hS he he' hμ hμ' hle hφ hφ' hφe hφe'
  rwa [h, h', Int.cast_le] at this

end EmbeddedContact.Ends
