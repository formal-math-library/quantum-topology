/-
Proofs of the two theorems on Levine-Tristram signatures.
-/
import Canon.Knot.LevineTristram.Proofs.SlabSignature
import Canon.Knot.LevineTristram.Statements
import Canon.Lemmas.Knot.ConcordanceOffPoint
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.LevineTristram.ConcordanceCobordism
import Canon.Lemmas.LevineTristram.SlabLevelExists
import Canon.Lemmas.LevineTristram.SliceCobordism
import Canon.Knot.LevineTristram.Proofs.Concordance

/-!
# Concordance invariance and the four-ball genus bound

Any two Seifert matrices of a knot are S-equivalent.  Concordant knots bound a surface of genus
zero in the slab, and a knot with a slice surface of genus `g` is the upper end of one of genus
`g`; a regular level of a circle map on the complement of the surface joins Seifert surfaces of
the two ends and bounds the difference of the signatures by twice the genus.

## Main results

* `Knot.levineTristram_concordance_invariance_proved`.
* `Knot.abs_levineTristram_signature_le_two_mul_sliceGenus_proved`.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Knot

/-- Proof of `abs_levineTristram_signature_le_two_mul_sliceGenus`.

Route: every knot has a slice surface (`Knot.exists_isSliceSurface`); one of least genus becomes
a surface in the slab with an empty bottom (`Knot.IsSliceSurface.exists_slabSurface`), with a level
of its complement that is bounded by a Seifert surface alone
(`Knot.SlabSurface.exists_slabLevel_bottom_empty`). Half of the homology of the boundary dies in the
level (`AlgebraicTopology.End.exists_loops_subspace`), the Seifert form vanishes on what dies
(`Knot.SlabLevel.sum_mul_eq_zero`), and this bounds the signature
(`Knot.abs_hermitianSignature_le_of_slabLevel`), which is the same for all Seifert matrices
(`Knot.levineTristram_well_defined`).
Departure: this three-dimensional level takes the place of branched covers of the four-ball. -/
theorem abs_levineTristram_signature_le_two_mul_sliceGenus_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {r : ℕ}
    (V : Matrix (Fin r) (Fin r) ℤ) (hV : IsSphereSeifertMatrix K V) (ω : Circle) (hω : ω ≠ 1)
    (hΔ : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
      (Matrix.seifertAlexander V) ≠ 0) :
    |(Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature| ≤ 2 * (sliceGenus K : ℤ) := by
  have hne : {g | ∃ S, IsSliceSurface K S g}.Nonempty := by
    obtain ⟨S, g, hS⟩ := exists_isSliceSurface K
    exact ⟨g, S, hS⟩
  obtain ⟨S, hS⟩ := Nat.sInf_mem hne
  obtain ⟨k, L₀, hk, ⟨T⟩⟩ := hS.exists_slabSurface
  obtain ⟨F₁, ν₁, s₁, g₁, N, h₁, hg₁, hs₁, hN, ⟨Λ⟩⟩ := T.exists_slabLevel_bottom_empty
  exact abs_hermitianSignature_le_of_slabLevel h₁ hg₁ hs₁ hN Λ hk hV hω hΔ

end Knot
