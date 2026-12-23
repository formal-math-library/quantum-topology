import Canon.Knot.LevineTristram.Proofs.SlabSignature
import Canon.Knot.LevineTristram.Statements
import Canon.Lemmas.Knot.ConcordanceOffPoint
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.LevineTristram.ConcordanceCobordism
import Canon.Lemmas.LevineTristram.SlabLevelExists
import Canon.Lemmas.LevineTristram.SliceCobordism

/-!
# The proof of `Knot.levineTristram_concordance_invariance_proved`

## Main results

* `Knot.levineTristram_concordance_invariance_proved`
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace Knot

/-- Proof of `levineTristram_concordance_invariance`.

Route: any two Seifert matrices of a knot are S-equivalent
(`Knot.sEquivalent_of_isSphereSeifertMatrix_proved`), and a congruence for each move gives the
first two parts (`Knot.levineTristram_well_defined`).  A concordance avoids a point of the sphere
(`Knot.Concordant.exists_concordant_toSphere`), so gives a surface of genus zero in the slab
(`Knot.Concordant.nonempty_slabSurface`); a level of its complement
(`Knot.SlabSurface.exists_slabLevel`) bounds the difference of the signatures
(`Knot.abs_hermitianSignature_sub_le_of_slabLevel`).
Departure: this three-dimensional level takes the place of the source's algebraic concordance
of the Seifert forms and of branched covers of the four-ball. -/
theorem levineTristram_concordance_invariance_proved :
    (∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
        IsSphereSeifertMatrix K V → IsSphereSeifertMatrix K W →
        ∃ (e : ℤˣ) (k : ℤ), Matrix.seifertAlexander W =
          LaurentPolynomial.C (e : ℤ) * LaurentPolynomial.T k * Matrix.seifertAlexander V) ∧
    ∀ ω : Circle, ω ≠ 1 →
      (∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V ∧
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
            (Matrix.seifertAlexander V) ≠ 0) →
        (∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSphereSeifertMatrix K V →
          (Matrix.levineTristramForm (ω : ℂ) V).det ≠ 0) ∧
        ∀ (r s : ℕ) (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
          IsSphereSeifertMatrix K V → IsSphereSeifertMatrix K W →
          (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature =
            (Matrix.levineTristramForm (ω : ℂ) W).hermitianSignature) ∧
      ∀ (K J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
        Concordant K J → IsSphereSeifertMatrix K V → IsSphereSeifertMatrix J W →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
          (Matrix.seifertAlexander V) ≠ 0 →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (Circle.toUnits ω)
          (Matrix.seifertAlexander W) ≠ 0 →
        (Matrix.levineTristramForm (ω : ℂ) V).hermitianSignature =
          (Matrix.levineTristramForm (ω : ℂ) W).hermitianSignature := by
  refine ⟨fun K r s V W hV hW => exists_unit_seifertAlexander_eq hV hW, fun ω hω =>
    ⟨fun K hK => levineTristram_well_defined hω hK, fun K J r s V W hc hV hW hnV hnW => ?_⟩⟩
  obtain ⟨k, j, hk, hj, hkj⟩ := hc.exists_concordant_toSphere
  obtain ⟨T⟩ := hkj.nonempty_slabSurface
  obtain ⟨F₀, F₁, ν₀, ν₁, s₀, s₁, g₀, g₁, N, h₀, h₁, hg₀, hg₁, hs₀, hs₁, hN, ⟨Λ⟩⟩ :=
    T.exists_slabLevel
  have h := abs_hermitianSignature_sub_le_of_slabLevel (g := 0) h₀ h₁ hg₀ hg₁ hs₀ hs₁ hN Λ hk hj
    hV hW hω hnV hnW
  rw [abs_le] at h
  omega

end Knot
