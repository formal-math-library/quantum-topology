/-
The isomorphism of Morton and Samuelson respects the gradings by `ℤ²`: proof.
-/
import Canon.Homfly.TorusSkein.Proofs
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.TorusGrading
import Canon.FurtherTheorems.MortonSamuelson.Statements

/-!
# The gradings by `ℤ²` of the two algebras of Morton and Samuelson: proof

## Main results

* `FurtherTheorems.MortonSamuelson.exists_algEquiv_and_map_gradedPiece_proved`: both algebras are
  graded, and the isomorphism respects the gradings.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open Homfly EllipticHall

/-- The isomorphism of Morton and Samuelson is graded by `ℤ²`.

Route: the isomorphism is `Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved`.  As in the
source it is enough to compare generators: `P_x` has the homology class `x`, and
`TorusGrading.map_gradedPiece_torus` gives the equality of the parts.  That the classes of links
grade the skein algebra, which the source takes as evident, is `TorusGrading.gradedMonoid_torus` and
`TorusGrading.isInternal_torus`, by the projections to the links of one class
`StatementNotions.TorusGrading.exists_projection`; the grading of the elliptic Hall algebra is carried
over by the isomorphism, `TorusGrading.isInternal_diagonal`. -/
theorem exists_algEquiv_and_map_gradedPiece_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    Nonempty (GradedAlgebra (TorusAlgebra.gradedPiece v s)) ∧
      Nonempty (GradedAlgebra (DiagonalAlgebra.gradedPiece s)) ∧
      (∃ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s, ∀ (x : ℤ × ℤ) (hx : x ≠ 0),
        (∃ P, TorusAlgebra.IsSlopePowerSum v s x P) ∧
          ∀ P, TorusAlgebra.IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) ∧
      ∀ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
        (∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s),
          TorusAlgebra.IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) →
        ∀ n : ℤ × ℤ, (TorusAlgebra.gradedPiece v s n).map Φ.toLinearMap =
          DiagonalAlgebra.gradedPiece s n := by
  have hmap := TorusGrading.map_gradedPiece_torus (v := v)
    fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨Φ, hΦ⟩ := (TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved s v hs hv).1
  have htorus := TorusGrading.isInternal_torus (v := v) (s := s)
  have hhall := TorusGrading.isInternal_diagonal Φ (hmap Φ fun x hx => (hΦ x hx).2)
  exact ⟨⟨{ TorusGrading.gradedMonoid_torus, htorus.chooseDecomposition with }⟩,
    ⟨{ TorusGrading.gradedMonoid_diagonal, hhall.chooseDecomposition with }⟩, ⟨Φ, hΦ⟩, hmap⟩

end FurtherTheorems.MortonSamuelson

end
