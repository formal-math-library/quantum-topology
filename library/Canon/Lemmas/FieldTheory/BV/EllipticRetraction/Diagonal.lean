/-
The linear bracket can smooth a coefficient whose image is smooth.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Globalise
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Triangular

/-!
# The diagonal part of the elliptic retraction

When the linear bracket has a transpose and local parametrices around every point, a coefficient
of an observable whose derivation has smooth first derivative becomes one with smooth first
derivative on subtracting a derivation.

## Main results

* `BVTheory.LInfinityTheory.exists_sub_opDerivationSmooth_mem_smoothPiece`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

namespace LInfinityTheory

variable (T : LInfinityTheory n M) {U : Opens M} {q : ℤ}

/-- **A coefficient with smooth image is smooth up to an image.** -/
theorem exists_sub_opDerivationSmooth_mem_smoothPiece
    (hQt : ∃ Q', IsTransposePair T.density (T.bracket 1).toFieldOp Q')
    (hpar : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∃ H, IsLocalParametrix T.density (T.bracket 1).toFieldOp U W H)
    {m : ℕ} {F : Functional T.bundle m} (hF : F ∈ observableTerms T.bundle m (U : Set M) q)
    (hQF : opDerivationSmooth (T.bracket 1).toFieldOp F ∈ T.smoothPiece U m (q + 1)) :
    ∃ P ∈ observableTerms T.bundle m (U : Set M) (q - 1),
      F - opDerivationSmooth (T.bracket 1).toFieldOp P ∈ T.smoothPiece U m q := by
  obtain _ | k := m
  · exact ⟨0, Submodule.zero_mem _, by simpa using hF, fun k hk => by omega⟩
  · have e : k + 1 = 1 + k := Nat.add_comm k 1
    revert F
    rw [e]
    intro F hF hQF
    obtain ⟨hQFo, hQFs⟩ := mem_smoothTerms_one_add.1 hQF
    obtain ⟨P, hP, h1, h2⟩ := exists_sub_opDerivationSmooth_isFirstDerivative
      T.isSmoothPositiveDensity T.isEllipticComplex.isFieldOperator
      T.isEllipticComplex.apply_apply hQt U.isOpen hpar hF hQFo hQFs
    exact ⟨P, hP, mem_smoothTerms_one_add.2 ⟨h1, h2⟩⟩

end LInfinityTheory

end BVTheory
