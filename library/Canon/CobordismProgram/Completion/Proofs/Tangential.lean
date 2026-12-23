import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.Completion.Proofs.Existence
import Canon.CobordismProgram.BaseChange.Proofs.TangentialBaseChange
import Canon.HigherCat.GammaComplete

/-!
# Completions of bordisms with a tangential structure

The bundle `θ^*γ_d` carries the continuous dot product of `ℝ^∞`, so over every base the bordisms
with a `θ`-structure have completions, and these are symmetric monoidal.

## Main results

* `CobordismProgram.exists_isCompletionOfGamma_tangential`
* `CobordismProgram.isSymmetricMonoidalComplete_of_isCompletionOfGamma_tangential`
-/

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma)

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The bordisms with a `θ`-structure have a completion. -/
theorem exists_isCompletionOfGamma_tangential :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d)
      (k : PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⟶ B),
      IsCompletionOfGamma k := by
  obtain ⟨P, B, j, i, hj, hi⟩ :=
    CobordismLurie.Completion.exists_isCompletion_pBordStrGamma (n := d) (E := TangentialFibre θ)
  exact ⟨B, j ≫ i, P, j, i, rfl, hj, hi⟩

/-- Every completion of the bordisms with a `θ`-structure is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_of_isCompletionOfGamma_tangential
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    {k : PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d ⟶ B}
    (hk : IsCompletionOfGamma k) : IsSymmetricMonoidalComplete B := by
  obtain ⟨P, j, i, -, hj, hi⟩ := hk
  exact CobordismLurie.Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma
    j i hj hi

end CobordismProgram
