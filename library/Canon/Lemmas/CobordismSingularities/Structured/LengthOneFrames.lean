import Canon.Lemmas.CobordismSingularities.Structured.ForgetSmoothing
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.FurtherNotions.BoundaryLoopTheories.CarriedAction

/-!
# Maps out of the smoothed frames of data of length one

For data of length one the smoothed frames form a Kan complex, as the frames do, and forgetting the
smoothing has an inverse up to homotopy.  So families over the smoothed frames are up to homotopy
families over the frames.

## Main results

* `StructuredSingularityDatum.kanComplex_smoothFrames_lengthOne`
* `StructuredSingularityDatum.precomp_bijective_forgetSmoothing_lengthOne`
-/

open CategoryTheory MonoidalCategory HigherCat HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CobordismSingularities.StructuredSingularityDatum

variable {n : ℕ} (X : StructuredSingularityDatum n 1)

/-- In length one the smoothed frames form a Kan complex. -/
theorem kanComplex_smoothFrames_lengthOne : SSet.KanComplex X.smoothFrames := by
  have : Fibration X.forgetSmoothing := (SSet.modelCategoryQuillen.fibration_iff _).2
    fun _ _ i hi => X.rlp_forgetSmoothing_lengthOne i
      (SSet.modelCategoryQuillen.J_le_monomorphisms i hi)
  have : SSet.KanComplex X.singularFrames := extSing.kanComplex _
  exact isFibrant_of_fibration X.forgetSmoothing

/-- In length one maps out of the smoothed frames, and out of a product with them, are up to
homotopy those out of the frames and out of the product with these. -/
theorem precomp_bijective_forgetSmoothing_lengthOne (W : SSet.{0}) :
    Function.Bijective (HomotopyClass.precomp X.forgetSmoothing W) ∧
      ∀ P : SSet.{0}, Function.Bijective (HomotopyClass.precomp (P ◁ X.forgetSmoothing) W) := by
  have := X.kanComplex_smoothFrames_lengthOne
  have : SSet.KanComplex X.singularFrames := extSing.kanComplex _
  obtain ⟨g, h₁, h₂⟩ := X.isWeakEquivalence_forgetSmoothing_lengthOne.exists_homotopyInverse
  refine ⟨HomotopyClass.precomp_bijective_of_homotopyInverse _ g h₁ h₂ W, fun P =>
    HomotopyClass.precomp_bijective_of_homotopyInverse _ (P ◁ g) ?_ ?_ W⟩
  · simpa using FurtherNotions.BoundaryLoopTheories.mk_tensorHom_congr (𝟙 P) h₁
  · simpa using FurtherNotions.BoundaryLoopTheories.mk_tensorHom_congr (𝟙 P) h₂

end CobordismSingularities.StructuredSingularityDatum
