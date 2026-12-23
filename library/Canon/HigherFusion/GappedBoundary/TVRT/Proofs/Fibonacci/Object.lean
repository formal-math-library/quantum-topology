/-
The Fibonacci category as an invertible object of `BrFus`.
-/
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Existence
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Invertible
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.FibonacciCoend

/-!
# The Fibonacci category in `BrFus`

* `FurtherProofs.TVRT.exists_fibonacci_obj`: in every model of `BrFus` some invertible object is
  the ind-completion of a braided fusion category with the Fibonacci fusion rules.
-/

open CategoryTheory MonoidalCategory HigherCat PrTensor TensorCat FSymbol.Fibonacci

namespace FurtherProofs.TVRT

/-- In every model of `BrFus` some invertible object is the ind-completion of a braided fusion
category with the Fibonacci fusion rules. -/
theorem exists_fibonacci_obj {S : SubBrTens ℂ} (hS : S.IsBrFus)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4} (P : BrTensPresentation S D) :
    ∃ (W : S.Obj) (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A)
      (_ : MonoidalCategory A) (_ : BraidedCategory A) (_ : IsFusion ℂ A) (I : A ⥤ W.1.carrier)
      (_ : I.Monoidal) (L : Fin 2 → A), IsIndCompletion I ∧
        RealisesFusionRules ℂ FusionRules.fibonacci L ∧ IsInvertibleObj D (P.obj W) := by
  have := Fib.isFusion complexDatum
  obtain ⟨X, I, _, _, _, hI⟩ :=
    BraidedDualizability.Invertible.exists_indCompletion ℂ (Fib complexDatum)
  obtain ⟨hX, h⟩ := WittPowers.exists_isInvertibleObj hS P
    StatementNotions.Fibonacci.hasTrivialMugerCenter X I hI
  exact ⟨⟨X, hX⟩, Fib complexDatum, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, I, inferInstance, Fib.obj complexDatum, hI,
    Fib.hasFusionRules complexDatum, h⟩

end FurtherProofs.TVRT
