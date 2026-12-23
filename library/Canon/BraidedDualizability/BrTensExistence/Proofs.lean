import Canon.BraidedDualizability.BrTensExistence.Statements
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.BrTens

/-!
# BrTens exists: the proof

The Morita 4-category of algebras with two compatible multiplications in the 2-category of
presentable categories exists and is presented as `BrTens`.

* `BraidedDualizability.exists_brTens_proved`: the result.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability

/-- The Morita 4-category of braided tensor categories exists as a symmetric monoidal complete
4-fold Segal space.

Route: the source cites two general constructions and describes the cells that they give for the
symmetric monoidal 2-category `Pr`: Haugseng's Morita category of algebras and its extension by
Johnson-Freyd and Scheimbauer. So does the proof, which needs no citation. `exists_isMoritaRows`
completes the Segal spaces of composable algebras. `exists_labelsGrids` finds the cells of the
source in them: braided tensor categories, central algebras and centered bimodule categories form
Morita grids, a grid is read as an algebra with two multiplications, and every such algebra is
equivalent to a grid. Grids are composed by relative products and multiplied by the product of
Deligne and Kelly. This product exists, Proposition 2.9, which the source takes from Franco and
Kelly, by `Canon.exists_isDeligneKellyProduct`. A relative product is the colimit of its bar
construction, which exists as small diagrams have bicolimits (`exists_isBicolimit_detects`). So the
completion is presented as `BrTens` (`exists_brTensPresentation`). -/
theorem exists_brTens_proved (k : Type u) [Field k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) :=
  let ⟨A, ⟨P⟩⟩ := exists_brTensPresentation k
  ⟨A, P.monoidal, ⟨P⟩⟩

end BraidedDualizability
