import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.RowCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.FibrantEnds.ShapeCells

/-!
# Cells of algebras in the rows of a bicategory

Source and target of the cells of every dimension in the space of composite algebras in the rows of
a bicategory form a Kan fibration.

## Main results

* `ComparisonTheorems.TCPresentation.hasCellLifts_rows`
-/

universe w v u

open CategoryTheory Simplicial InfinityCat HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

variable {B : Type u} [Bicategory.{w, v} B] {n : ℕ}
  {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{max u v w} (n + 1 + 1)} {ι : Y ⟶ rowsAmbient (rows B) n}

/-- Cells of algebras in the rows of a bicategory extend from horns to simplices with given source
and target. -/
theorem hasCellLifts_rows (h : KeepsAlgebras π n (1 : ℕ))
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι) :
    HasCellLifts (Y.obj (1 : ℕ)) := by
  intro K t hK
  induction t using Fin.lastCases with
  | last => exact hasCellLiftsAt_row hπ hι fun i => hK i (Fin.le_last i)
  | cast t =>
    induction t using Fin.lastCases with
    | last => exact hasCellLiftsAt_chain hπ hι (hK _ le_rfl)
    | cast t => exact hasCellLiftsAt_shape h hπ hι (hK _ le_rfl)

end ComparisonTheorems.TCPresentation
