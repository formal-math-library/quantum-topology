import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.BrFusExistence.Statements
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.OverBrTens
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.TopFusion
import Canon.PrTensor.Presentation.Proofs.Model4.Small.SmallPresentation

/-!
# BrFus exists: the proof

The cells of `BrFus` are cut out of the strings of Morita grids, completed, and replaced by a
model in the universe of the field.

* `BraidedDualizability.exists_brFus_proved`: the result.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor BrTensModel

universe u

/-- In characteristic zero `BrFus` exists as a symmetric monoidal complete 4-fold Segal space in
the universe of the field.

Route: the source's existence part of Theorem 1.10 is its Definition-Proposition 4.8, which takes
closure of fusion and of finite semisimple categories from Douglas, Schommer-Pries and Snyder and
from Etingof, Nikshych and Ostrik; here `Closure.exists_isBrFus`. Departure: closure is proved on
ind-completions. The 4-category around it is that of `BrTens`, built here from grids of planes
instead of by the constructions of Haugseng and of Johnson-Freyd and Scheimbauer that the source
cites; its fusion strings keep the Segal conditions and boundary lifts (`isGridLocal_fusion`) and
their cells are those of `BrFus` (`isCutBy_topLabels`). Their completion is presented as a part of
that of all strings (`CellData4.exists_carriesComposites`), which is the Morita category of algebras
with two multiplications (`isMoritaPr_of_isCompletion`). Departure: to reach the universe of the
field the classes of cells are shown small (`Small.hasSmallClasses_of_isBrFus`), a small model is
chosen (`Small.exists_smallGammaModel`) and the presentation is carried to it
(`Small.exists_small_presentation`). -/
theorem exists_brFus_proved (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
        IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) := by
  obtain ⟨S, hS⟩ := Closure.exists_isBrFus k
  obtain ⟨_, _, _, P, _⟩ := CellData4.exists_carriesComposites
    (G := (moritaGridCondition k).stringDiagram) (topCellData k) (isCutBy_topLabels hS)
    isGridLocal_fusion moritaGridCondition.isSegalGrid (moritaGridCondition.hasBoundaryLifts k)
    (isMoritaPr_of_isCompletion (k := k))
  exact ⟨S, hS, Small.exists_small_presentation hS P⟩

end BraidedDualizability
