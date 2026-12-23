import Canon.Lemmas.FiniteTypeFoundations.Associator.DegreeOne
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TKernel
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OpenSeriesGaussian
import Canon.Kontsevich.Combinatorial.Associator

/-!
# The clasp is Gaussian

For a group-like associator the series `χ⁻¹ Z(T₁^ν)` is Gaussian with the linking matrix of the
two arcs of the clasp: its coproduct is its square, and in degree one it has minus their chord.

## Main results

* `FiniteTypeFoundations.TKernel.isGaussianAlong_claspSeries`.
-/

noncomputable section

namespace FiniteTypeFoundations.TKernel

open StrandChord Jacobi

/-- **The series of the clasp is Gaussian with the matrix of linking numbers.** -/
theorem isGaussianAlong_claspSeries {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    (hA : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) :
    IsGaussianAlong claspMatrix (claspSeries Φ) := by
  refine isGaussianAlong_openSeries
    (QTangleDecomposition.isComulSquare_withNu hG.component_zero hG.comul_component
      QTangleDecomposition.tangleT _) (by ext a b; fin_cases a <;> fin_cases b <;> rfl) fun a b => ?_
  rw [completedChordsToJacobi_apply,
    QTangleDecomposition.component_one_withNu _ Φ hG.component_zero (component_one_of_isAssociator hA),
    QTangleDecomposition.component_one_tangleT Φ hG.component_zero (component_one_of_isAssociator hA),
    map_neg, map_neg, chordsToJacobi_of, TangleSpace.chordCount_of]
  have hn : (chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)).numLegs =
      TangleSpace.chordFeet (0 : Fin 2) 1 := funext fun x => by
    change (sortByHeight _ x).length = _
    unfold sortByHeight
    rw [List.length_mergeSort, Finset.length_toList]
    revert x
    decide
  have hV : Fintype.card (chordTangle (StrandChord.Diagram.chord (0 : Fin 2) 1)).V = 0 :=
    Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty (Fin 0)))
  rw [hn, if_congr (and_iff_right hV) rfl rfl]
  fin_cases a <;> fin_cases b <;>
    simp [TangleSpace.chordFeet, Aarhus.strutScalar, claspMatrix, funext_iff, Fin.forall_fin_two]

end FiniteTypeFoundations.TKernel

end
