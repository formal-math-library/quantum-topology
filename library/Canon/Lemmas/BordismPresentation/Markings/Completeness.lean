/-
Completeness of the moves, given the nerves of the pieces.
-/
import Canon.Lemmas.BordismPresentation.Markings.ClassWalk
import Canon.Lemmas.BordismPresentation.Markings.IsotopySteps
import Canon.Lemmas.BordismPresentation.Markings.Main
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType

/-!
# Completeness of the moves

Isotopic markings are joined by steps of one class, and the literal complexes of the pieces have
no loops; hence the complex of markings up to isotopy has none.

## Main results

* `BordismPresentation.Markings.walkHomotopic_nil_of_hasNerve`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} [FiniteDimensional ℝ E]

/-- **Completeness of the moves**, given the nerves of the pieces. -/
theorem walkHomotopic_nil_of_hasNerve {g n : ℕ} (hS : IsOfType S g n 0)
    (hN : HasNerve X) (a : MarkingClass X) (p : (moveGraph X).Walk a a) :
    WalkHomotopic (moveCells X) p .nil :=
  walkHomotopic_nil_of_relGraph hS
    (fun M₀ P q => (isSimplyConnectedWith_relCells (isPieceCount X) hS hN
      (isAdapted_interior (isConnected_interior X hS) M₀)).2 P q)
    (fun _ _ h => exists_chain_isStep_of_toClass_eq (isPieceCount X) hS h) a p

end BordismPresentation.Markings
