/-
Proof that the knot complex on partial Kauffman states computes the invariant of the source.
-/
import Canon.BorderedKnot.Proofs.Invariance
import Canon.Lemmas.FurtherNotions.UpperDiagram.Comparison
import Canon.FurtherNotions.UpperDiagram.Proofs.AtOne
import Canon.FurtherNotions.UpperDiagram.Statements

/-!
# The product on partial Kauffman states and the product of the source

The proof of the comparison.
-/

open scoped Manifold

namespace ComparisonTheorems.IteratedProduct

open BorderedKnot FurtherNotions Strands

/-- The iterated product on partial Kauffman states agrees with the one of the source.

Route: the homological perturbation lemma cancels the pairs of generators that an arrow with
coefficient one joins, and all maps keep the gradings on the strands (`Strands.isKeptAlong_cancel`).
So the reduced model at `c` is equivalent to the one at `c - 1` below two crossings
(`Strands.isKeptChain_stack`), and by induction to the iterated product `Min^c`
(`Strands.isKeptChain_minimum`).  Tensor products with adapted bimodules are defined and adapted,
because no circle closes above the global minimum (`Strands.box_minimumArcs`,
`BorderedKnot.WordAssembled.addPiece`), and they respect equivalences
(`Strands.IsKeptChain.box_outer`, `Strands.IsKeptChain.box_inner`).  So the two type D structures
stay equivalent row by row (`Strands.areUpperProducts`).  So do the complexes closed up by the
terminal module (`Strands.bigradedHomotopyEquivalent_closeUp`), over `F[v]` and then at `v = 1`
(`FilteredEquivalentAtOne.of_bigraded`), and the complexes of other diagrams of the knot are
homotopy equivalent by the invariance theorem (`nonempty_homologyIso_of_isDiagramOf_proved`).
Departures: an equivalence is carried through the tensor products as a null homotopic mapping cone,
whose ends are homotopy equivalent (`Strands.IsKeptChain.keptEquivalent`), so that no morphism has
to be tensored. -/
theorem upperProduct_homotopyEquivalent_proved (D : MarkedSlicedDiagram) :
    (∀ i < D.word.length, ∃ (m k : ℕ) (S : Finset ℕ) (X Y : DAOperations m k S 0 0 ∅)
      (a : X.Gen → ℕ → ℚ) (b : Y.Gen → ℕ → ℚ),
        IsUpperProduct D i (reduced := false) i X a ∧ IsUpperProduct D i (reduced := true) i Y b ∧
          (∃ corners defined, IsIteratedProduct Y corners defined ∧ defined) ∧
          StrandHomotopyEquivalent D i Y X b a) ∧
    ∀ i, i + 1 = D.word.length → ∃ (S : Finset ℕ) (hS : S = {1} ∨ S = {2})
      (X Y : DAOperations 2 1 S 0 0 ∅) (a : X.Gen → ℕ → ℚ) (b : Y.Gen → ℕ → ℚ),
        IsUpperProduct D i (reduced := false) i X a ∧ IsUpperProduct D i (reduced := true) i Y b ∧
          D.vComplex = closeUp hS Y ∧ BigradedHomotopyEquivalent (closeUp hS Y) (closeUp hS X) ∧
          FilteredEquivalentAtOne (closeUp hS Y) (closeUp hS X) ∧
          ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
            (D' : MarkedSlicedDiagram), D.IsDiagramOf K → D'.IsDiagramOf K →
              BigradedHomotopyEquivalent D'.vComplex (closeUp hS X) ∧
                FilteredEquivalentAtOne D'.vComplex (closeUp hS X) := by
  refine ⟨fun i hi => exists_strandHomotopyEquivalent D hi, fun i hi => ?_⟩
  obtain ⟨S, hS, X, Y, a, b, hX, hY, hD, h⟩ := exists_bigradedHomotopyEquivalent D hi
  refine ⟨S, hS, X, Y, a, b, hX, hY, hD, h, .of_bigraded (by norm_num) h, fun K D' hK hK' => ?_⟩
  have h' := (nonempty_homologyIso_of_isDiagramOf_proved K D' D hK' hK).2.1
  rw [hD, bigradedHomotopyEquivalent_iff] at h'
  obtain ⟨-, hC, h⟩ := bigradedHomotopyEquivalent_iff.1 h
  have h'' := bigradedHomotopyEquivalent_iff.2 ⟨h'.1, hC, h'.2.2.trans h⟩
  exact ⟨h'', .of_bigraded (by norm_num) h''⟩

end ComparisonTheorems.IteratedProduct
