/-
The knot complex on partial Kauffman states computes the invariant of the source.
-/
import Canon.BorderedKnot.Statements.HomotopyEquivalence
import Canon.FurtherNotions.UpperDiagram

/-!
# The product on partial Kauffman states and the product of the source

The bimodule of a minimum at `c > 1` is an iterated product in the source.  The library replaces it
by its reduced model, with one generator for each partial Kauffman state.  On every line the two
products of the rows above it agree up to homotopy equivalence, and so do the knot complexes.
-/

open scoped Manifold

namespace ComparisonTheorems.IteratedProduct

open BorderedKnot FurtherNotions

/-- The iterated product `BorderedKnot.IsIteratedProduct` on partial Kauffman states agrees with the
one of the source, for every oriented knot diagram `D` in bridge position with one crossing or
critical point in each row.

On every line above the global minimum there are the type D structure `X` of the part above it,
built with the bimodules `Min^c`, and the type D structure `Y` built with their reduced models, an
iterated product of the library whose steps are all defined.  They are homotopy equivalent, by maps
that keep the Maslov grading and the Alexander grading on every strand.

On the last of these lines, the terminal module gives two complexes.  The one of `Y` is the complex
on partial Kauffman states, and it is homotopy equivalent to the one of `X`: over `F[v]` by maps
that keep both gradings, and over the field `F`, for `v = 1`, by maps that keep the Maslov grading
and the Alexander filtration.  So is the complex on partial Kauffman states of every other diagram
of the same oriented knot: it computes the invariant of the source.

Catalogue: qt-thm-w-std-bridge-2-21-is-iterated-product
First proved or stated (we believe): This library. -/
theorem upperProduct_homotopyEquivalent (D : MarkedSlicedDiagram) :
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
                FilteredEquivalentAtOne D'.vComplex (closeUp hS X) :=
  sorry

end ComparisonTheorems.IteratedProduct
