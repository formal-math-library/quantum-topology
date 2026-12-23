import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.YamadaBound
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# Closure diagrams of Markov equivalent braids

Markov equivalent braids have closure diagrams of the same links.

## Main results

* `Braid.isDiagramOf_closureDiagram_of_markovEquiv`: for links in `ℝ³`.
* `Braid.isDiagramOfSphere_closureDiagram_of_markovEquiv`: for links in the 3-sphere.

Route: a closed braid of each word has the closure diagram as its diagram, one code determines its
link, and Markov equivalent braids have the same closures.
-/

open scoped Manifold ContDiff

namespace Braid

open ClosedBraid Diagram

variable {n m k : ℕ} {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (m - 1) × Bool)}

/-- If the braids of two words are Markov equivalent, a link in `ℝ³` with the closure diagram of
one word as a diagram has that of the other, both directed along the braid. -/
theorem isDiagramOf_closureDiagram_of_markovEquiv
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩ ⟨m, BraidGroup.mk m (FreeGroup.mk w')⟩)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : (closureDiagram w).IsDiagramOf (closureOrientation w) L) :
    (closureDiagram w').IsDiagramOf (closureOrientation w') L := by
  obtain ⟨C, hC⟩ := exists_isClosedBraid w
  obtain ⟨C', hC'⟩ := exists_isClosedBraid w'
  obtain rfl : ClosedBraid.numCycles (strandPerm w) = k :=
    hC.isDiagramOf.numComponents_eq.symm.trans hL.numComponents_eq
  have hy := h.isClosure_iff.1 (isClosure_of_isClosedBraid hC)
  have hC'y := isClosure_of_isClosedBraid hC'
  have hk : ClosedBraid.numCycles (strandPerm w') = ClosedBraid.numCycles (strandPerm w) :=
    hC'y.card_eq.symm.trans hy.card_eq
  revert C'
  rw [hk]
  intro C' hC' hC'y
  obtain ⟨σ, hσ⟩ := (hC'y.equivalent hy).trans (hC.isDiagramOf.equivalent hL)
  exact (hC'.isDiagramOf.reindex σ).of_isotopic hσ

/-- If the braids of two words are Markov equivalent, a link in the 3-sphere with the closure
diagram of one word as a diagram has that of the other, both directed along the braid. -/
theorem isDiagramOfSphere_closureDiagram_of_markovEquiv
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩ ⟨m, BraidGroup.mk m (FreeGroup.mk w')⟩)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : (closureDiagram w).IsDiagramOfSphere (closureOrientation w) K) :
    (closureDiagram w').IsDiagramOfSphere (closureOrientation w') K := by
  obtain ⟨L, hKL, hL⟩ := hK
  exact ⟨L, hKL, isDiagramOf_closureDiagram_of_markovEquiv h hL⟩

end Braid
