/-
Balanced diagrams renumbered and with marked points moved inside their regions.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Balanced
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.Renumber
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.DataChange

/-!
# Where the chains of balanced diagrams start and end

Balance does not depend on the numbering of the pairs, nor on the places of their points inside
the regions; with `IsDiagramOfLink.isBalanced` this gives the start of a chain in the three-sphere.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsBalanced.renumber`: renumbering.
* `FloerAnalysis.Link.LinkPointed.IsBalanced.moved_withZ`: points moved inside their regions.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r}

/-- Renumbering keeps balance. -/
theorem IsBalanced.renumber (h : P.IsBalanced comp) (σ : Equiv.Perm (Fin k)) :
    (P.renumber σ).IsBalanced (comp ∘ σ.symm) where
  isSpanned := h.isSpanned
  z_notMem i := h.z_notMem (σ.symm i)
  sum_eq_zero φ hφ j := by
    rw [← h.sum_eq_zero φ hφ j, Finset.sum_filter, Finset.sum_filter]
    exact Equiv.sum_comp σ.symm fun i => if comp i = j then φ (P.z i) - φ (P.w i) else 0

/-- Moving the points of the pairs inside their regions keeps balance. -/
theorem IsBalanced.moved_withZ (h : P.IsBalanced comp) (w' : Fin k → P.D.Surface)
    (hw' : ∀ i, w' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.w i))
    {z' : Fin k → P.D.Surface}
    (hz' : ∀ i, z' i ∈
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z i)) :
    ((P.moved w' hw').withZ z').IsBalanced comp where
  isSpanned := h.isSpanned
  z_notMem i := connectedComponentIn_subset _ _ (hz' i)
  sum_eq_zero φ hφ j := by
    rw [← h.sum_eq_zero φ hφ j]
    refine Finset.sum_congr rfl fun i _ => ?_
    have key : ∀ x x' : P.D.Surface,
        x ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) →
        x' ∈ connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) x →
        φ x' = φ x := fun x x' hx hx' =>
      eq_of_continuousOn_of_isPreconnected hφ.continuousOn isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) hx' (mem_connectedComponentIn hx)
    show φ (z' i) - φ (w' i) = _
    rw [key _ _ (h.z_notMem i) (hz' i), key _ _ (P.w_mem_offCurves i) (hw' i)]

end FloerAnalysis.Link.LinkPointed

end
