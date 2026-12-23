/-
The torus diagram of a grid with the pairs taken along its columns.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FurtherPoints
import Canon.Lemmas.FloerAnalysis.LINK.GridDiagramBridge
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.Transpose

/-!
# The torus diagram with pairs along the columns

In a placed diagram a pair of basepoints bounds an arc of the lower side, whose shadow meets no
lower circle.  On the torus diagram of the transpose of a grid these are the `O` and the `X` of
one column of the grid.  Pairing them this way re-pairs the further points inside each component,
which the relative gradings do not see.

## Main definitions

* `FloerAnalysis.Link.gridColumns`: the torus diagram with pairs along the columns.

## Main results

* `FloerAnalysis.Link.isRelativeGrading_gridColumns`: the gradings of the two pairings agree.
-/

open Set HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {n r : ℕ}

/-- The torus diagram of the transpose of `G` with the pairs along the columns of `G`: the pair
`a` is the `O` of row `a` and the `X` of its column. -/
abbrev gridColumns (G : Diagram n) (hn : n ≠ 0) : LinkPointed n :=
  (gridPointed G.transpose hn).withZ ((gridPointed G.transpose hn).z ∘ (G.O.symm.trans G.X))

/-- In the pairing along the columns both points of the pair of the column `j` lie in the band of
that column. -/
theorem gridColumns_apply (G : Diagram n) (hn : n ≠ 0) (j : Fin n) :
    (gridColumns G hn).w (G.O j) = Grid.squareCentre n (G.O j) j ∧
      (gridColumns G hn).z (G.O j) = Grid.squareCentre n (G.X j) j := by
  refine ⟨?_, ?_⟩
  · show Grid.squareCentre n (G.O j) (G.O.symm (G.O j)) = _
    rw [Equiv.symm_apply_apply]
  · show Grid.squareCentre n (G.X (G.O.symm (G.O j))) (G.X.symm (G.X (G.O.symm (G.O j)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The gradings of the two pairings agree. -/
theorem isRelativeGrading_gridColumns (G : Diagram n) (hn : n ≠ 0) (e : G.Component ≃ Fin r)
    {M : (gridPointed G.transpose hn).D.Generator → ℤ}
    {A : (gridPointed G.transpose hn).D.Generator → Fin r → ℚ} :
    (gridColumns G hn).IsRelativeGrading (fun k => e (G.comp (G.O.symm k))) M A ↔
      (gridPointed G.transpose hn).IsRelativeGrading (fun k => e (G.comp (G.O.symm k))) M A := by
  refine (gridPointed G.transpose hn).isRelativeGrading_withZ_comp _ fun k => congrArg e ?_
  have h := G.comp_X_symm (G.X (G.O.symm k))
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

end FloerAnalysis.Link

end
