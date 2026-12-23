/-
The outer intervals of a row diagram and the functions that agree along its lines.
-/
import Canon.Lemmas.BorderedKnot.Regions.Flows

/-!
# The outer intervals

The first interior line of a row diagram and the last one have two points, and in every slab the
regions of the leftmost intervals of the two lines are one, as are those of the rightmost ones.
In a knot diagram the functions on the slab regions that agree along the lines form a space of
dimension the number of crossings plus two.

## Main results

* `BorderedKnot.Regions.node_outer`: the outer regions of a slab.
* `BorderedKnot.Regions.finrank_ker_coboundary`: the dimension.
-/

namespace BorderedKnot.Regions

open Diagram Diagram.Sliced Finset Module BorderedKnot.StateSum

variable {w : List (List Elementary)} {o : List (List Bool)}

/-- The number of points of a line. -/
abbrev lineCount (w : List (List Elementary)) (j : ℕ) : ℕ := simpleEnds (layer w j) true

/-- The line below the last row has no points. -/
theorem lineCount_length (w : List (List Elementary)) : lineCount w w.length = 0 := by
  simp [layer, simpleEnds]

/-- The line above the first row has no points. -/
theorem lineCount_zero (hd : IsRowDiagram w o) : lineCount w 0 = 0 :=
  simpleEnds_layer_zero hd.sliced

/-- The regions of the leftmost intervals above and below a row, and of the rightmost ones. -/
theorem node_outer (hd : IsRowDiagram w o) {j : ℕ} (hj : j < w.length) :
    (topNode (piece w j) (place w j) 0 = 0 ∧ botNode (piece w j) (place w j) 0 = 0) ∧
      topNode (piece w j) (place w j) (lineCount w j) =
        botNode (piece w j) (place w j) (lineCount w (j + 1)) := by
  obtain ⟨q, h⟩ := hd.shape hj
  refine ⟨?_, ?_⟩
  · have hne : piece w j ≠ Elementary.id := h.ne_id
    revert hne
    cases piece w j <;> simp [topNode, botNode, turnNode, plainNode]
  · rw [show lineCount w j = _ from h.top, show lineCount w (j + 1) = _ from h.bottom]
    exact node_right h.ne_id _ _

/-- The first row is a maximum and the line below it has two points. -/
theorem first_row (hd : IsRowDiagram w o) :
    piece w 0 = Elementary.max ∧ place w 0 = 0 ∧ lineCount w 1 = 2 := by
  obtain ⟨q, h⟩ := hd.shape (show 0 < w.length by have := hd.two_le; omega)
  have h₁ := h.top.symm.trans (lineCount_zero hd)
  have h₂ : lineCount w 1 = _ := h.bottom
  have h₃ := h.ne_id
  unfold piece place
  revert h₁ h₂ h₃
  generalize turnPiece (layer w 0) = e
  generalize turnAt (layer w 0) = p
  cases e <;> simp [Elementary.ends]
  intros
  omega

/-- The last row is a minimum and the line above it has two points. -/
theorem last_row (hd : IsRowDiagram w o) :
    piece w (w.length - 1) = Elementary.min ∧ place w (w.length - 1) = 0 ∧
      lineCount w (w.length - 1) = 2 := by
  have := hd.two_le
  obtain ⟨q, h⟩ := hd.shape (show w.length - 1 < w.length by omega)
  have h₁ : lineCount w (w.length - 1) = _ := h.top
  have h₂ := h.bottom.symm.trans ((show lineCount w (w.length - 1 + 1) = lineCount w w.length by
    rw [show w.length - 1 + 1 = w.length by omega]).trans (lineCount_length w))
  have h₃ := h.ne_id
  unfold piece place
  revert h₁ h₂ h₃
  generalize turnPiece (layer w (w.length - 1)) = e
  generalize turnAt (layer w (w.length - 1)) = p
  cases e <;> simp [Elementary.ends]
  intros
  omega

/-- **The functions that agree along the lines.** -/
theorem finrank_ker_coboundary (hd : IsRowDiagram w o)
    (hknot : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) :
    finrank ℚ (LinearMap.ker (coboundary (upperEnd hd) (lowerEnd hd))) =
      (crossRows w).card + 2 := by
  classical
  set P := LinearMap.ker (divergence (upperEnd hd) (lowerEnd hd)) with hP
  let e₀ : Edge w := ⟨⟨0, by have := hd.two_le; omega⟩, ⟨0, Nat.succ_pos _⟩⟩
  have hne : outerCycle w ≠ 0 := fun h => by
    have h₁ := congrFun h e₀
    have h₂ : lineCount w 1 = 2 := (first_row hd).2.2
    simp [outerCycle, e₀, show simpleEnds (layer w 1) true = 2 from h₂] at h₁
  have h₁ : 1 ≤ finrank ℚ P := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, LinearMap.mem_ker.2 (divergence_outerCycle hd)⟩, fun h => hne (congrArg Subtype.val h)⟩
  have h₂ : finrank ℚ P ≤ 1 := finrank_ker_divergence_le_one hd hknot
  have h₃ := finrank_ker_divergence (upperEnd hd) (lowerEnd hd)
  have h₄ := card_node hd
  rw [← hP] at h₃
  omega

end BorderedKnot.Regions
