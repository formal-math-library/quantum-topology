/-
Edges of integer polygons through the middle of a window.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.PolygonWindow

/-!
# Middle strands of integer windows

A band in a window reads the two edges at the middle of the window.  For integer polygons that
draw a code, the edge of the code that is read there is found by comparisons of integers.

## Main definitions

* `FarFloer.HaydenSundberg.IntWindow.IsMiddle`: a strand with its middle in that of the window.
* `FarFloer.HaydenSundberg.IntWindow.ReadsAt`: a middle strand on a given edge of the code.

## Main results

* `FarFloer.HaydenSundberg.IntWindow.IsMiddle.probe`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Set
open Canon (LinkDiagram)

namespace FarFloer.HaydenSundberg

namespace IntWindow

variable {W : IntWindow} {k : ℕ} {m : Fin k → ℕ} {D : PD}
  {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ} {s : ℤ}

/-- The edge is a strand of the window and has its middle in the middle of it. -/
abbrev IsMiddle (W : IntWindow) (σ : ℤ) (P Q : ℤ × ℤ × ℤ) : Prop :=
  W.IsStrand σ P Q ∧ |P.1 + Q.1 - 2 * W.x₀| < |W.β|

/-- **The middle of a middle strand is where a band reads the edge.** -/
theorem IsMiddle.probe {p : Σ j : Fin k, Fin (m j + 1)} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hp : W.IsMiddle σ (tail u p) (head u p)) (h : W.Fits u s) :
    |windowCoord (placement h) (edgePoint u p (1 / 2) 0, edgePoint u p (1 / 2) 1) 0| =
        (W.cI : ℝ) / W.a ∧
      |windowCoord (placement h) (edgePoint u p (1 / 2) 0, edgePoint u p (1 / 2) 1) 1| < 1 / 4 := by
  obtain ⟨⟨g1, g1', -, -, -⟩, hx⟩ := hp
  rify at g1 g1' hx
  have ha : (0 : ℝ) < W.a := Int.cast_pos.2 (h.cI_pos.trans h.cI_lt)
  have hc : (0 : ℝ) < W.cI := Int.cast_pos.2 h.cI_pos
  have hβ : (0 : ℝ) < |(W.β : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 h.β_ne)
  obtain ⟨e0, e1, -⟩ := edgePoint_coord (u := u) p (1 / 2)
  rw [(windowCoord_placement h _).1, (windowCoord_placement h _).2]
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos ha]
    congr 1
    have he : edgePoint u p (1 / 2) 1 - W.y₀ = σ * W.cI := by
      rw [e1]; linear_combination (g1 + g1') / 2
    simp only [he, abs_mul, abs_of_pos hc]
    rcases hσ with rfl | rfl <;> norm_num
  · rw [abs_div, abs_mul, abs_two, div_lt_iff₀ (by positivity)]
    have he : edgePoint u p (1 / 2) 0 - W.x₀ =
        (((tail u p).1 : ℝ) + (head u p).1 - 2 * W.x₀) / 2 := by
      rw [e0]; ring
    simp only [he, abs_div, abs_two]
    linarith

/-- The edge `p` has its middle in the middle of the window on a strand, and lies strictly
between the passage of the outgoing slot `x` and the next one. -/
abbrev ReadsAt (W : IntWindow) (u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ)
    (A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)) (o : D.Orientation)
    (x : Fin D.numCrossings × Fin 4) (p : Σ j : Fin k, Fin (m j + 1)) : Prop :=
  (D.toLinkDiagram o).isOutgoing x = true ∧ p.1 = (passage A B (D.slotDart o x)).1 ∧
    0 < gap 1 (passage A B (D.slotDart o x)) p ∧
    gap 1 (passage A B (D.slotDart o x)) p <
      gap 1 (passage A B (D.slotDart o x)) (passage A B (D.edge (D.slotDart o x))) ∧
    (W.IsMiddle 1 (tail u p) (head u p) ∨ W.IsMiddle (-1) (tail u p) (head u p))

end IntWindow

end FarFloer.HaydenSundberg

end
