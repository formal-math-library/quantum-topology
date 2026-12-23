/-
The two segments between the crossings of the lens.
-/
import Canon.Skein.Diagram.Taut
import Canon.Lemmas.CurveDiagram.LensArcs
import Canon.Lemmas.CurveDiagram.PlaneLoop

/-!
# The segments of the lens

The lens `CurveDiagram.lensArcs` is made of the segment of the real axis from `-3` to `3` and of
the arc of the parabola `y = 1 - x ^ 2` from `-3 - 8i` to `3 - 8i`.  The two arcs cross at `-1`,
at the time `1 / 3`, and at `1`, at the time `2 / 3`, and the crossings are not marked.

* `CurveDiagram.lensBase`: the segment of the real axis from `-1` to `1`;
  `CurveDiagram.lensCap`: the arc of the parabola from `1` back to `-1`;
  `CurveDiagram.lensSeg`: the two of them in this order.
* `CurveDiagram.lensCorner`: the crossings `1` and `-1`, where each of the two segments ends
  (`CurveDiagram.curve_lensSeg_tgt`) and the other one starts
  (`CurveDiagram.curve_lensSeg_src`); they are not marked
  (`CurveDiagram.curve_lensSeg_tgt_notMem`).
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### The two arcs of the lens -/

/-- On `[0, 1]` the arc `j` of the lens, as a continuous map of the line, is the path
`CurveDiagram.lensPath`. -/
theorem curve_lensArcs (j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lensArcs.curve (.inl j) s = lensPath (.inl j) s := by
  change lensArcs.path (.inl j) (projIcc 0 1 zero_le_one s) = _
  rw [projIcc_of_mem _ hs]
  rfl

/-- The real part of a point of an arc of the lens. -/
theorem re_curve_lensArcs (j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (lensArcs.curve (.inl j) s).re = 6 * s - 3 := by
  rw [curve_lensArcs j hs, re_lensPath]

/-- The imaginary part of a point of an arc of the lens. -/
theorem im_curve_lensArcs (j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (lensArcs.curve (.inl j) s).im = lensHeight j (6 * s - 3) := by
  rw [curve_lensArcs j hs, im_lensPath]

/-- At the times `1 / 3` and `2 / 3` the two arcs of the lens are at the crossings `-1` and
`1`. -/
theorem curve_lensArcs_of_sq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (j : Fin 2)
    (h : (6 * s - 3) ^ 2 = 1) : lensArcs.curve (.inl j) s = ((6 * s - 3 : ℝ) : ℂ) := by
  refine Complex.ext (by rw [re_curve_lensArcs j hs, Complex.ofReal_re]) ?_
  rw [im_curve_lensArcs j hs, Complex.ofReal_im]
  fin_cases j
  · rfl
  · change 1 - (6 * s - 3) ^ 2 = 0
    linarith

/-- The arcs of the lens pass through the crossing `-1` at the time `1 / 3`. -/
theorem curve_lensArcs_one_third (j : Fin 2) : lensArcs.curve (.inl j) (1 / 3) = -1 := by
  rw [curve_lensArcs_of_sq ⟨by norm_num, by norm_num⟩ j (by norm_num)]
  norm_num

/-- The arcs of the lens pass through the crossing `1` at the time `2 / 3`. -/
theorem curve_lensArcs_two_thirds (j : Fin 2) : lensArcs.curve (.inl j) (2 / 3) = 1 := by
  rw [curve_lensArcs_of_sq ⟨by norm_num, by norm_num⟩ j (by norm_num)]
  norm_num

/-- The arcs of the lens lie over a crossing at the time `1 / 3`. -/
theorem isSegmentEnd_lensArcs_one_third (j : Fin 2) :
    lensArcs.IsSegmentEnd (.inl j) (1 / 3) := by
  refine Or.inl ?_
  rw [cross_lensArcs]
  exact .inr ((curve_lensArcs j ⟨by norm_num, by norm_num⟩).symm.trans
    (curve_lensArcs_one_third j))

/-- The arcs of the lens lie over a crossing at the time `2 / 3`. -/
theorem isSegmentEnd_lensArcs_two_thirds (j : Fin 2) :
    lensArcs.IsSegmentEnd (.inl j) (2 / 3) := by
  refine Or.inl ?_
  rw [cross_lensArcs]
  exact .inl ((curve_lensArcs j ⟨by norm_num, by norm_num⟩).symm.trans
    (curve_lensArcs_two_thirds j))

/-- The base of the lens: the segment of the real axis from the crossing `-1` to the crossing
`1`, as a weak segment. -/
noncomputable def lensBase : lensArcs.WeakSegment :=
  ⟨.inl (0 : Fin 2), 1 / 3, 2 / 3, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, isSegmentEnd_lensArcs_one_third 0, isSegmentEnd_lensArcs_two_thirds 0⟩

/-- The cap of the lens: the arc of the parabola from the crossing `1` back to the crossing
`-1`, as a weak segment. -/
noncomputable def lensCap : lensArcs.WeakSegment :=
  ⟨.inl (1 : Fin 2), 2 / 3, 1 / 3, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, isSegmentEnd_lensArcs_two_thirds 1, isSegmentEnd_lensArcs_one_third 1⟩

/-- The two segments of the bigon of the lens: the base, then the cap. -/
noncomputable def lensSeg : Fin 2 → lensArcs.WeakSegment :=
  ![lensBase, lensCap]

/-- The marked points of the lens are far from the crossings: none of them lies in the closed
disc of radius `1` round a crossing. -/
theorem notMem_marks_of_mem_closedBall {p z : ℂ} (hp : p = 1 ∨ p = -1)
    (hz : z ∈ Metric.closedBall p 1) :
    z ∉ ({3, -3, 3 - 8 * Complex.I, -3 - 8 * Complex.I} : Finset ℂ) := by
  intro hP
  have h1 : |(z - p).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz)
  have hre : z.re = 3 ∨ z.re = -3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with e | e | e | e <;> rw [e] <;> simp
  rw [Complex.sub_re, abs_le] at h1
  rcases hp with rfl | rfl <;> rcases hre with e | e <;> rw [e] at h1 <;> norm_num at h1

/-! ### The two corners -/

/-- The crossings at the two corners of the bigon of the lens: `1`, where the base ends and the
cap starts, and `-1`, where the cap ends and the base starts. -/
noncomputable def lensCorner : Fin 2 → ℂ := ![1, -1]

/-- The corners of the bigon of the lens are the crossings `1` and `-1`. -/
theorem lensCorner_eq (i : Fin 2) : lensCorner i = 1 ∨ lensCorner i = -1 := by
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

/-- The corners of the bigon of the lens are not marked. -/
theorem lensCorner_notMem (i : Fin 2) :
    lensCorner i ∉ ({3, -3, 3 - 8 * Complex.I, -3 - 8 * Complex.I} : Finset ℂ) :=
  notMem_marks_of_mem_closedBall (lensCorner_eq i) (Metric.mem_closedBall_self (by norm_num))

/-- Each segment of the bigon of the lens ends at its corner. -/
theorem curve_lensSeg_tgt (i : Fin 2) :
    lensArcs.curve (lensSeg i).comp (lensSeg i).tgt = lensCorner i := by
  fin_cases i
  · exact curve_lensArcs_two_thirds 0
  · exact curve_lensArcs_one_third 1

/-- The corners of the bigon of the lens are not marked: each segment ends over a point which
is not marked. -/
theorem curve_lensSeg_tgt_notMem (i : Fin 2) :
    lensArcs.curve (lensSeg i).comp (lensSeg i).tgt ∉
      ({3, -3, 3 - 8 * Complex.I, -3 - 8 * Complex.I} : Finset ℂ) := by
  rw [curve_lensSeg_tgt]
  exact lensCorner_notMem i

/-- The next segment of the bigon of the lens starts at the corner. -/
theorem curve_lensSeg_src (i : Fin 2) :
    lensArcs.curve (lensSeg (finRotate 2 i)).comp (lensSeg (finRotate 2 i)).src =
      lensCorner i := by
  fin_cases i
  · exact curve_lensArcs_two_thirds 1
  · exact curve_lensArcs_one_third 0

end CurveDiagram
