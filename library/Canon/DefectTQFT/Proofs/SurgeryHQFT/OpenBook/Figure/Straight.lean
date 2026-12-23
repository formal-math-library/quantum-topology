/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Moves
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Place
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Profile
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PieceFigure
import Canon.Lemmas.RibbonGraph.CurveFigure

/-!
# The straight picture of a sequence of flips

The straight page times the time is space.  A flip is a spider in a window of time in which the
centres stand still: the piece of the model, straightened near the faces and put affinely over
the quadrilateral, the time affine in the vertical coordinate.  Between the spiders the strand of
a triangle stays at its barycentre while the centres move, framed by the difference of its first
and last corner.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.spider`: the map of a model tetrahedron to its window.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.lane`: the strand of a triangle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.straightFigure`: the picture.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip after)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position)

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ}

/-- A point of the straight page at a time, in space. -/
def toSpace (z : ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (z.re, z.im, t)

/-- The corners of the quadrilateral of a flip at the centres `c`, round it. -/
def flipCorner (c : Fin n → ℂ) (f : Flip (Vertex n) N) (a : Fin 4) : ℂ :=
  position c (f.vertex (f.order a))

/-- The time over a window of one of `F` flips, affine in the vertical coordinate. -/
def windowTime (F k : ℕ) (v : ℝ × ℝ × ℝ) : ℝ :=
  (k + 1 / 2 + MoveBall.rate * (v.2.2 / 4)) / F

/-- **The spider of the flip `k`**: the model tetrahedron, reordered, straightened by `S` and put
over the quadrilateral in its window. -/
def spider (c : Fin n → ℂ) (f : Flip (Vertex n) N) (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (F k : ℕ)
    (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  toSpace (place (flipCorner c f) (S (slot f.order w))) (windowTime F k (S (slot f.order w)))

/-- The barycentre of a triangle. -/
def centroid (c : Fin n → ℂ) (t : Ordered (Vertex n)) : ℂ :=
  (1 / 3 : ℝ) • ∑ m, position c (t.1 m)

/-- The framing of the strand of a triangle: from its last corner to its first. -/
def laneFraming (c : Fin n → ℂ) (t : Ordered (Vertex n)) : ℂ :=
  position c (t.1 0) - position c (t.1 2)

/-- The times at which the table after `k` flips gives the strand of the triangle `i`: from the
middle of the window before to that of the window after, short of the spiders at which it ends. -/
def laneSpan (l : List (Flip (Vertex n) N)) (k : ℕ) (i : Fin N) : Set ℝ :=
  open scoped Classical in
  let r : ℝ := MoveBall.rate / 12
  Icc 0 1 ∩ Icc
    (((k : ℝ) - 1 / 2 +
      if ∃ (h : k - 1 < l.length) (b : Bool), 0 < k ∧ (l[k - 1]).pair b = i then r else 0) /
        l.length)
    (((k : ℝ) + 1 / 2 -
      if ∃ (h : k < l.length) (b : Bool), (l[k]).pair b = i then r else 0) / l.length)

variable {C : Type u} [Category.{v} C]

/-- **The strand of a triangle** while the centres move by the path `c`. -/
def lane (c : ℝ → Fin n → ℂ) (t : Ordered (Vertex n)) (I : Set ℝ) (X : C) : Figure C :=
  curveFigureOn I (fun s => toSpace (centroid (c s) t) s)
    (fun s => toSpace (laneFraming (c s) t) 0) (outward t.2) X

variable [MonoidalCategory C]

/-- **The straight picture**: the spiders of the flips at the depths `d` and the strands of the
triangles along the path of centres `c`. -/
def straightFigure (c : ℝ → Fin n → ℂ) (T : Fin N → Ordered (Vertex n))
    (l : List (Flip (Vertex n) N)) (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (obj : Fin l.length → Fin 4 → C) (coupon : Fin l.length → Arrow C)
    (col : ℕ → Fin N → C) : Figure C :=
  (⨆ k : Fin l.length, Figure.map (spider (c ((k + 1 / 2) / l.length)) l[k.1] (S k) l.length k)
      (DualModel.pieceFigure l[k.1].positive (obj k) (coupon k))) ⊔
    ⨆ (k : Fin (l.length + 1)) (i : Fin N),
      lane c (after T (l.take k) i) (laneSpan l k i) (col k i)

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
