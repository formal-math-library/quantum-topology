/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Stage

/-!
# Straight coordinates of an open book

A point of the straight page at a time goes to the open book by opening the slits at the centres
of the depth of that time, straightening the hexagon, turning back by the map that follows the
braid and the quotient map.  A triangle of a table gives coordinates about its barycentre in
which its strand is the last axis.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.straightDomain`: the hexagon without the slits.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.bookPoint`, `bookChart`: the straight coordinates.
* `DefectTQFT.SurgeryHQFT.OpenBook.Cell.laneChart`: the coordinates about a strand.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex position centres)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- The inside of the hexagon without the slits at the centres `c`. -/
def straightDomain (c : Fin n → ℂ) : Set ℂ :=
  {z | Model.hexSize n (z - Model.mid n) < 1 ∧
    ∀ k, z ∉ _root_.segment ℝ (position c (.leftEnd k)) (position c (.rightEnd k))}

/-- The page coordinate, followed along the braid, of a straight point. -/
def bookPoint (c : Fin n → ℂ) (z : ℂ) : ℂ :=
  Model.straighten n (Model.push c (fun _ => true) z)

/-- The middle of the disc of the page. -/
def pageCentre (n : ℕ) : page n :=
  ⟨-9, by
    refine ⟨by simp; positivity, fun k => ?_⟩
    have h := Complex.abs_re_le_norm (-9 - (k.val : ℂ))
    have : (0 : ℝ) ≤ k.val := by positivity
    simp at h
    rw [abs_of_nonpos (by linarith)] at h
    linarith⟩

/-- **The straight coordinates** of the open book with the quotient map `q`: the time runs round,
the centres are those of the word `w` at the depth `tm`. -/
def bookChart (q : C(page n × Icc (0 : ℝ) 1, M)) (w : List (Fin (n - 1) × Bool)) (tm : ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : M :=
  open scoped Classical in
  let t := Int.fract p.2.2
  let z := turnInv w (tm t) (bookPoint (centres w (tm t)) ⟨p.1, p.2.1⟩)
  q (if h : z ∈ page n then ⟨z, h⟩ else pageCentre n,
    ⟨t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)

/-- **The coordinates about the strand of a triangle**: the weights from those of the barycentre
and the time. -/
def laneChart (q : C(page n × Icc (0 : ℝ) 1, M)) (w : List (Fin (n - 1) × Bool)) (tm : ℝ → ℝ)
    (t : Ordered (Vertex n)) (p : ℝ × ℝ × ℝ) : M :=
  bookChart q w tm (toSpace
    (∑ m, TetraSystem.faceWeights p.1 p.2.1 m • position (centres w (tm p.2.2)) (t.1 m)) p.2.2)

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
