/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Defs

/-!
# The rows of a page

The first row of a page runs from the left corner through gaps and slots to the right corner.  It
records the degrees of all its edges, so that two rows with equal edges have equal colours without
further identifications.

## Main definitions

* `DefectTQFT.BookPage.Rim`, `DefectTQFT.BookPage.Block`, `DefectTQFT.BookPage.Row`: the degrees
  of a row.
* `DefectTQFT.BookPage.IsRow`: they multiply along the triangles.
* `DefectTQFT.BookPage.legs`: the labelled degrees of the legs.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

/-- The degrees of the edges of the two corners. -/
structure Rim (G : Type w') where
  /-- The side from the bottom on the left. -/
  bv : G
  /-- The left side. -/
  vw : G
  /-- The diagonal of the left corner. -/
  bw : G
  /-- The side to the top on the left. -/
  wt : G
  /-- The side from the bottom on the right. -/
  bg : G
  /-- The right side. -/
  gf : G
  /-- The side to the top on the right. -/
  ft : G
  /-- The diagonal of the right corner. -/
  gt : G

/-- A slot with the gap before it: the degrees of the edge across the gap, of the edges from the
bottom and to the top at the front end of the slot, of the edge to the top at its back end, and
the label. -/
structure Block (G : Type w') (ι : Type) where
  /-- The edge across the gap. -/
  gap : G
  /-- The edge from the bottom to the front end. -/
  leg : G
  /-- The edge from the front end to the top. -/
  top : G
  /-- The edge from the back end to the top. -/
  behindTop : G
  /-- The label. -/
  lab : ι

/-- A row: its slots and the edge across the gap to the right corner. -/
structure Row (G : Type w') (ι : Type) where
  /-- The slots, each with the gap before it. -/
  blocks : List (Block G ι)
  /-- The edge across the last gap. -/
  last : G

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G) (r : Rim G) (last : G)

/-- The edge from the bottom after the first gap of the remaining slots. -/
def nextLeg : List (Block G ι) → G
  | [] => r.bg
  | s :: _ => s.leg

/-- The edge to the top after the first gap of the remaining slots. -/
def nextTop : List (Block G ι) → G
  | [] => r.gt
  | s :: _ => s.top

/-- The edge across the first gap of the remaining slots. -/
def nextGap : List (Block G ι) → G
  | [] => last
  | s :: _ => s.gap

/-- The degrees multiply along the triangles of the remaining gaps and slots, the path through
the corner before them having the degrees `u` and `ut`. -/
def IsRowFrom : G → G → List (Block G ι) → Prop
  | u, ut, [] => u = r.bg * last ∧ r.gt = last * ut ∧ r.gt = r.gf * r.ft
  | u, ut, s :: l => u = s.leg * s.gap ∧ s.top = s.gap * ut ∧ s.top = d s.lab * s.behindTop ∧
      IsRowFrom s.leg s.behindTop l

/-- The degrees of a row multiply along all its triangles. -/
def IsRow (R : Row G ι) : Prop :=
  r.bw = r.bv * r.vw ∧ IsRowFrom d r R.last r.bw r.wt R.blocks

variable {d r last}

theorem IsRowFrom.gap_eq {u ut : G} : ∀ {l : List (Block G ι)}, IsRowFrom d r last u ut l →
    u = nextLeg r l * nextGap last l
  | [], h => h.1
  | _ :: _, h => h.1

theorem IsRowFrom.top_eq {u ut : G} : ∀ {l : List (Block G ι)}, IsRowFrom d r last u ut l →
    nextTop r l = nextGap last l * ut
  | [], h => h.2.1
  | _ :: _, h => h.2.1

variable (d r)

/-- The labelled degrees of the legs. -/
def legs (l : List (Block G ι)) : List (G × ι) :=
  l.map fun s => (s.leg, s.lab)

end DefectTQFT.BookPage

end
