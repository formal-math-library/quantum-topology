/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Row

/-!
# The row after a crossing

At a crossing the slot on the left passes in front to the right.  The new edges are determined by
the old ones, as the degrees multiply along the new triangles, and the labels of the legs change
like the row of a coloured braid at a positive crossing.

## Main definitions

* `DefectTQFT.BookPage.IsWindow`: two neighbouring slots with the gaps round them.
* `DefectTQFT.BookPage.crossLeft`, `crossRight`, `crossNext`: the window after the crossing.
* `DefectTQFT.BookPage.crossBlocks`, `Row.cross`: a row after the crossing.
* `DefectTQFT.BookPage.IsCrossing`: neighbouring stages of a word of crossings.
* `DefectTQFT.BookPage.crossTetra`: the degrees of the nine tetrahedra of a crossing.

## Main results

* `DefectTQFT.BookPage.IsRowFrom.crossBlocks`: it is a row.
* `DefectTQFT.BookPage.legs_crossBlocks`: its legs are those of the crossed row of the braid.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type}

/-- The degrees of a window multiply: from the path through the corner with the degrees `u`, `ut`
past the slots `a` and `b` and the gap `g` to the path with the degrees `q`, `qt`. -/
structure IsWindow (d : ι → G) (u ut : G) (a b : Block G ι) (g q qt : G) : Prop where
  left_leg : u = a.leg * a.gap
  left_top : a.top = a.gap * ut
  left_slot : a.top = d a.lab * a.behindTop
  middle_leg : a.leg = b.leg * b.gap
  middle_top : b.top = b.gap * a.behindTop
  right_slot : b.top = d b.lab * b.behindTop
  right_leg : b.leg = q * g
  right_top : qt = g * b.behindTop

variable (d : ι → G) (a b : Block G ι)

/-- The edge from the bottom to the slot that has come from the right. -/
def crossLeg : G :=
  strandDegree d (a.leg, a.lab) * b.leg

/-- The edge between the two slots after the crossing. -/
def crossGap : G :=
  a.leg⁻¹ * crossLeg d a b

/-- The slot that has come from the right. -/
def crossLeft : Block G ι :=
  ⟨(crossGap d a b)⁻¹ * a.gap, crossLeg d a b, b.top, b.behindTop, b.lab⟩

/-- The slot that has come from the left. -/
def crossRight : Block G ι :=
  ⟨crossGap d a b, a.leg, d a.lab * (b.gap⁻¹ * b.behindTop), b.gap⁻¹ * b.behindTop, a.lab⟩

/-- The edge across the gap behind the two slots after the crossing. -/
def crossNext (q : G) : G :=
  q⁻¹ * a.leg

variable {d a b}

theorem IsWindow.crossGap_mul {u ut g q qt : G} (h : IsWindow d u ut a b g q qt) :
    d a.lab = crossGap d a b * b.gap := by
  simp only [crossGap, crossLeg, strandDegree, h.middle_leg]
  group

theorem IsWindow.crossNext_mul {u ut g q qt : G} (h : IsWindow d u ut a b g q qt) :
    g = crossNext a q * b.gap⁻¹ := by
  simp only [crossNext, h.middle_leg, h.right_leg]
  group

/-- **The window after the crossing is a window.** -/
theorem IsWindow.cross {u ut g q qt : G} (h : IsWindow d u ut a b g q qt) :
    IsWindow d u ut (crossLeft d a b) (crossRight d a b) (crossNext a q) q qt where
  left_leg := by
    simp only [crossLeft, crossGap, crossLeg, h.left_leg]
    group
  left_top := by
    simp only [crossLeft]
    rw [mul_assoc, ← h.left_top, h.left_slot, h.middle_top, h.crossGap_mul]
    group
  left_slot := h.right_slot
  middle_leg := by
    simp only [crossLeft, crossRight, crossGap]
    group
  middle_top := by
    simp only [crossLeft, crossRight]
    rw [h.crossGap_mul]
    group
  right_slot := rfl
  right_leg := by
    simp only [crossRight, crossNext]
    group
  right_top := by
    rw [h.right_top, h.crossNext_mul]
    simp only [crossRight]
    group

variable (d)

/-- **A row after the crossing of its slots at `i` and `i + 1`**, with the edge across the last
gap. -/
def crossBlocks : ℕ → List (Block G ι) → G → G → List (Block G ι) × G
  | 0, [a, b], _, bg => ([crossLeft d a b, crossRight d a b], crossNext a bg)
  | 0, a :: b :: s :: l, last, _ =>
    (crossLeft d a b :: crossRight d a b :: { s with gap := crossNext a s.leg } :: l, last)
  | i + 1, s :: l, last, bg =>
    (s :: (crossBlocks i l last bg).1, (crossBlocks i l last bg).2)
  | _, l, last, _ => (l, last)

variable {d} {r : Rim G} {last : G}

/-- The window at the front of a row of at least two slots. -/
theorem IsRowFrom.isWindow {u ut : G} {l : List (Block G ι)}
    (h : IsRowFrom d r last u ut (a :: b :: l)) :
    IsWindow d u ut a b (nextGap last l) (nextLeg r l) (nextTop r l) where
  left_leg := h.1
  left_top := h.2.1
  left_slot := h.2.2.1
  middle_leg := h.2.2.2.1
  middle_top := h.2.2.2.2.1
  right_slot := h.2.2.2.2.2.1
  right_leg := h.2.2.2.2.2.2.gap_eq
  right_top := h.2.2.2.2.2.2.top_eq

/-- **A row after a crossing is a row.** -/
theorem IsRowFrom.crossBlocks : ∀ {i : ℕ} {u ut : G} {l : List (Block G ι)},
    IsRowFrom d r last u ut l →
      IsRowFrom d r (BookPage.crossBlocks d i l last r.bg).2 u ut
        (BookPage.crossBlocks d i l last r.bg).1
  | 0, _, _, [a, b], h => by
    have w := h.isWindow.cross
    exact ⟨w.left_leg, w.left_top, w.left_slot, w.middle_leg, w.middle_top, w.right_slot,
      w.right_leg, w.right_top, h.2.2.2.2.2.2.2.2⟩
  | 0, _, _, a :: b :: s :: l, h => by
    have w := h.isWindow.cross
    exact ⟨w.left_leg, w.left_top, w.left_slot, w.middle_leg, w.middle_top, w.right_slot,
      w.right_leg, w.right_top, h.2.2.2.2.2.2.2.2⟩
  | _ + 1, _, _, _ :: _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.crossBlocks⟩
  | 0, _, _, [], h => h
  | 0, _, _, [_], h => h
  | _ + 1, _, _, [], h => h

/-- **The legs after a crossing are those of the crossed row.** -/
theorem legs_crossBlocks (last bg : G) : ∀ (i : ℕ) (l : List (Block G ι)),
    legs (BookPage.crossBlocks d i l last bg).1 = crossRow d i true (legs l)
  | 0, [_, _] => rfl
  | 0, _ :: _ :: _ :: _ => rfl
  | i + 1, s :: l => congrArg ((s.leg, s.lab) :: ·) (legs_crossBlocks last bg i l)
  | 0, [] => rfl
  | 0, [_] => rfl
  | _ + 1, [] => rfl

variable (d) (r)

/-- The row after the crossing at `i` and `i + 1`, the slot on the left in front. -/
def Row.cross (i : ℕ) (R : Row G ι) : Row G ι :=
  ⟨(crossBlocks d i R.blocks R.last r.bg).1, (crossBlocks d i R.blocks R.last r.bg).2⟩

/-- The stage `R` and the stage `R'` after it differ by the letter `(i, e)`: at a positive letter
`R` is the crossed row of `R'`, at a negative one `R'` that of `R`. -/
def IsCrossing : ℕ × Bool → Row G ι → Row G ι → Prop
  | (i, false), R, R' => R' = Row.cross d r i R
  | (i, true), R, R' => R = Row.cross d r i R'

variable {d r} in
/-- The row after a crossing is a row. -/
theorem IsRow.cross {R : Row G ι} (h : IsRow d r R) (i : ℕ) : IsRow d r (Row.cross d r i R) :=
  ⟨h.1, h.2.crossBlocks⟩

/-- The degrees of the edges of a tetrahedron, its corners in increasing order. -/
structure Tetra (G : Type w') where
  /-- The edge from `0` to `1`. -/
  g01 : G
  /-- The edge from `0` to `2`. -/
  g02 : G
  /-- The edge from `0` to `3`. -/
  g03 : G
  /-- The edge from `1` to `2`. -/
  g12 : G
  /-- The edge from `1` to `3`. -/
  g13 : G
  /-- The edge from `2` to `3`. -/
  g23 : G

/-- **The degrees of the nine tetrahedra of a crossing.** -/
def crossTetra (d : ι → G) (u ut : G) (a b : Block G ι) (g q qt : G) : Fin 9 → Tetra G :=
  let ac := crossGap d a b
  let be := b.gap⁻¹
  let cp := (crossLeft d a b).gap
  let bN := be * b.behindTop
  let qb := crossNext a q
  let leg := crossLeg d a b
  ![⟨b.leg, a.leg, b.leg, b.gap, 1, be⟩,
    ⟨ac, d a.lab, a.top, b.gap, b.top, a.behindTop⟩,
    ⟨ac, a.gap, a.top, cp, b.top, ut⟩,
    ⟨q, a.leg, b.leg, qb, g, be⟩,
    ⟨ac, d a.lab, ac, b.gap, 1, be⟩,
    ⟨qb, g, qt, be, bN, b.behindTop⟩,
    ⟨d a.lab, ac, (crossRight d a b).top, be, bN, b.behindTop⟩,
    ⟨a.leg, leg, u, ac, a.gap, cp⟩,
    ⟨a.leg, leg, leg, ac, ac, 1⟩]

end DefectTQFT.BookPage

end
