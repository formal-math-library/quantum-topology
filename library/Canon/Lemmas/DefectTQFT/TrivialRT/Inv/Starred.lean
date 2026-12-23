/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Net

/-!
# The data of a net along the starring of an edge

## Main definitions

* `DefectTQFT.NetEnds.IsStarred`: the data of the ends on the starred complex;
* `DefectTQFT.GraphChoices.IsStarred`: choices on the starred complex that agree with choices on
  the complex up to rotations of the numberings along the edges of lines.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

variable {k : Type u} [Field k] {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ}

/-- The data `E'` of the ends of the complex with the edge `{p, q}` cut at `w` come from `E`: the
element of a cut segment stands on one of its halves. -/
structure NetEnds.IsStarred (A : StratifiedComplex (trivialRTLabel k) 0) (p q w : ℕ)
    (E E' : NetEnds k) : Prop where
  /-- The simplices at the ends are those cut from such simplices. -/
  mem_faces : ∀ s, s ∈ E'.faces ↔
    s ∈ (A.starEdge p q w).faces ∧ starParent p q w s ∈ E.faces
  /-- The indices at old points are kept. -/
  point_eq : ∀ x, x ≠ w → E'.point x = E.point x
  /-- A half has the number of its segment. -/
  number_eq : ∀ x s, E'.number x s = E.number x (starParent p q w s)
  /-- The element of a segment that is not cut is kept. -/
  letter_eq : ∀ σ, ∀ s ∈ E'.faces, w ∉ s → E'.letter σ s = E.letter σ s
  /-- One half of a cut segment keeps its element, the other gets one. -/
  letter_halves : {p, q} ∈ E.faces → ∀ σ,
    (E'.letter σ {p, w} = E.letter σ {p, q} ∧ E'.letter σ {q, w} = 1) ∨
    (E'.letter σ {p, w} = 1 ∧ E'.letter σ {q, w} = E.letter σ {p, q})

/-- The choices `c'` on the starred complex agree with `c`, up to rotations of the numberings. -/
structure GraphChoices.IsStarred (c : GraphChoices A)
    (c' : GraphChoices (A.starEdge p q w)) : Prop where
  /-- An old vertex is anchored at the simplex from which its anchor is cut off. -/
  anchor_eq : ∀ (z : SurfaceVertex A) (z' : SurfaceVertex (A.starEdge p q w)), z'.1 = z.1 →
    z.1.1 ≠ w → (c.anchor z).cell = starParent p q w (c'.anchor z').cell
  /-- The numberings differ by rotations that the rotations at old vertices undo. -/
  exists_rotation : ∀ (e : LineCell A) (e' : LineCell (A.starEdge p q w)),
    e.cell = starParent p q w e'.cell → ∃ r, e.label.IsSymmetry r ∧
      (∀ (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
        (t' : {t : SurfaceCell (A.starEdge p q w) // e'.cell ⊆ t.cell}),
          t.1.cell = starParent p q w t'.1.cell →
          ((c'.marking e').number t' : ℕ) = ((finRotate _ ^ r) ((c.marking e).number t))) ∧
      ∀ x ∈ e'.cell, x ≠ w →
        finRotate e.label.size ^ (c'.turn e' x + r) = finRotate e.label.size ^ c.turn e x
  /-- An edge of a line meets an old point as its parent does. -/
  siteKey_eq : ∀ (e : LineCell A) (e' : LineCell (A.starEdge p q w)),
    e.cell = starParent p q w e'.cell → ∀ x ∈ e'.cell, x ≠ w →
      c'.siteKey e' x = c.siteKey e x

end DefectTQFT
