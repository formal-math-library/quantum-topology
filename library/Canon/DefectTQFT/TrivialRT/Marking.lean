import Canon.DefectTQFT.Bord.Complex
import Canon.DefectTQFT.TrivialRT.Labels
import Mathlib.Logic.Relation

/-!
# Markings of complexes with labels of the trivial Reshetikhin–Turaev theory

In a stratified complex with such labels the surfaces that meet a line are cyclically ordered.  A
marking of a simplex of a line numbers the sheets at it in agreement with the list of the label
of the line.

## Main definitions

* `DefectTQFT.EulerWeight k`: the weights of regions.
* `DefectTQFT.trivialRTLabels k P`: the families of labels, with a set `P` of point labels.
* `DefectTQFT.LineCell`, `DefectTQFT.SurfaceCell`: simplices that are top in lines and surfaces.
* `DefectTQFT.Marking e`: a numbering of the sheets at a simplex of a line.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k]

/-- The Euler weights of a region of the trivial Reshetikhin–Turaev theory: the invertible
endomorphisms of the unit object, which are the non-zero scalars.  A region contributes its weight
to the power of its symmetric Euler characteristic.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.24
See more: crs-orbifolds-reshetikhin-turaev p.40
Convention: the weight of a region in the trivial theory, where the endomorphisms of the unit object are the field. -/
abbrev EulerWeight : Type u := kˣ

/-- The labels of the strata of dimension `0` to `3` of the Euler-completed trivial
Reshetikhin–Turaev defect theory, for a set `P` of point labels: a region, which has only one
label in the theory itself, is labelled by its weight. -/
def trivialRTLabels (P : Type (u + 1)) : Fin 4 → Type (u + 1)
  | 0 => P
  | 1 => LineMultimodule k
  | 2 => SurfaceLabel k
  | 3 => ULift.{u + 1} (EulerWeight k)

variable {k} {P : Type (u + 1)} {c : ℕ}

/-- A simplex that is top in a line: an edge of a bordism (`c = 0`), a vertex of a surface
(`c = 1`). -/
def LineCell (K : StratifiedComplex (trivialRTLabels k P) c) : Type (u + 1) :=
  {p : Finset ℕ × LineMultimodule k // K.label p.1 = some ⟨1, p.2⟩ ∧ p.1.card + c = 2}

namespace LineCell

variable {K : StratifiedComplex (trivialRTLabels k P) c}

/-- The simplex. -/
def cell (e : LineCell K) : Finset ℕ := e.1.1

/-- The label of the stratum in which the simplex is top. -/
def label (e : LineCell K) : LineMultimodule k := e.1.2

theorem label_eq (e : LineCell K) : K.label e.cell = some ⟨1, e.label⟩ := e.2.1

theorem card_eq (e : LineCell K) : e.cell.card + c = 2 := e.2.2

/-- The simplex `s` with its label. -/
protected def mk (s : Finset ℕ) (x : LineMultimodule k) (label_eq : K.label s = some ⟨1, x⟩)
    (card_eq : s.card + c = 2) : LineCell K :=
  ⟨(s, x), label_eq, card_eq⟩

@[simp] theorem cell_mk (s : Finset ℕ) (x : LineMultimodule k) (h : K.label s = some ⟨1, x⟩)
    (h' : s.card + c = 2) : (LineCell.mk s x h h').cell = s :=
  rfl

@[simp] theorem label_mk (s : Finset ℕ) (x : LineMultimodule k) (h : K.label s = some ⟨1, x⟩)
    (h' : s.card + c = 2) : (LineCell.mk s x h h').label = x :=
  rfl

theorem exists_eq_mk (e : LineCell K) : ∃ s x h h', e = LineCell.mk s x h h' :=
  ⟨e.cell, e.label, e.label_eq, e.card_eq, rfl⟩

end LineCell

/-- A simplex that is top in a surface: a triangle of a bordism (`c = 0`), an edge of a surface
(`c = 1`). -/
def SurfaceCell (K : StratifiedComplex (trivialRTLabels k P) c) : Type (u + 1) :=
  {p : Finset ℕ × SurfaceLabel k // K.label p.1 = some ⟨2, p.2⟩ ∧ p.1.card + c = 3}

namespace SurfaceCell

variable {K : StratifiedComplex (trivialRTLabels k P) c}

/-- The simplex. -/
def cell (e : SurfaceCell K) : Finset ℕ := e.1.1

/-- The label of the stratum in which the simplex is top. -/
def label (e : SurfaceCell K) : SurfaceLabel k := e.1.2

theorem label_eq (e : SurfaceCell K) : K.label e.cell = some ⟨2, e.label⟩ := e.2.1

theorem card_eq (e : SurfaceCell K) : e.cell.card + c = 3 := e.2.2

/-- The simplex `s` with its label. -/
protected def mk (s : Finset ℕ) (x : SurfaceLabel k) (label_eq : K.label s = some ⟨2, x⟩)
    (card_eq : s.card + c = 3) : SurfaceCell K :=
  ⟨(s, x), label_eq, card_eq⟩

@[simp] theorem cell_mk (s : Finset ℕ) (x : SurfaceLabel k) (h : K.label s = some ⟨2, x⟩)
    (h' : s.card + c = 3) : (SurfaceCell.mk s x h h').cell = s :=
  rfl

@[simp] theorem label_mk (s : Finset ℕ) (x : SurfaceLabel k) (h : K.label s = some ⟨2, x⟩)
    (h' : s.card + c = 3) : (SurfaceCell.mk s x h h').label = x :=
  rfl

theorem exists_eq_mk (e : SurfaceCell K) : ∃ s x h h', e = SurfaceCell.mk s x h h' :=
  ⟨e.cell, e.label, e.label_eq, e.card_eq, rfl⟩

end SurfaceCell

variable {K : StratifiedComplex (trivialRTLabels k P) c}

theorem LineCell.ext_cell {e e' : LineCell K} (h : e.cell = e'.cell) : e = e' := by
  obtain ⟨⟨s, x⟩, hx, _⟩ := e
  obtain ⟨⟨s', x'⟩, hx', _⟩ := e'
  obtain rfl : s = s' := h
  cases hx.symm.trans hx'
  rfl

theorem SurfaceCell.ext_cell {t t' : SurfaceCell K} (h : t.cell = t'.cell) : t = t' := by
  obtain ⟨⟨s, x⟩, hx, _⟩ := t
  obtain ⟨⟨s', x'⟩, hx', _⟩ := t'
  obtain rfl : s = s' := h
  cases hx.symm.trans hx'
  rfl

instance : Finite (LineCell K) :=
  haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  Finite.of_injective (fun e : LineCell K => (⟨e.cell, by simp [e.label_eq]⟩ :
    {s // (K.label s).isSome})) fun _ _ h => LineCell.ext_cell (congrArg Subtype.val h)

instance : Finite (SurfaceCell K) :=
  haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  Finite.of_injective (fun t : SurfaceCell K => (⟨t.cell, by simp [t.label_eq]⟩ :
    {s // (K.label s).isSome})) fun _ _ h => SurfaceCell.ext_cell (congrArg Subtype.val h)

/-- The sign of the sheet of the surface simplex `t` at the line simplex `e`: `1` if a frame made
of the direction of the line and the direction away from the line is positive in the surface.
On a surface the direction of a line at a point is its sign times the direction of the interval. -/
def sheetSign (e : LineCell K) (t : SurfaceCell K) : ℤˣ :=
  (-1) ^ c * K.orient e.cell * K.orient t.cell *
    shuffleSign e.cell (t.cell \ e.cell)

/-- The simplex spanned by the line simplex `e` and the vertices `p`, `q` is top in a region and
the step from `p` to `q` circles `e` in the positive direction, that is the direction away from `e`,
the direction of the step and the direction of the line form a positive frame. -/
def IsTurn (e : LineCell K) (p q : ℕ) : Prop :=
  p ≠ q ∧ p ∉ e.cell ∧ q ∉ e.cell ∧ (K.label (insert p (insert q e.cell))).isSome ∧
    K.orient e.cell * K.orient (insert p (insert q e.cell)) * shuffleSign e.cell {p, q} *
      (if p < q then 1 else -1) = 1

/-- The sheet `t'` follows the sheet `t` at `e`: turning positively from `t` one meets no other
surface before `t'`. -/
def IsNextSheet (e : LineCell K) (t t' : SurfaceCell K) : Prop :=
  e.cell ⊆ t.cell ∧ e.cell ⊆ t'.cell ∧ ∃ p q r, insert p e.cell = t.cell ∧
    insert q e.cell = t'.cell ∧
    Relation.ReflTransGen
      (fun a b => IsTurn e a b ∧ ∀ s : SurfaceCell K, s.cell ≠ insert b e.cell) p r ∧
    IsTurn e r q

/-- A marking of a simplex `e` of a line: a numbering of the surface simplices at `e` under which
they have the labels and signs of the list of the line and follow each other as in its cyclic
order. -/
def Marking (e : LineCell K) : Type (u + 1) :=
  {n : {t : SurfaceCell K // e.cell ⊆ t.cell} ≃ Fin e.label.size //
    (∀ t, e.label.sheet (n t) = ⟨t.1.label, sheetSign e t.1⟩) ∧
      ∀ t t', IsNextSheet e t.1 t'.1 → n t' = finRotate _ (n t)}

namespace Marking

variable {e : LineCell K} (m : Marking e)

/-- The numbering of the sheets. -/
def number : {t : SurfaceCell K // e.cell ⊆ t.cell} ≃ Fin e.label.size := m.1

theorem sheet_eq (t) : e.label.sheet (m.number t) = ⟨t.1.label, sheetSign e t.1⟩ := m.2.1 t

theorem next_eq (t t') (h : IsNextSheet e t.1 t'.1) :
    m.number t' = finRotate _ (m.number t) :=
  m.2.2 t t' h

end Marking

end DefectTQFT
