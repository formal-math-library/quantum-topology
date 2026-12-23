/-
Cutting off the annuli of a cell and grafting them back.
-/
import Canon.ChainFactorization.SurfaceCells
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cutting annuli off a cell

A cell with open incoming boundary and `C` outgoing circles is cut along all slots of its annuli.
For a word `w c` of branes at each circle, what remains is a cell without circles whose outgoing
boundary is that of the cell followed by one interval for each corner of a word; grafting puts
standard annuli back at these intervals.  This is the generators and relations description of the
bimodule of annuli (Costello, Theorem 6.2.4) at the level of cells.

* `ChainFactorization.CellList.cutBoundary`: the target of the open part.
* `ChainFactorization.CellList.cut`: the open part of a cell.
* `ChainFactorization.CellList.cutSign`: the sign of moving the annuli to the front, in order.
* `ChainFactorization.CellList.graft`: the cell made of an open part and standard annuli.
* `ChainFactorization.CellList.degree_graft`: the degree of a graft.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- The slots of the open part: the open boundaries and the corners of the words. -/
def cutSlot (β : OpenClosedBoundary L) (w : Fin β.numClosed → List L) :
    Fin β.numOpen ⊕ (Σ c, Fin (w c).length) ≃ Fin (β.numOpen + ∑ c, (w c).length) :=
  (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv

/-- The corner before one of a cyclic word. -/
def prevCorner {n : ℕ} (k : Fin n) : Fin n := (finRotate n).symm k

/-- The target of the open part: the open boundaries of `β` and, for each corner of a word, the
interval from the brane before it to its own. -/
abbrev cutBoundary (β : OpenClosedBoundary L) (w : Fin β.numClosed → List L) :
    OpenClosedBoundary L where
  numClosed := 0
  numOpen := β.numOpen + ∑ c, (w c).length
  src j := Sum.elim β.src (fun z => (w z.1).get (prevCorner z.2)) ((cutSlot β w).symm j)
  tgt j := Sum.elim β.tgt (fun z => (w z.1).get z.2) ((cutSlot β w).symm j)

/-- The two items that replace the slot `a` at the corner `k` of the annulus `c`: a strip and an
outgoing boundary. -/
def cornerStrip (w : Fin β.numClosed → List L) (c : Fin β.numClosed) (k : Fin (w c).length)
    (a : ℕ) : CellList α (cutBoundary β w) :=
  [.disc [(2 * a + 1, some ((w c).get (prevCorner k))), (2 * a, some ((w c).get k))],
    .openOut (cutSlot β w (.inr ⟨c, k⟩)) (2 * a + 1)]

/-- An item of the open part: an annulus becomes strips, other items keep their slots, doubled. -/
def cutItem (w : Fin β.numClosed → List L) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      CellList α (cutBoundary β w)
  | .freeDisc l => [.freeDisc l]
  | .disc v => [.disc (v.map (Prod.map (2 * ·) id))]
  | .annulus c v => (List.finRange (w c).length).flatMap fun k =>
      match v[k.val]? with
      | some z => cornerStrip w c k z.1
      | none => []
  | .edge a b => [.edge (2 * a) (2 * b)]
  | .closedIn c a => [.closedIn c (2 * a)]
  | .openIn o a => [.openIn o (2 * a)]
  | .openOut o a => [.openOut (cutSlot β w (.inl o)) (2 * a)]

/-- The open part of a cell. -/
def cut (w : Fin β.numClosed → List L) (l : CellList α β) : CellList α (cutBoundary β w) :=
  l.flatMap (cutItem w)

/-- The circles of the cell carry the words `w`. -/
def HasWords (w : Fin β.numClosed → List L) (l : CellList α β) : Prop :=
  ∀ c v, CellItem.annulus c v ∈ l → v.map Prod.snd = (w c).map some

/-- The place of an item in the normal order: annuli first, by their circles. -/
def cutRank : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) → ℕ
  | .annulus c _ => c
  | _ => β.numClosed

/-- The exponent of the sign of moving the annuli to the front, in the order of the circles. -/
def cutSign (d : ℤ) : CellList α β → ℤ
  | [] => 0
  | x :: l => x.degree d *
      ((l.filter fun y => decide (cutRank y < cutRank x)).map (CellItem.degree d)).sum + cutSign d l

/-- The slot of a standard annulus at an interval of the open part. -/
def graftSlot {n : ℕ} (j : Fin n) : ℕ := 2 * j.val + 1

/-- The standard annuli, in the order of the circles. -/
def graftAnnuli (w : Fin β.numClosed → List L) : CellList α β :=
  (List.finRange β.numClosed).map fun c => .annulus c ((List.finRange (w c).length).map fun k =>
    (graftSlot (cutSlot β w (.inr ⟨c, k⟩)), some ((w c).get k)))

/-- An item of the open part inside the grafted cell: a boundary at a corner becomes an edge. -/
def graftItem (w : Fin β.numClosed → List L) :
    CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen) (Fin (β.numOpen + ∑ c, (w c).length)) →
      CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)
  | .freeDisc l => .freeDisc l
  | .disc v => .disc (v.map (Prod.map (2 * ·) id))
  | .annulus c _ => c.elim0
  | .edge a b => .edge (2 * a) (2 * b)
  | .closedIn c a => .closedIn c (2 * a)
  | .openIn o a => .openIn o (2 * a)
  | .openOut j a =>
    match (cutSlot β w).symm j with
    | .inl o => .openOut o (2 * a)
    | .inr _ => .edge (graftSlot j) (2 * a)

/-- The standard annuli with the open part grafted onto them. -/
def graft (w : Fin β.numClosed → List L) (m : CellList α (cutBoundary β w)) : CellList α β :=
  graftAnnuli w ++ m.map (graftItem w)

/-- The degree of the circles of word `w`. -/
def wordDegree (w : Fin β.numClosed → List L) : ℤ := ∑ c, (((w c).length : ℤ) - 1)

/-- The items coming from a slot at a corner have degree zero together. -/
theorem degree_cornerStrip (d : ℤ) (w : Fin β.numClosed → List L) (c : Fin β.numClosed)
    (k : Fin (w c).length) (a : ℕ) : (cornerStrip (α := α) w c k a).degree d = 0 := by
  simp [cornerStrip, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]

/-- Cutting an item keeps its degree, except for the circle of an annulus. -/
theorem degree_cutItem (d : ℤ) (w : Fin β.numClosed → List L)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    (cutItem w x).degree d = if x.annulusIndex.isSome then 0 else x.degree d := by
  cases x with
  | annulus c v =>
    simp only [cutItem, CellItem.annulusIndex, Option.isSome_some, if_true, CellList.degree,
      List.map_flatMap]
    rw [List.flatMap_def, List.sum_flatten, List.map_map]
    refine List.sum_eq_zero fun s hs => ?_
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
    simp only [Function.comp_apply]
    cases v[k.val]? with
    | none => simp
    | some z => exact degree_cornerStrip d w c k z.1
  | disc v => simp [cutItem, CellList.degree, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, CellItem.annulusIndex]
  | _ => simp [cutItem, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount,
        CellItem.annulusIndex]

/-- Grafting adds the degree of the circles. -/
theorem degree_graft (d : ℤ) (w : Fin β.numClosed → List L) (m : CellList α (cutBoundary β w)) :
    (graft w m).degree d = wordDegree w + m.degree d := by
  simp only [CellList.degree, graft, graftAnnuli, List.map_append, List.sum_append, List.map_map]
  congr 1
  · rw [wordDegree]
    refine (congrArg List.sum (List.map_congr_left fun c _ => ?_)).trans (Fin.sum_univ_def _).symm
    simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
  · refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    cases x with
    | annulus c v => exact c.elim0
    | openOut j a =>
      simp only [Function.comp_apply, graftItem]
      split <;> simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]
    | disc v => simp [Function.comp_apply, graftItem, CellItem.degree, CellItem.cellDim,
          CellItem.detCount]
    | _ => simp [Function.comp_apply, graftItem, CellItem.degree, CellItem.cellDim,
          CellItem.detCount]

end ChainFactorization.CellList
