/-
Three cells side by side, as one list of items.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueStates

/-!
# Three composable cells in one list

For cells from `α` to `β` to `γ` to `δ` the slots of the third are odd, those of the second are
twice an odd number and those of the first are multiples of four, as in gluing the first two and
then the third.  With the open boundaries joined, this one list holds the circles of the closed
boundaries of `β` and `γ`, and either way of bracketing glues the circles of one object and then
those of the other.

* `ChainFactorization.CellList.tripleList`: the list.
* `ChainFactorization.CellList.circleLeft`, `circleRight`: its circles at `β` and at `γ`.
* `ChainFactorization.CellList.lowerTriple`: forgetting the glued boundaries.
-/

universe u

namespace ChainFactorization

namespace CellList

open CellItem

variable {L : Type u} {α β γ δ : OpenClosedBoundary L}

/-- Items of three composable cells, the glued boundaries of `β` beside the outer ones and those
of `γ` last. -/
abbrev TripleItem (α β γ δ : OpenClosedBoundary L) : Type u :=
  CellItem L ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
    ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
    ((Fin α.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)
    ((Fin δ.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)

variable (α δ) in
/-- The circle of a closed boundary between the first and the second cell. -/
def circleLeft (c : Fin β.numClosed) :
    ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) ×
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) :=
  (.inl (.inr c), .inl (.inr c))

variable (α β δ) in
/-- The circle of a closed boundary between the second and the third cell. -/
def circleRight (c : Fin γ.numClosed) :
    ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) ×
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) :=
  (.inr c, .inr c)

variable (α) in
/-- The first two cells in the list, `s` giving the slots of the boundaries between the last two. -/
def embedPairLeft (s : CellList γ δ) :
    PairEmbedding α β γ ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)
      ((Fin δ.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen) where
  slot := (2 * ·)
  annulus := Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  closed := Sum.inl
  openIn := Sum.elim (fun o => some (.inl (.inl o))) fun _ => none
  openOut := Sum.elim (fun o => (inSlot s o).map fun a => .inr (2 * a + 1)) fun _ => none
  slot_injective a b h := by simpa using h
  annulus_injective := by rintro (a | a) (b | b) h <;> simp_all
  closed_injective := Sum.inl_injective

variable (α β) in
/-- A composite of the first two cells and the third in the list. -/
def embedComposite (s : CellList γ δ) :
    PairEmbedding α γ δ ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)
      ((Fin δ.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen) where
  slot := id
  annulus := Sum.map Sum.inl id
  closed := Sum.map Sum.inl id
  openIn := Sum.elim (fun o => some (.inl (.inl o))) fun _ => none
  openOut := Sum.elim (fun o => some (.inl (.inl (.inl o)))) fun o =>
    (inSlot s o).map fun a => .inr (2 * a + 1)
  slot_injective := Function.injective_id
  annulus_injective := Sum.inl_injective.sumMap Function.injective_id
  closed_injective := Sum.inl_injective.sumMap Function.injective_id

/-- Three cells in one list, the third in front, the open boundaries between them joined. -/
def tripleList (l : CellList α β) (r : CellList β γ) (s : CellList γ δ) :
    List (TripleItem α β γ δ) :=
  (pairList ([] : CellList α γ) s).filterMap (embedComposite α β s).item ++
    (joinOpen (pairList l r)).filterMap (embedPairLeft α s).item

/-- Forget the glued boundaries. -/
def lowerTriple : TripleItem α β γ δ →
    Option (CellItem L (Fin δ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin δ.numOpen))
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc w)
  | .annulus (.inl (.inl c)) w => some (.annulus c w)
  | .edge a b => some (.edge a b)
  | .closedIn (.inl (.inl c)) a => some (.closedIn c a)
  | .openIn (.inl (.inl o)) a => some (.openIn o a)
  | .openOut (.inl (.inl o)) a => some (.openOut o a)
  | _ => none

end CellList

end ChainFactorization
