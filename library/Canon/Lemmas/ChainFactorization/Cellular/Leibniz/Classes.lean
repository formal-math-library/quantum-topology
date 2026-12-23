/-
The degenerations of a list with an annulus inserted along a circle, by classes.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Cuts
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Normal

/-!
# The classes of degenerations of a glued list

A degeneration of a list into which an annulus has been inserted along a circle is one of three
kinds.  It comes from a degeneration of the list before, or from a node at a slot with only new
slots on one side, which is a degeneration of the annulus away from its marked point, or from a
node that leaves one old slot on the small side; the last cancel in pairs except at the mark,
where they are the degenerations of the annulus around its marked point.

* `ChainFactorization.IsSplitGlue`: the hypotheses on the list and the circle.
* `ChainFactorization.regularTerm`, `nodeTerm`, `pairTerm`: the three kinds, in normalised values.
-/

universe u v w

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M]

/-- An annulus, the circle `C` of a closed incoming boundary off it and the other items `R` form a
well formed list without the slots `0` and `1`. -/
structure IsSplitGlue (e : W) (first : ℕ × Option L) (rest : List (ℕ × Option L)) (ci : CI)
    (s : ℕ) (R : List (CellItem L W CI OI OO)) (C : List ℕ) : Prop where
  wellFormed : IsWellFormed (withCircle e first rest ci s R)
  circle : IsCircleList (boundaryStep (withCircle e first rest ci s R)) s C
  disjoint : ∀ x ∈ C, x ∉ (first :: rest).map Prod.fst
  two_le : ∀ a ∈ itemSlots (withCircle e first rest ci s R), 2 ≤ a

/-- A filling of the circle is an insertion. -/
theorem IsSplitGlue.insertion {e : W} {first : ℕ × Option L} {rest : List (ℕ × Option L)}
    {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}
    (h : IsSplitGlue e first rest ci s R C) {room : ℕ → Bool}
    {bl : List (ℕ × List (ℕ × Option L))} (hbl : bl ∈ fillings room C rest) :
    IsCircleInsertion e first rest ci s R bl := by
  obtain ⟨hk, hf, -⟩ := mem_fillings.1 hbl
  exact ⟨h.wellFormed, hk ▸ h.circle, hf, hk ▸ h.disjoint⟩

/-- The room of the old slots, and of the two new ones. -/
def splitRoom (R : List (CellItem L W CI OI OO)) (x : ℕ) : Bool := decide (x < 2) || hasRoom R x

/-- The slots of the components with room. -/
def stableSlots (R : List (CellItem L W CI OI OO)) : List ℕ :=
  ((R.filter CellItem.isStable).flatMap CellItem.word).map Prod.fst

variable (K) (d : ℤ)

/-- The value at the opened filling `bl` of the split list `items`, `D` the word of the new disc,
which has to have room. -/
def classValue (F : List (CellItem L W CI OI OO) → M) (s : ℕ) (first : ℕ × Option L)
    (D : List (ℕ × Option L)) (items : List (CellItem L W CI OI OO))
    (bl : List (ℕ × List (ℕ × Option L))) : M :=
  if 3 ≤ (D.flatMap (expandSlot s first bl)).length then
    normalValue K d F (insertCircle s first bl items) else 0

open Classical in
/-- The degenerations that come from degenerations of the item between `pre` and `post`. -/
noncomputable def regularTerm (F : List (CellItem L W CI OI OO) → M) (s : ℕ) (first : ℕ × Option L)
    (bl : List (ℕ × List (ℕ × Option L))) (pre : List (CellItem L W CI OI OO)) :
    CellItem L W CI OI OO → List (CellItem L W CI OI OO) → M
  | .disc w, post => cutSum (fun P B R => if CutCond (2 ≤ ·) P B R then
      openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
        normalValue K d F (insertCircle s first bl₂
          (splitAtEnd pre post (cutItems disc 0 1 P B R)))) bl else 0) w
  | .annulus c w, post =>
    cutSum (fun P B R => if CutCond (fun _ => True) P B R then
      openSum (lastSlot P) 1 (openSum (lastSlot ((1, lastBrane P) :: B)) 0 fun bl₂ =>
        normalValue K d F (insertCircle s first bl₂
          (splitAtEnd pre post (cutItems (annulus c) 0 1 P B R)))) bl else 0) w +
    cutSum (fun P B R => if WrapCond P B R then
      openSum (lastSlot P) 0 (openSum (lastSlot ((0, lastBrane P) :: B)) 1 fun bl₂ =>
        normalValue K d F (insertCircle s first bl₂
          (splitAtEnd pre post (wrapItems c 0 1 P B R)))) bl else 0) w
  | _, _ => 0

/-- The items with a node after the slot `k`, the new disc having no old slot. -/
def nodeItems (R : List (CellItem L W CI OI OO)) (k : ℕ) : List (CellItem L W CI OI OO) :=
  R.map (CellItem.modifyWord (List.flatMap fun z => if z.1 = k then [z, (0, none)] else [z])) ++
    [.disc [(1, none)], .edge 0 1]

/-- The degenerations at a node after `k` with only inserted slots on the new disc. -/
def nodeTerm (F : List (CellItem L W CI OI OO) → M) (s : ℕ) (first : ℕ × Option L)
    (R : List (CellItem L W CI OI OO)) (k : ℕ) (bl : List (ℕ × List (ℕ × Option L))) : M :=
  openSum k 1 (openSum 1 0 (classValue K d F s first [(1, none)] (nodeItems R k))) bl

/-- The new disc of a node that takes the old slot `x` along. -/
def pairDisc (R : List (CellItem L W CI OI OO)) (x : ℕ) : List (ℕ × Option L) :=
  [(x, braneAfter R x), (1, braneBefore R x)]

/-- The items with a node in the place of the slot `x`. -/
def pairItems (R : List (CellItem L W CI OI OO)) (x : ℕ) : List (CellItem L W CI OI OO) :=
  R.map (CellItem.modifyWord (List.map fun z => if z.1 = x then (0, z.2) else z)) ++
    [.disc (pairDisc R x), .edge 0 1]

/-- The degenerations at a node that takes the one old slot `x` along, inserted slots coming from
the blocks before and at `x`. -/
def pairTerm (F : List (CellItem L W CI OI OO) → M) (s : ℕ) (first : ℕ × Option L)
    (R : List (CellItem L W CI OI OO)) (x : ℕ) (bl : List (ℕ × List (ℕ × Option L))) : M :=
  openSum ((nextSlot R).symm x) 1
    (openSum x 0 (classValue K d F s first (pairDisc R x) (pairItems R x))) bl

end ChainFactorization
