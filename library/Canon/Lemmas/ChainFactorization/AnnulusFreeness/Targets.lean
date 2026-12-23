/-
The generating annuli and their units.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Cut
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitCells

/-!
# Generators of the annulus bimodule

The generator of a non-empty word of branes at each circle of `β` consists of the standard annuli,
their slots at the incoming intervals of the corners, and of strips at the open boundaries.  Its
units sit at the corners other than the first with equal branes on both sides; they are listed by
the circles and along each circle.

* `ChainFactorization.CellList.Words`: the indices of generators.
* `ChainFactorization.CellList.genCell`: the generator.
* `ChainFactorization.CellList.unitCorners`: the corners carrying units.
-/

universe u

namespace ChainFactorization.CellList

variable {L : Type u} (β : OpenClosedBoundary L)

/-- The indices of generators: a non-empty word of branes at each circle. -/
abbrev Words : Type u := {w : Fin β.numClosed → List L // ∀ c, w c ≠ []}

variable {β} (w : Fin β.numClosed → List L)

/-- The strips of a generator, at the open boundaries. -/
def genStrips : List (Strip (cutBoundary β w) β) :=
  (List.finRange β.numOpen).map fun o => (cutSlot β w (.inl o), o,
    β.numOpen + ∑ c, (w c).length + 2 * o.val, β.numOpen + ∑ c, (w c).length + 2 * o.val + 1)

/-- The annuli of a generator with their incoming intervals, each interval at its own slot. -/
def genAnnuli : CellList (cutBoundary β w) β :=
  ((List.finRange β.numClosed).map fun c => .annulus c ((List.finRange (w c).length).map fun k =>
    ((cutSlot β w (.inr ⟨c, k⟩)).val, some ((w c).get k)))) ++
  (List.finRange β.numClosed).flatMap fun c => (List.finRange (w c).length).map fun k =>
    .openIn (cutSlot β w (.inr ⟨c, k⟩)) (cutSlot β w (.inr ⟨c, k⟩)).val

/-- **The generator** of the words `w`. -/
def genCell : CellList (cutBoundary β w) β :=
  genAnnuli w ++ (genStrips w).flatMap stripItems

/-- The corner after one of a cyclic word. -/
def nextCorner {n : ℕ} (k : Fin n) : Fin n := finRotate n k

open Classical in
/-- The corners at which there are units, in their order: not the first of a circle, with equal
branes on both sides. -/
noncomputable def unitCorners : List (Σ c : Fin β.numClosed, Fin (w c).length) :=
  (List.finRange β.numClosed).flatMap fun c =>
    ((List.finRange (w c).length).filter fun k =>
      decide (k.val ≠ 0 ∧ (w c).get (prevCorner k) = (w c).get k)).map (Sigma.mk c)

/-- The interval of a corner that carries the unit number `j`. -/
noncomputable abbrev unitSlot (j : Fin (unitCorners w).length) : Fin (cutBoundary β w).numOpen :=
  cutSlot β w (.inr ((unitCorners w).get j))

/-- The interval of the corner after it. -/
noncomputable abbrev mergeSlot (j : Fin (unitCorners w).length) : Fin (cutBoundary β w).numOpen :=
  cutSlot β w (.inr ⟨((unitCorners w).get j).1, nextCorner ((unitCorners w).get j).2⟩)

theorem mem_unitCorners {z : Σ c : Fin β.numClosed, Fin (w c).length} :
    z ∈ unitCorners w ↔ z.2.val ≠ 0 ∧ (w z.1).get (prevCorner z.2) = (w z.1).get z.2 := by
  obtain ⟨c, k⟩ := z
  constructor
  · intro h
    obtain ⟨c', -, hc⟩ := List.mem_flatMap.1 h
    obtain ⟨k', hk', e⟩ := List.mem_map.1 hc
    cases e
    simpa using hk'
  · intro h
    exact List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨k, by simpa using h, rfl⟩⟩

/-- A corner other than the first differs from the one after it. -/
theorem nextCorner_ne {n : ℕ} {k : Fin n} (hk : k.val ≠ 0) : nextCorner k ≠ k := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    intro e
    have := congrArg Fin.val e
    simp only [nextCorner, finRotate_apply, Fin.val_add_one] at this
    split_ifs at this with h <;> omega

theorem mergeSlot_ne_unitSlot (j : Fin (unitCorners w).length) : mergeSlot w j ≠ unitSlot w j := by
  have key : ∀ z : Σ c : Fin β.numClosed, Fin (w c).length, z.2.val ≠ 0 →
      cutSlot β w (.inr ⟨z.1, nextCorner z.2⟩) ≠ cutSlot β w (.inr z) := by
    rintro ⟨c, k⟩ hk e
    exact nextCorner_ne hk (eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((cutSlot β w).injective e))).2)
  exact key _ ((mem_unitCorners w).1 (List.get_mem (unitCorners w) j)).1

end ChainFactorization.CellList
