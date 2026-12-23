import Canon.CobordismLow.DimensionOne.Proofs.Lists.Pairing

/-!
# The parents of a stage

The parents of the stage with weight `n`, `c + 1` slabs and first slab `a` are core words over
`c + 2` levels that start upwards and turn in slab `a` first.  A component of this stage has the
core of exactly one parent or of its child.

## Main definitions

* `CobordismLow.DimensionOne.Cells.Parent n c a`: the parents of a stage.
* `CobordismLow.DimensionOne.Cells.Parent.list`, `Parent.child`: their component and child.

## Main results

* `CobordismLow.DimensionOne.Cells.Parent.exists_of_stage`: components of the stage.
* `CobordismLow.DimensionOne.Cells.Parent.eq_of_core`: parents and children are told apart.
-/

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {α : Type*} {k n c a : ℕ}

/-- The parents of a stage, as lists of turns. -/
abbrev Parent (n c a : ℕ) : Type :=
  {t : List ℕ // IsCoreWord (c + 1) (true, t) ∧ IsParentWord (true, t) ∧
    wordStage true t = mkStage n (c + 1) a}

namespace Parent

variable (p : Parent n c a)

/-- A parent turns first in slab `a`, which it uses once, and turns `n` times in all. -/
theorem exists_cons : ∃ r, p.1 = a :: r ∧ a ∉ r ∧ r ≠ [] ∧ r.length + 1 = n := by
  obtain ⟨t, hcore, hpar, hst⟩ := p
  cases t with
  | nil => exact hpar.elim
  | cons x r =>
    obtain ⟨-, hx, hr⟩ := hpar
    simp only [wordStage, if_true, if_neg hx, hcore.rank_eq (s := x) (by simp),
      mkStage_inj] at hst
    obtain ⟨hn, -, rfl⟩ := hst
    exact ⟨r, rfl, hx, hr, hn⟩

/-- A parent turns at least twice. -/
theorem two_le (p : Parent n c a) : 2 ≤ n := by
  obtain ⟨r, -, -, hr, rfl⟩ := p.exists_cons
  have := List.length_pos_iff.2 hr
  omega

/-- The first slab is inner. -/
theorem one_le_and_le (p : Parent n c a) : 1 ≤ a ∧ a ≤ c + 1 := by
  obtain ⟨r, hp, -, -, -⟩ := p.exists_cons
  exact p.2.1.1.mem_bounds (s := a) (by simp [hp])

/-- The component of a parent. -/
def list : List (Crossing (c + 1) Unit) :=
  word (c + 1) true p.1

/-- The component of a parent starts upwards and has the turns of the parent. -/
theorem list_spec : IsList p.list ∧ startsUp p.list = true ∧ turns p.list = p.1 :=
  word_spec p.2.1.1

/-- The child of a parent. -/
def child : Bool × List ℕ :=
  childWord (true, p.1)

/-- An inner parent has a child which starts upwards and turns as often. -/
theorem child_of_le (ha : a ≤ c) :
    p.child = (true, p.1.map fun y ↦ if a < y then y - 1 else y) := by
  obtain ⟨r, hp, -, -, -⟩ := p.exists_cons
  have hcard : p.1.toFinset.card = c + 1 := p.2.1.card_eq
  rw [hp] at hcard
  simp only [child, hp, childWord, hcard, if_pos (show a < c + 1 by omega)]

/-- An outer parent has a child which starts downwards with the later turns. -/
theorem child_of_lt (ha : c < a) : ∃ r, p.1 = a :: r ∧ p.child = (false, r) := by
  obtain ⟨r, hp, -, -, -⟩ := p.exists_cons
  have hcard : p.1.toFinset.card = c + 1 := p.2.1.card_eq
  rw [hp] at hcard
  exact ⟨r, hp, by simp only [child, hp, childWord, hcard,
    if_neg (show ¬ a < c + 1 by omega)]⟩

/-- The child of a parent is not a parent. -/
theorem not_isParentWord_child : ¬ IsParentWord p.child :=
  (childWord_spec p.2.1 p.2.2.1).2.2.1

/-- Parents and children of distinct parents differ. -/
theorem eq_of_core {p q : Parent n c a} {w : Bool × List ℕ} (hp : w = (true, p.1) ∨ w = p.child)
    (hq : w = (true, q.1) ∨ w = q.child) : p = q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact Subtype.ext (congrArg Prod.snd (hp.symm.trans hq))
  · exact absurd (hq.symm.trans hp ▸ p.2.2.1) q.not_isParentWord_child
  · exact absurd (hp.symm.trans hq ▸ q.2.2.1) p.not_isParentWord_child
  · have h₁ := (childWord_spec p.2.1 p.2.2.1).2.2.2.1
    rw [show childWord (true, p.1) = childWord (true, q.1) from hp.symm.trans hq,
      (childWord_spec q.2.1 q.2.2.1).2.2.2.1] at h₁
    exact Subtype.ext (congrArg Prod.snd h₁).symm

/-- A parent core of the stage is a parent of the stage. -/
theorem exists_of_word {w : Bool × List ℕ} (hw : IsCoreWord k w) (hp : IsParentWord w)
    (hs : wordStage w.1 w.2 = mkStage n (c + 1) a) :
    ∃ p : Parent n c a, w = (true, p.1) := by
  obtain ⟨up, _ | ⟨x, r⟩⟩ := w
  · exact hp.elim
  obtain ⟨rfl, hx, -⟩ := id hp
  have hk : k = c + 1 := by
    have hcard : (x :: r).toFinset.card = k := hw.card_eq
    simp only [wordStage, if_true, if_neg hx, mkStage_inj, hcard] at hs
    exact hs.2.1
  subst hk
  exact ⟨⟨_, hw, hp, hs⟩, rfl⟩

/-- A component of the stage has the core of a parent or of the child of one. -/
theorem exists_of_stage (hn : 2 ≤ n) {l : List (Crossing k α)} (hl : IsList l)
    (hs : stage l = mkStage n (c + 1) a) :
    ∃ p : Parent n c a, core l = (true, p.1) ∨ core l = p.child := by
  have hw : wordStage (core l).1 (core l).2 = mkStage n (c + 1) a := by
    rw [← hs]
    exact wordStage_map (rank_mono _) (injOn_rank _) _
  rcases core_cases (isCoreWord_core hl) with ⟨-, h⟩ | ⟨-, h⟩ | h | ⟨h₁, h₂, h₃⟩
  · rw [h, wordStage, mkStage_inj] at hw
    omega
  · rw [h] at hw
    simp only [wordStage, if_true, List.not_mem_nil, if_false, mkStage_inj, List.length_nil] at hw
    omega
  · obtain ⟨p, hp⟩ := exists_of_word (isCoreWord_core hl) h hw
    exact ⟨p, Or.inl hp⟩
  · obtain ⟨p, hp⟩ := exists_of_word (n := n) (c := c) (a := a) h₂ h₁ (by
      rw [← (childWord_spec h₂ h₁).2.2.2.2, h₃]
      exact hw)
    exact ⟨p, Or.inr (by rw [child, ← hp, h₃])⟩

end Parent

end CobordismLow.DimensionOne.Cells
