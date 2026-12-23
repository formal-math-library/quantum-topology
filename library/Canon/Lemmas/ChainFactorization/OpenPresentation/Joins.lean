/-
The edges of a list of discs.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.OpenPresentation.StripsDiscs

/-!
# Edges

Each slot of a surface without closed boundaries has an edge or an open boundary. In a composite
there is one more edge for each interval along which two surfaces are glued.

## Main definitions

* `ChainFactorization.CellList.Joins`: an edge joins two slots.

## Main results

* `ChainFactorization.CellList.joins_openGlue_iff`: the edges of a composite.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L}

/-- An edge joins two slots. -/
def Joins (l : CellList α β) (a b : ℕ) : Prop := edge a b ∈ l ∨ edge b a ∈ l

section Surface

variable {l : CellList α β} {a b : ℕ}

/-- The slots that an edge joins are opposite to each other. -/
theorem Joins.opposite_eq (h : l.Joins a b) (hl : l.IsNodal) : l.opposite a = b :=
  h.elim (fun h => (hl.opposite_edge h).1) fun h => (hl.opposite_edge h).2

/-- The slots that an edge joins are different. -/
theorem Joins.ne (h : l.Joins a b) (hl : l.IsNodal) : a ≠ b := by
  have hn {a b : ℕ} (h : edge a b ∈ l) : a ≠ b := by
    simpa [ends] using (List.nodup_flatten.1 hl.nodup_ends).1 _ (List.mem_map_of_mem h)
  exact h.elim hn fun h => (hn h).symm

/-- A slot with an open boundary has no edge. -/
theorem HasEnd.opposite_eq_self {e : Fin α.numOpen ⊕ Fin β.numOpen} (h : l.HasEnd e a)
    (hl : l.IsNodal) : l.opposite a = a := by
  rcases e with o | o
  exacts [hl.opposite_eq_self h rfl, hl.opposite_eq_self h rfl]

/-- A slot has an open boundary or an edge. -/
theorem IsNodal.exists_hasEnd_or_joins (hl : l.IsNodal) (hα : α.numClosed = 0)
    (ha : a ∈ l.slots) : (∃ e, l.HasEnd e a) ∨ ∃ b, l.Joins a b := by
  obtain ⟨x, hx, hax⟩ := hl.exists_end ha
  cases x with
  | edge c c' =>
    obtain rfl | rfl : a = c ∨ a = c' := by simpa [ends] using hax
    exacts [.inr ⟨_, .inl hx⟩, .inr ⟨_, .inr hx⟩]
  | closedIn c => exact (hα ▸ c).elim0
  | openIn o c => exact .inl ⟨.inl o, List.mem_singleton.1 hax ▸ hx⟩
  | openOut o c => exact .inl ⟨.inr o, List.mem_singleton.1 hax ▸ hx⟩
  | _ => exact (List.not_mem_nil hax).elim

/-- A slot without an edge has an open boundary. -/
theorem IsNodal.exists_hasEnd_of_opposite (hl : l.IsNodal) (hα : α.numClosed = 0)
    (ha : a ∈ l.slots) (h : l.opposite a = a) : ∃ e, l.HasEnd e a :=
  (hl.exists_hasEnd_or_joins hα ha).resolve_right fun ⟨_, hb⟩ =>
    hb.ne hl (h.symm.trans (hb.opposite_eq hl))

/-- The next slots of slots. -/
theorem IsNodal.next_mem_slots_iff (hl : l.IsNodal) : l.next a ∈ l.slots ↔ a ∈ l.slots := by
  refine ⟨fun h => ?_, hl.next_mem_slots⟩
  by_contra ha
  exact ha (next_apply_of_notMem ha ▸ h)

/-- A surface without edges is a union of discs. -/
theorem IsNodal.isDiscs (hl : l.IsNodal) (hα : α.numClosed = 0) (he : ∀ a b, edge a b ∉ l)
    {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)}
    (h : ∀ {e e' a}, l.HasEnd e a → l.HasEnd e' (l.next a) → π e = e') :
    l.IsDiscs π (l.filterMap freeLabel) where
  isNodal := hl
  edge_notMem := he
  next_eq e a b ha hb := by
    obtain ⟨e', he'⟩ | ⟨c, hc⟩ := hl.exists_hasEnd_or_joins hα (hl.next_mem_slots (ha.mem_slots hl))
    · rw [h ha he'] at hb
      exact hl.hasEnd_unique he' hb
    · exact (hc.elim (he _ _) (he _ _)).elim
  free := rfl

end Surface

variable {l : CellList α γ} {r : CellList γ β} {u v : ℕ}

/-- The edges of a composite are those of the two lists and one for each interval along which they
are glued. -/
theorem joins_openGlue_iff (hr : r.IsNodal) : (openGlue l r).Joins u v ↔
    (∃ a b, l.Joins a b ∧ u = 2 * a ∧ v = 2 * b) ∨
      (∃ a b, r.Joins a b ∧ u = 2 * a + 1 ∧ v = 2 * b + 1) ∨
        ∃ k a b, l.HasEnd (.inr k) a ∧ r.HasEnd (.inl k) b ∧
          (u = 2 * a ∧ v = 2 * b + 1 ∨ u = 2 * b + 1 ∧ v = 2 * a) := by
  have key (u v : ℕ) : edge u v ∈ openGlue l r ↔
      (∃ a b, edge a b ∈ l ∧ u = 2 * a ∧ v = 2 * b) ∨
        (∃ a b, edge a b ∈ r ∧ u = 2 * a + 1 ∧ v = 2 * b + 1) ∨
          ∃ k a b, openOut k a ∈ l ∧ openIn k b ∈ r ∧ u = 2 * b + 1 ∧ v = 2 * a := by
    rw [mem_openGlue]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
      · cases x <;> simp [glueRightItem] at e
        obtain ⟨rfl, rfl⟩ := e
        exact .inr (.inl ⟨_, _, hx, rfl, rfl⟩)
      · cases x <;> simp [glueLeftItem] at e
        · obtain ⟨rfl, rfl⟩ := e
          exact .inl ⟨_, _, hx, rfl, rfl⟩
        · rename_i k a
          obtain ⟨b, hb, rfl, rfl⟩ := e
          obtain ⟨b', hb', hm⟩ := hr.exists_inSlot k
          obtain rfl := Option.some_injective _ (hb.symm.trans hb')
          exact .inr (.inr ⟨_, _, _, hx, hm, rfl, rfl⟩)
    · rintro (⟨a, b, hx, rfl, rfl⟩ | ⟨a, b, hx, rfl, rfl⟩ | ⟨k, a, b, hx, hb, rfl, rfl⟩)
      · exact .inr ⟨_, hx, rfl⟩
      · exact .inl ⟨_, hx, rfl⟩
      · exact .inr ⟨_, hx, by rw [glueLeftItem, hr.inSlot_eq hb]; rfl⟩
  rw [Joins, key, key]
  constructor
  · rintro ((⟨a, b, h, h'⟩ | ⟨a, b, h, h'⟩ | ⟨k, a, b, h, h', h''⟩) |
      (⟨a, b, h, h'⟩ | ⟨a, b, h, h'⟩ | ⟨k, a, b, h, h', h''⟩))
    exacts [.inl ⟨a, b, .inl h, h'⟩, .inr (.inl ⟨a, b, .inl h, h'⟩),
      .inr (.inr ⟨k, a, b, h, h', .inr h''⟩), .inl ⟨b, a, .inr h, h'.symm⟩,
      .inr (.inl ⟨b, a, .inr h, h'.symm⟩), .inr (.inr ⟨k, a, b, h, h', .inl h''.symm⟩)]
  · rintro (⟨a, b, h | h, h'⟩ | ⟨a, b, h | h, h'⟩ | ⟨k, a, b, h, h', h'' | h''⟩)
    exacts [.inl (.inl ⟨a, b, h, h'⟩), .inr (.inl ⟨b, a, h, h'.symm⟩),
      .inl (.inr (.inl ⟨a, b, h, h'⟩)), .inr (.inr (.inl ⟨b, a, h, h'.symm⟩)),
      .inr (.inr (.inr ⟨k, a, b, h, h', h''.symm⟩)), .inl (.inr (.inr ⟨k, a, b, h, h', h''⟩))]

/-- The open boundaries of a composite sit at slots of the two lists. -/
theorem HasEnd.of_openGlue {e : Fin α.numOpen ⊕ Fin β.numOpen} (h : (openGlue l r).HasEnd e u) :
    (∃ o a, e = .inl o ∧ l.HasEnd (.inl o) a ∧ u = 2 * a) ∨
      ∃ o a, e = .inr o ∧ r.HasEnd (.inr o) a ∧ u = 2 * a + 1 := by
  rcases e with o | o <;> obtain ⟨x, hx, e⟩ | ⟨x, hx, e⟩ := mem_openGlue.1 h <;>
    cases x <;> simp [glueRightItem, glueLeftItem] at e <;> obtain ⟨rfl, rfl⟩ := e
  exacts [.inl ⟨_, _, rfl, hx, rfl⟩, .inr ⟨_, _, rfl, hx, rfl⟩]

end ChainFactorization.CellList
