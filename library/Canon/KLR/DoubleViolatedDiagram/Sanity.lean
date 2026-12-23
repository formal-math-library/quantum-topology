/-
Tests for violated double Stendhal diagrams.
-/
import Canon.KLR.DoubleViolatedDiagram
import Canon.Lemmas.RootSystem.SlTwoMatrixDatum

/-!
# Black ends at the start of horizontal lines in stacks of slices

* The property that one of the horizontal lines between the slices of a stack, or its bottom or
  top, starts with a black end: the moves of planar isotopy keep this property.
-/

namespace KLR.DoubleViolatedDiagramSanity

universe u v w

open DoubleStendhalDiagram

section General

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

theorem startsBlack_cons (x : Letter D) (r : List (Letter D)) :
    StartsBlack (x :: r) ↔ x.isLeft := by
  constructor
  · rintro ⟨i, up, r', h⟩
    rw [(List.cons.inj h).1]
    rfl
  · intro h
    cases x with
    | inl x => exact ⟨x.1, x.2, r, rfl⟩
    | inr μ => cases h

theorem not_startsBlack_nil : ¬ StartsBlack ([] : List (Letter D)) := by
  rintro ⟨i, up, r, h⟩
  exact List.cons_ne_nil _ _ h.symm

/-- No line of the stack `w` above the ends `s` starts with a black end. -/
def Clean (w : List (Piece D)) (s : List (Letter D)) : Prop :=
  ¬ StartsBlack s ∧ ∀ p ∈ w, ¬ StartsBlack p.top

theorem clean_append (w w' : List (Piece D)) (s : List (Letter D)) :
    Clean (w ++ w') s ↔ (∀ p ∈ w, ¬ StartsBlack p.top) ∧ Clean w' s := by
  unfold Clean
  rw [List.forall_mem_append]
  exact and_left_comm

theorem isStack_append_iff' (w w' : List (Piece D)) (s u : List (Letter D)) :
    IsStack (w ++ w') s u ↔ ∃ t, IsStack w t u ∧ IsStack w' s t :=
  isStack_append_iff w w' s u

/-- A list of slices has only one possible top for a given bottom. -/
theorem top_unique {w : List (Piece D)} {s t t' : List (Letter D)} (h : IsStack w s t)
    (h' : IsStack w s t') : t = t' := by
  cases w with
  | nil => exact (show s = t from h).symm.trans (show s = t' from h')
  | cons p w => exact h.2.1.symm.trans h'.2.1

/-- A list of slices has only one possible bottom for a given top. -/
theorem bottom_unique {w : List (Piece D)} {m m' t : List (Letter D)} (h : IsStack w m t)
    (h' : IsStack w m' t) : m = m' := by
  induction w generalizing t with
  | nil => exact (show m = t from h).trans (show m' = t from h').symm
  | cons p w ih => exact ih h.2.2 h'.2.2

/-- The top of a clean stack does not start with a black end. -/
theorem Clean.top {w : List (Piece D)} {s t : List (Letter D)} (hc : Clean w s)
    (h : IsStack w s t) : ¬ StartsBlack t := by
  cases w with
  | nil => rw [← show s = t from h]; exact hc.1
  | cons p w => rw [← h.2.1]; exact hc.2 p (List.mem_cons_self ..)

/-- A move of planar isotopy keeps the property that no line starts with a black end. -/
theorem clean_exchange {p q : List (Piece D)} (hpq : Exchange p q) {m t : List (Letter D)}
    (hp : IsStack p m t) (hq : IsStack q m t) : Clean p m ↔ Clean q m := by
  rcases hpq with ⟨u, n, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
      ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩ |
      ⟨u, v, i, up, c, rfl, rfl⟩
  · obtain ⟨hg, -, -, -, hm⟩ := hp
    rw [← show Piece.bottom (u ++ g.bottom ++ n, g', v) = m from hm.symm]
    cases u with
    | cons x u => simp [Clean, Piece.top, Piece.bottom, startsBlack_cons]
    | nil =>
      rcases g with x | ⟨x, y⟩ | x | x
      · simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, startsBlack_cons]
      · cases x <;> cases y <;>
          simp_all [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, startsBlack_cons,
            Gen.IsValid]
      · simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, startsBlack_cons]
      · simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, startsBlack_cons]
  · have hmt : m = t := hq
    obtain ⟨-, ht, -⟩ := hp
    subst hmt
    subst ht
    cases u <;> simp [Clean, Piece.top, Gen.top, capG, cupG, black,
      startsBlack_cons]
  · have hmt : m = t := hq
    obtain ⟨-, ht, -⟩ := hp
    subst hmt
    subst ht
    cases u <;> simp [Clean, Piece.top, Gen.top, capG, cupG, black,
      startsBlack_cons]
  · obtain ⟨-, -, -, -, hm⟩ := hp
    subst hm
    cases u <;> simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, capG, dotG, black,
      startsBlack_cons]
  · obtain ⟨-, -, -, -, hm⟩ := hp
    subst hm
    cases u <;> simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, cupG, dotG, black,
      startsBlack_cons]
  · obtain ⟨-, -, -, -, hm⟩ := hp
    subst hm
    cases u <;> simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, capG, crossG, black,
      startsBlack_cons]
  · obtain ⟨-, -, -, -, hm⟩ := hp
    subst hm
    cases u <;> simp [Clean, Piece.top, Piece.bottom, Gen.top, Gen.bottom, cupG, crossG, black,
      startsBlack_cons]

/-- A move of planar isotopy between stacks keeps the property that no line starts black. -/
theorem clean_slide {w w' : List (Piece D)} {s t : List (Letter D)} (h : Slide w w')
    (hw : IsStack w s t) (hw' : IsStack w' s t) : Clean w s ↔ Clean w' s := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  obtain ⟨m₂, hap, hb⟩ := (isStack_append_iff' _ _ _ _).1 hw
  obtain ⟨m₂', haq, hb'⟩ := (isStack_append_iff' _ _ _ _).1 hw'
  obtain ⟨m₁, ha, hp⟩ := (isStack_append_iff' _ _ _ _).1 hap
  obtain ⟨m₁', ha', hq⟩ := (isStack_append_iff' _ _ _ _).1 haq
  obtain rfl := bottom_unique ha ha'
  obtain rfl := top_unique hb hb'
  have hloc := clean_exchange hpq hp hq
  rw [List.append_assoc, List.append_assoc, clean_append, clean_append, clean_append, clean_append]
  refine and_congr_right fun _ => and_congr_left fun hc => ?_
  have hm := hc.top hb
  exact ⟨fun hx => (hloc.1 ⟨hm, hx⟩).2, fun hx => (hloc.2 ⟨hm, hx⟩).2⟩

theorem isStack_straight (s : List (Letter D)) : IsStack ([] : List (Piece D)) s s :=
  rfl

end General

/-! ### Diagrams of `SL₂` -/

end KLR.DoubleViolatedDiagramSanity
