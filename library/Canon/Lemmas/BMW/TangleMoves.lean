import Canon.Lemmas.Diagram.StripTangleMoves

/-!
# Regular moves between sliced words with different numbers of end points

`Diagram.Sliced.regularSetoid` relates words with as many end points below as above.  Here the
same relation is formed for words with `b` end points below and `t` above, together with the
rules used to slide elementary pieces past one another.

## Main definitions

* `Diagram.Sliced.RegularEq b t w w'`: the words are joined by regular moves through sliced words
  with `b` end points below and `t` above.
-/

namespace Diagram

namespace Sliced

/-- The words `w`, `w'` with `b` end points below and `t` above are joined by regular moves
through words of that kind. -/
def RegularEq (b t : ℕ) (w w' : List (List Elementary)) : Prop :=
  ∃ (h : IsSliced w b t) (h' : IsSliced w' b t),
    Relation.EqvGen (fun x y : {w : List (List Elementary) // IsSliced w b t} =>
      IsRegularMove x.1 y.1) ⟨w, h⟩ ⟨w', h'⟩

/-- A sliced word is regularly equal to itself. -/
theorem RegularEq.refl {b t : ℕ} {w : List (List Elementary)} (h : IsSliced w b t) :
    RegularEq b t w w :=
  ⟨h, h, .refl _⟩

/-- Regular equality is symmetric. -/
theorem RegularEq.symm {b t : ℕ} {w w' : List (List Elementary)} (h : RegularEq b t w w') :
    RegularEq b t w' w := by
  obtain ⟨h, h', hr⟩ := h
  exact ⟨h', h, .symm _ _ hr⟩

/-- Regular equality is transitive. -/
theorem RegularEq.trans {b t : ℕ} {w w' w'' : List (List Elementary)} (h : RegularEq b t w w')
    (h' : RegularEq b t w' w'') : RegularEq b t w w'' := by
  obtain ⟨h₁, _, hr⟩ := h
  obtain ⟨_, h₂, hr'⟩ := h'
  exact ⟨h₁, h₂, .trans _ _ _ hr hr'⟩

/-- The first word of a regular equality is sliced with the given ends. -/
theorem RegularEq.left {b t : ℕ} {w w' : List (List Elementary)} (h : RegularEq b t w w') :
    IsSliced w b t :=
  h.1

/-- The second word of a regular equality is sliced with the given ends. -/
theorem RegularEq.right {b t : ℕ} {w w' : List (List Elementary)} (h : RegularEq b t w w') :
    IsSliced w' b t :=
  h.2.1

/-- A regular move between sliced words gives a regular equality. -/
theorem RegularEq.of_move {b t : ℕ} {w w' : List (List Elementary)} (h : IsRegularMove w w')
    (hw : IsSliced w b t) (hw' : IsSliced w' b t) : RegularEq b t w w' :=
  ⟨hw, hw', .rel _ _ h⟩

/-- Rows may stand above. -/
theorem RegularEq.prepend {b m t : ℕ} {w w' : List (List Elementary)}
    (h : RegularEq b m w w') {a : List (List Elementary)} (ha : IsSliced a m t) :
    RegularEq b t (a ++ w) (a ++ w') := by
  obtain ⟨hw, hw', hr⟩ := h
  refine ⟨isSliced_stack ha hw, isSliced_stack ha hw', ?_⟩
  generalize hx : (⟨w, hw⟩ : {w : List (List Elementary) // IsSliced w b m}) = x at hr
  generalize hy : (⟨w', hw'⟩ : {w : List (List Elementary) // IsSliced w b m}) = y at hr
  suffices H : Relation.EqvGen (fun x y : {w : List (List Elementary) // IsSliced w b t} =>
      IsRegularMove x.1 y.1) ⟨a ++ x.1, isSliced_stack ha x.2⟩ ⟨a ++ y.1, isSliced_stack ha y.2⟩ by
    subst hx hy; exact H
  clear hx hy
  induction hr with
  | rel x y hxy => exact .rel _ _ (hxy.prepend a)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Rows may stand below. -/
theorem RegularEq.append {b m t : ℕ} {w w' : List (List Elementary)}
    (h : RegularEq m t w w') {a : List (List Elementary)} (ha : IsSliced a b m) :
    RegularEq b t (w ++ a) (w' ++ a) := by
  obtain ⟨hw, hw', hr⟩ := h
  refine ⟨isSliced_stack hw ha, isSliced_stack hw' ha, ?_⟩
  generalize hx : (⟨w, hw⟩ : {w : List (List Elementary) // IsSliced w m t}) = x at hr
  generalize hy : (⟨w', hw'⟩ : {w : List (List Elementary) // IsSliced w m t}) = y at hr
  suffices H : Relation.EqvGen (fun x y : {w : List (List Elementary) // IsSliced w b t} =>
      IsRegularMove x.1 y.1) ⟨x.1 ++ a, isSliced_stack x.2 ha⟩ ⟨y.1 ++ a, isSliced_stack y.2 ha⟩ by
    subst hx hy; exact H
  clear hx hy
  induction hr with
  | rel x y hxy => exact .rel _ _ (hxy.append a)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The numbers of ends of rows side by side add. -/
theorem simpleEnds_append_row (s s' : List Elementary) (c : Bool) :
    simpleEnds (s ++ s') c = simpleEnds s c + simpleEnds s' c := by
  simp [simpleEnds]

/-- The numbers of ends of a row of vertical strands. -/
theorem simpleEnds_replicate_id (l : ℕ) (c : Bool) :
    simpleEnds (List.replicate l Elementary.id) c = l := by
  simp [simpleEnds, Elementary.ends]

/-- A row is sliced between its numbers of ends. -/
theorem isSliced_row {s : List Elementary} {b t : ℕ} (hb : simpleEnds s false = b)
    (ht : simpleEnds s true = t) : IsSliced [s] b t :=
  ⟨ht, hb.symm⟩

/-- Two rows, one above the other. -/
theorem isSliced_two {s s' : List Elementary} {b t : ℕ} (hb : simpleEnds s' false = b)
    (hm : simpleEnds s' true = simpleEnds s false) (ht : simpleEnds s true = t) :
    IsSliced [s, s'] b t :=
  ⟨ht, hm, hb.symm⟩

/-- A row of vertical strands is no row. -/
theorem regularEq_strands (l : ℕ) : RegularEq l l [List.replicate l Elementary.id] [] := by
  refine .of_move ⟨[], [], [[]], [], l, 0, Or.inl (by decide), ?_, rfl⟩
    (isSliced_row (simpleEnds_replicate_id l false) (simpleEnds_replicate_id l true)) rfl
  simp [pad]

/-- A row is drawn at two heights, the left part above. -/
theorem regularEq_split (l r : ℕ) (s₁ s₂ : List Elementary) :
    RegularEq (l + simpleEnds (s₁ ++ s₂) false + r) (l + simpleEnds (s₁ ++ s₂) true + r)
      [pad l r (s₁ ++ s₂)]
      [pad l r (s₁ ++ List.replicate (simpleEnds s₂ true) Elementary.id),
        pad l r (List.replicate (simpleEnds s₁ false) Elementary.id ++ s₂)] := by
  refine .of_move ⟨[], [], [s₁ ++ s₂], _, l, r, Or.inr ⟨s₁, s₂, rfl, Or.inl rfl⟩, ?_, ?_⟩
    (isSliced_row (ends_pad _ _ _ _) (ends_pad _ _ _ _))
    (isSliced_two ?_ ?_ ?_) <;>
  simp [ends_pad, simpleEnds_append_row, simpleEnds_replicate_id]

/-- A row is drawn at two heights, the right part above. -/
theorem regularEq_split' (l r : ℕ) (s₁ s₂ : List Elementary) :
    RegularEq (l + simpleEnds (s₁ ++ s₂) false + r) (l + simpleEnds (s₁ ++ s₂) true + r)
      [pad l r (s₁ ++ s₂)]
      [pad l r (List.replicate (simpleEnds s₁ true) Elementary.id ++ s₂),
        pad l r (s₁ ++ List.replicate (simpleEnds s₂ false) Elementary.id)] := by
  refine .of_move ⟨[], [], [s₁ ++ s₂], _, l, r, Or.inr ⟨s₁, s₂, rfl, Or.inr rfl⟩, ?_, ?_⟩
    (isSliced_row (ends_pad _ _ _ _) (ends_pad _ _ _ _))
    (isSliced_two ?_ ?_ ?_) <;>
  simp [ends_pad, simpleEnds_append_row, simpleEnds_replicate_id]

/-- Two single pieces far apart pass one another: `a` on the left and `c` on the right, `j`
strands between them. -/
theorem regularEq_exchange (l j r : ℕ) (a c : Elementary) :
    RegularEq (l + a.ends false + j + c.ends false + r) (l + a.ends true + j + c.ends true + r)
      [pad l (j + c.ends true + r) [a], pad (l + a.ends false + j) r [c]]
      [pad (l + a.ends true + j) r [c], pad l (j + c.ends false + r) [a]] := by
  have h₁ := regularEq_split l r [a] (List.replicate j Elementary.id ++ [c])
  have h₂ := regularEq_split' l r [a] (List.replicate j Elementary.id ++ [c])
  have h := h₁.symm.trans h₂
  have e : ∀ s, simpleEnds [a] s = a.ends s := fun s => by simp [simpleEnds]
  have e' : ∀ s, simpleEnds [c] s = c.ends s := fun s => by simp [simpleEnds]
  simp only [simpleEnds_append_row, simpleEnds_replicate_id, e, e', pad, List.append_assoc,
    List.replicate_add, add_assoc] at h ⊢
  exact h

/-- A move drawn on the strands that take part gives a move between wider words. -/
theorem regularEq_of_local {L M : List (List Elementary)} (h : IsLocalRegularMove L M) (l r : ℕ)
    {b t : ℕ} (hL : IsSliced (L.map (pad l r)) b t) (hM : IsSliced (M.map (pad l r)) b t) :
    RegularEq b t (L.map (pad l r)) (M.map (pad l r)) :=
  .of_move ⟨[], [], L, M, l, r, h, by simp, by simp⟩ hL hM

/-- Two words with as many ends below as above, joined by regular moves, are the same tangle. -/
theorem RegularEq.sameTangle {n : ℕ} {w w' : List (List Elementary)} (h : RegularEq n n w w') :
    SameTangle n w w' :=
  ⟨h.left, h.right, Quotient.sound h.2.2⟩

end Sliced

end Diagram
