import Canon.Lemmas.Diagram.MoveErase

/-!
# Pulling strands straight through crossings: the path description

`Diagram.PD.straightened D cs` is defined by cutting pairs out of the pairing of the darts of
`D`, one crossing of the list `cs` after the other. This file describes the result by paths: the
partner of a dart away from the crossings of `cs` is found by following its arc and then passing
straight through the crossings of `cs`, along arcs of `D`, until a dart away from these crossings
is reached.

## Main results

* `Diagram.PD.detach_detach_of_away`, `Diagram.PD.detach_detach_of_through`,
  `Diagram.PD.detach_detach_of_twice`: the partner of a dart after the two strands through one
  crossing are cut out.
* `Diagram.PD.Exits`, `Diagram.PD.straightened_eq_of_exits`: the path description.
* `Diagram.PD.detach_closes_iff`, `Diagram.PD.closedStrands_cons`: the strands that close up
  when one more crossing is erased.
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α]

/-- Two pairs `a`, `b` and `a'`, `b'` are cut out of a pairing one after the other. If the partner
of `d` is `a` and the partner of `b` does not belong to the second pair, then `d` and the former
partner of `b` become partners. -/
theorem detach_detach_of_exit {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b a' b' d : α} (hab : a ≠ b) (hd : e d = a) (hda : d ≠ a') (hdb : d ≠ b')
    (hea : e b ≠ a') (heb : e b ≠ b') : detach (detach e a b) a' b' d = e b := by
  have h1 : detach e a b d = e b := detach_apply_of_eq_left h2 h hab hd
  rw [detach_apply_of_ne_of_ne (detach_detach h2 a b) hda hdb (by rw [h1]; exact hea)
    (by rw [h1]; exact heb), h1]

/-- Two pairs `a`, `b` and `a'`, `b'` of different points are cut out of a pairing one after the
other. If the partner of `d` is `a'` and the partner of `b'` does not belong to the first pair,
then `d` and the former partner of `b'` become partners. -/
theorem detach_detach_of_exit' {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b a' b' d : α} (hab' : a' ≠ b') (ha'a : a' ≠ a) (ha'b : a' ≠ b) (hb'a : b' ≠ a)
    (hb'b : b' ≠ b) (hd : e d = a') (hda : d ≠ a) (hdb : d ≠ b) (hea : e b' ≠ a)
    (heb : e b' ≠ b) : detach (detach e a b) a' b' d = e b' := by
  have h1 : detach e a b d = a' := by
    rw [detach_apply_of_ne_of_ne h2 hda hdb (by rw [hd]; exact ha'a) (by rw [hd]; exact ha'b), hd]
  rw [detach_apply_of_eq_left (detach_detach h2 a b) (detach_ne h a b) hab' h1,
    detach_apply_of_ne_of_ne h2 hb'a hb'b hea heb]

/-- Two pairs `a`, `b` and `a'`, `b'` of different points are cut out of a pairing one after the
other. If the partner of `d` is `a` and the partner of `b` is `a'`, then `d` and the former
partner of `b'` become partners. -/
theorem detach_detach_of_cross {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b a' b' d : α} (hab : a ≠ b) (hab' : a' ≠ b') (hb'a : b' ≠ a) (hb'b : b' ≠ b)
    (hd : e d = a) (hdb : d ≠ b') (hb : e b = a') : detach (detach e a b) a' b' d = e b' := by
  have h1 : detach e a b d = a' := by rw [detach_apply_of_eq_left h2 h hab hd, hb]
  have hda : e a = d := by rw [← hd, h2]
  rw [detach_apply_of_eq_left (detach_detach h2 a b) (detach_ne h a b) hab' h1]
  refine detach_apply_of_ne_of_ne h2 hb'a hb'b (fun hc => hdb ?_) (fun hc => hab' ?_)
  · rw [← hda, ← hc, h2]
  · rw [← hb, ← hc, h2]

/-- Two pairs `a`, `b` and `a'`, `b'` of different points are cut out of a pairing one after the
other. If the partner of `d` is `a'` and the partner of `b'` is `a`, then `d` and the former
partner of `b` become partners. -/
theorem detach_detach_of_cross' {e : α → α} (h2 : ∀ x, e (e x) = x) (h : ∀ x, e x ≠ x)
    {a b a' b' d : α} (hab : a ≠ b) (hab' : a' ≠ b') (ha'a : a' ≠ a) (ha'b : a' ≠ b)
    (hd : e d = a') (hda : d ≠ a) (hdb : d ≠ b) (hb : e b' = a) :
    detach (detach e a b) a' b' d = e b := by
  have h1 : detach e a b d = a' := by
    rw [detach_apply_of_ne_of_ne h2 hda hdb (by rw [hd]; exact ha'a) (by rw [hd]; exact ha'b), hd]
  rw [detach_apply_of_eq_left (detach_detach h2 a b) (detach_ne h a b) hab' h1,
    detach_apply_of_eq_left h2 h hab hb]

end Detach

namespace PD

variable {D : PD}

/-- A dart at a crossing other than `c` is not a dart at `c`. -/
theorem dart_ne_of_fst_ne {d : D.Dart} {c : D.Crossing} (h : d.1 ≠ c) (k : ZMod 4) :
    d ≠ (c, k) := fun e => h (congrArg Prod.fst e)

section Step

variable {g : D.Dart → D.Dart}

/-- A dart away from the crossing `c` whose partner is away from `c` keeps its partner when the
two strands through `c` are cut out. -/
theorem detach_detach_of_away (h2 : ∀ x, g (g x) = x) {c : D.Crossing} {d : D.Dart}
    (hd : d.1 ≠ c) (hg : (g d).1 ≠ c) :
    detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) d = g d := by
  have h1 : detach g (c, 0) (c, 2) d = g d :=
    detach_apply_of_ne_of_ne h2 (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _)
      (dart_ne_of_fst_ne hg _) (dart_ne_of_fst_ne hg _)
  rw [detach_apply_of_ne_of_ne (detach_detach h2 _ _) (dart_ne_of_fst_ne hd _)
    (dart_ne_of_fst_ne hd _) (by rw [h1]; exact dart_ne_of_fst_ne hg _)
    (by rw [h1]; exact dart_ne_of_fst_ne hg _), h1]

/-- A dart away from the crossing `c` whose partner lies at `c`, while the partner of the
opposite dart is away from `c`, gets the latter as its partner when the two strands through `c`
are cut out. -/
theorem detach_detach_of_through (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x) {c : D.Crossing}
    {d : D.Dart} (hd : d.1 ≠ c) (hg : (g d).1 = c) (hg' : (g (D.opp (g d))).1 ≠ c) :
    detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) d = g (D.opp (g d)) := by
  have i1 : ∀ x, detach g (c, 0) (c, 2) (detach g (c, 0) (c, 2) x) = x := detach_detach h2 _ _
  have f1 : ∀ x, detach g (c, 0) (c, 2) x ≠ x := detach_ne h _ _
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain ⟨k, hgd⟩ : ∃ k, g d = (c, k) := ⟨(g d).2, Prod.ext hg rfl⟩
  rw [hgd] at hg' ⊢
  rcases hk k with rfl | rfl | rfl | rfl
  · change (g (c, 2)).1 ≠ c at hg'
    change _ = g (c, 2)
    exact detach_detach_of_exit h2 h (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _)
      (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hg' _) (dart_ne_of_fst_ne hg' _)
  · change (g (c, 3)).1 ≠ c at hg'
    change _ = g (c, 3)
    exact detach_detach_of_exit' h2 h (dart_ne_of_snd_ne (by decide))
      (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
      (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide)) hgd
      (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hg' _)
      (dart_ne_of_fst_ne hg' _)
  · change (g (c, 0)).1 ≠ c at hg'
    change _ = g (c, 0)
    rw [detach_comm h2 h (a := (c, 0)) (b := (c, 2)) (dart_ne_of_snd_ne (by decide))]
    exact detach_detach_of_exit h2 h (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _)
      (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hg' _) (dart_ne_of_fst_ne hg' _)
  · change (g (c, 1)).1 ≠ c at hg'
    change _ = g (c, 1)
    rw [detach_comm i1 f1 (a := (c, 1)) (b := (c, 3)) (dart_ne_of_snd_ne (by decide))]
    exact detach_detach_of_exit' h2 h (dart_ne_of_snd_ne (by decide))
      (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
      (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide)) hgd
      (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hg' _)
      (dart_ne_of_fst_ne hg' _)

/-- A path that enters a crossing from outside and passes through both of its strands leaves it
afterwards: in a pairing of the darts, if the partner of a dart `d` away from `c` is `(c, k)`
and the partner of the opposite dart is `(c, k')`, then the partner of the dart opposite to
`(c, k')` is away from `c`. -/
theorem third_away (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x) {c : D.Crossing} {d : D.Dart}
    (hd : d.1 ≠ c) {k k' : ZMod 4} (hgd : g d = (c, k)) (hk' : g (c, k + 2) = (c, k')) :
    (g (c, k' + 2)).1 ≠ c := by
  intro hcon
  obtain ⟨k'', hk''⟩ : ∃ k'', g (c, k' + 2) = (c, k'') := ⟨(g (c, k' + 2)).2, Prod.ext hcon rfl⟩
  have hgk : g (c, k) = d := by rw [← hgd, h2]
  have hgk' : g (c, k') = (c, k + 2) := by rw [← hk', h2]
  have key : ∀ k k' k'' : ZMod 4, k' = k ∨ k' = k + 2 ∨ k'' = k ∨ k'' = k + 2 ∨ k'' = k' ∨
      k'' = k' + 2 := by decide
  have two : ∀ j : ZMod 4, j + 2 ≠ j := by decide
  have F1 : k' ≠ k := by
    rintro rfl
    have : g (g (c, k' + 2)) = d := by rw [hk', hgk]
    rw [h2] at this
    exact hd (congrArg Prod.fst this).symm
  rcases key k k' k'' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact F1 rfl
  · exact h _ hk'
  · have : g (g (c, k' + 2)) = d := by rw [hk'', hgk]
    rw [h2] at this
    exact hd (congrArg Prod.fst this).symm
  · have : g (g (c, k' + 2)) = (c, k') := by rw [hk'', hk']
    rw [h2] at this
    exact two k' (congrArg Prod.snd this)
  · have : g (g (c, k'' + 2)) = (c, k + 2) := by rw [hk'', hgk']
    rw [h2] at this
    have h3 : k'' + 2 = k + 2 := congrArg Prod.snd this
    exact F1 (add_right_cancel h3)
  · exact h _ hk''

/-- A dart away from the crossing `c` whose partner lies at `c`, while the partner of the
opposite dart lies at `c` too, gets as its partner the partner of the dart opposite to the
latter, when the two strands through `c` are cut out. -/
theorem detach_detach_of_twice (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x) {c : D.Crossing}
    {d : D.Dart} (hd : d.1 ≠ c) (hg : (g d).1 = c) (hg' : (g (D.opp (g d))).1 = c) :
    detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) d = g (D.opp (g (D.opp (g d)))) := by
  have i1 : ∀ x, detach g (c, 0) (c, 2) (detach g (c, 0) (c, 2) x) = x := detach_detach h2 _ _
  have f1 : ∀ x, detach g (c, 0) (c, 2) x ≠ x := detach_ne h _ _
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain ⟨k, hgd⟩ : ∃ k, g d = (c, k) := ⟨(g d).2, Prod.ext hg rfl⟩
  rw [hgd] at hg' ⊢
  obtain ⟨k', hk'⟩ : ∃ k', g (c, k + 2) = (c, k') := ⟨(g (c, k + 2)).2, Prod.ext hg' rfl⟩
  have hgk : g (c, k) = d := by rw [← hgd, h2]
  have F1 : k' ≠ k := by
    rintro rfl
    have : g (g (c, k' + 2)) = d := by rw [hk', hgk]
    rw [h2] at this
    exact hd (congrArg Prod.fst this).symm
  have F2 : k' ≠ k + 2 := by
    rintro rfl
    exact h _ hk'
  change _ = g (D.opp (g (c, k + 2)))
  rw [hk']
  change _ = g (c, k' + 2)
  rcases hk k with rfl | rfl | rfl | rfl
  · rcases hk k' with rfl | rfl | rfl | rfl
    · exact absurd rfl F1
    · exact detach_detach_of_cross h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F2
    · rw [detach_comm i1 f1 (a := (c, 1)) (b := (c, 3)) (dart_ne_of_snd_ne (by decide))]
      exact detach_detach_of_cross h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) hk'
  · rcases hk k' with rfl | rfl | rfl | rfl
    · exact detach_detach_of_cross' h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F1
    · rw [detach_comm h2 h (a := (c, 0)) (b := (c, 2)) (dart_ne_of_snd_ne (by decide))]
      exact detach_detach_of_cross' h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F2
  · rw [detach_comm h2 h (a := (c, 0)) (b := (c, 2)) (dart_ne_of_snd_ne (by decide))]
    have i1' : ∀ x, detach g (c, 2) (c, 0) (detach g (c, 2) (c, 0) x) = x := detach_detach h2 _ _
    have f1' : ∀ x, detach g (c, 2) (c, 0) x ≠ x := detach_ne h _ _
    rcases hk k' with rfl | rfl | rfl | rfl
    · exact absurd rfl F2
    · exact detach_detach_of_cross h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F1
    · rw [detach_comm i1' f1' (a := (c, 1)) (b := (c, 3)) (dart_ne_of_snd_ne (by decide))]
      exact detach_detach_of_cross h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) hk'
  · rw [detach_comm i1 f1 (a := (c, 1)) (b := (c, 3)) (dart_ne_of_snd_ne (by decide))]
    rcases hk k' with rfl | rfl | rfl | rfl
    · exact detach_detach_of_cross' h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F2
    · rw [detach_comm h2 h (a := (c, 0)) (b := (c, 2)) (dart_ne_of_snd_ne (by decide))]
      exact detach_detach_of_cross' h2 h (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) (dart_ne_of_snd_ne (by decide))
        (dart_ne_of_snd_ne (by decide)) hgd (dart_ne_of_fst_ne hd _) (dart_ne_of_fst_ne hd _) hk'
    · exact absurd rfl F1

end Step

/-- `D.Exits cs x y` says that the dart `y` is reached from the dart `x` by passing straight
through the crossings of the list `cs`: if `x` does not lie at a crossing of the list then
`y = x`; otherwise one passes to the opposite dart at the crossing of `x`, follows its arc, and
goes on from the dart at the other end of this arc. -/
inductive Exits (D : PD) (cs : List D.Crossing) : D.Dart → D.Dart → Prop
  | done {x : D.Dart} (hx : x.1 ∉ cs) : Exits D cs x x
  | step {x y : D.Dart} (hx : x.1 ∈ cs) (h : Exits D cs (D.edge (D.opp x)) y) : Exits D cs x y

/-- A path through the crossings of the list `c :: cs` starts with a path through the crossings
of `cs`, which either is the whole path or ends at the crossing `c`, and then the path goes on
from the arc of the opposite dart. -/
theorem Exits.decompose {c : D.Crossing} {cs : List D.Crossing} (hc : c ∉ cs) {z y : D.Dart}
    (h : D.Exits (c :: cs) z y) :
    ∃ u, D.Exits cs z u ∧
      ((u.1 ≠ c ∧ u = y) ∨ (u.1 = c ∧ D.Exits (c :: cs) (D.edge (D.opp u)) y)) := by
  induction h with
  | @done x hx =>
    exact ⟨x, Exits.done fun hx' => hx (List.mem_cons_of_mem _ hx'),
      Or.inl ⟨fun hx' => hx (hx' ▸ List.mem_cons_self), rfl⟩⟩
  | @step x y hx h ih =>
    by_cases hxc : x.1 = c
    · exact ⟨x, Exits.done (hxc ▸ hc), Or.inr ⟨hxc, h⟩⟩
    · obtain ⟨u, hu, hu'⟩ := ih
      exact ⟨u, Exits.step ((List.mem_cons.1 hx).resolve_left hxc) hu, hu'⟩

/-- **Path description of the straightened arcs.** Let `cs` be a list of different crossings and
`d` a dart away from them. If the dart `d'` is reached from the other end of the arc of `d` by
passing straight through the crossings of `cs`, then `d` and `d'` are joined by a straightened
arc. -/
theorem straightened_eq_of_exits {cs : List D.Crossing} (hcs : cs.Nodup) {d d' : D.Dart}
    (hd : d.1 ∉ cs) (h : D.Exits cs (D.edge d) d') : D.straightened cs d = d' := by
  induction cs generalizing d d' with
  | nil =>
    cases h with
    | done _ => rfl
    | step hx _ => exact absurd hx (List.not_mem_nil)
  | cons c cs ih =>
    have hc : c ∉ cs := (List.nodup_cons.1 hcs).1
    have ih' := fun {d d' : D.Dart} => ih (d := d) (d' := d') (List.nodup_cons.1 hcs).2
    have h2 := D.straightened_involutive cs
    have h1 := D.straightened_ne cs
    have hdc : d.1 ≠ c := fun e => hd (e ▸ List.mem_cons_self)
    have hdcs : d.1 ∉ cs := fun e => hd (List.mem_cons_of_mem _ e)
    obtain ⟨u₁, hu₁, hu₁'⟩ := h.decompose hc
    have e1 : D.straightened cs d = u₁ := ih' hdcs hu₁
    change detach (detach (D.straightened cs) (c, 0) (c, 2)) (c, 1) (c, 3) d = d'
    rcases hu₁' with ⟨hne, rfl⟩ | ⟨heq, h'⟩
    · rw [detach_detach_of_away h2 hdc (by rw [e1]; exact hne), e1]
    · obtain ⟨u₂, hu₂, hu₂'⟩ := h'.decompose hc
      have e2 : D.straightened cs (D.opp u₁) = u₂ := ih' (by
        change u₁.1 ∉ cs
        rw [heq]
        exact hc) hu₂
      rcases hu₂' with ⟨hne, rfl⟩ | ⟨heq₂, h''⟩
      · rw [detach_detach_of_through h2 h1 hdc (by rw [e1]; exact heq)
          (by rw [e1, e2]; exact hne), e1, e2]
      · obtain ⟨u₃, hu₃, hu₃'⟩ := h''.decompose hc
        have e3 : D.straightened cs (D.opp u₂) = u₃ := ih' (by
          change u₂.1 ∉ cs
          rw [heq₂]
          exact hc) hu₃
        have haway : u₃.1 ≠ c := by
          have := third_away h2 h1 hdc (k := u₁.2) (k' := u₂.2) (by rw [e1, ← heq])
            (by
              have : D.straightened cs (D.opp u₁) = (c, u₂.2) := by rw [e2, ← heq₂]
              rw [← this, ← heq]
              rfl)
          have e3' : D.straightened cs (c, u₂.2 + 2) = u₃ := by
            rw [← e3, ← heq₂]
            rfl
          rwa [e3'] at this
        rcases hu₃' with ⟨_, rfl⟩ | ⟨heq₃, _⟩
        · rw [detach_detach_of_twice h2 h1 hdc (by rw [e1]; exact heq)
            (by rw [e1, e2]; exact heq₂), e1, e2, e3]
        · exact absurd heq₃ haway

/-- The strand through the darts `(c, 1)` and `(c, 3)` closes up, after the strand through
`(c, 0)` and `(c, 2)` is cut out of a pairing, exactly if its two ends are partners, or each of
them is the partner of an end of the other strand. -/
theorem detach_closes_iff {g : D.Dart → D.Dart} (h2 : ∀ x, g (g x) = x) (h : ∀ x, g x ≠ x)
    (c : D.Crossing) :
    detach g (c, 0) (c, 2) (c, 1) = (c, 3) ↔
      g (c, 1) = (c, 3) ∨ (g (c, 1) = (c, 0) ∧ g (c, 2) = (c, 3)) ∨
        (g (c, 1) = (c, 2) ∧ g (c, 0) = (c, 3)) := by
  have n03 : ((c, 0) : D.Dart) ≠ (c, 3) := dart_ne_of_snd_ne (by decide)
  have n23 : ((c, 2) : D.Dart) ≠ (c, 3) := dart_ne_of_snd_ne (by decide)
  have n02 : ((c, 0) : D.Dart) ≠ (c, 2) := dart_ne_of_snd_ne (by decide)
  by_cases h10 : g (c, 1) = (c, 0)
  · rw [detach_apply_of_eq_left h2 h n02 h10]
    constructor
    · exact fun h' => Or.inr (Or.inl ⟨h10, h'⟩)
    · rintro (h' | ⟨_, h'⟩ | ⟨h', _⟩)
      · exact absurd (h10.symm.trans h') n03
      · exact h'
      · exact absurd (h10.symm.trans h') n02
  by_cases h12 : g (c, 1) = (c, 2)
  · rw [detach_apply_of_eq_right h2 h n02 h12]
    constructor
    · exact fun h' => Or.inr (Or.inr ⟨h12, h'⟩)
    · rintro (h' | ⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd (h12.symm.trans h') n23
      · exact absurd h' h10
      · exact h'
  · rw [detach_apply_of_ne_of_ne h2 (dart_ne_of_snd_ne (by decide))
      (dart_ne_of_snd_ne (by decide)) h10 h12]
    constructor
    · exact fun h' => Or.inl h'
    · rintro (h' | ⟨h', _⟩ | ⟨h', _⟩)
      · exact h'
      · exact absurd h' h10
      · exact absurd h' h12

/-- The number of strands that close up when one more crossing is erased. -/
theorem closedStrands_cons (D : PD) (c : D.Crossing) (cs : List D.Crossing) :
    D.closedStrands (c :: cs) = D.closedStrands cs
      + (if D.straightened cs (c, 0) = (c, 2) then 1 else 0)
      + (if detach (D.straightened cs) (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) :=
  rfl

/-- No strand closes up when one crossing is erased, if the arc of the dart `(c, 0)` does not
end at `(c, 2)` and the strand through `(c, 1)` and `(c, 3)` does not close up either. -/
theorem closedStrands_singleton_eq_zero (D : PD) (c : D.Crossing)
    (h1 : ¬ D.edge (c, 0) = (c, 2))
    (h2 : ¬ detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3)) : D.closedStrands [c] = 0 := by
  rw [closedStrands_cons]
  change 0 + (if D.edge (c, 0) = (c, 2) then 1 else 0) +
    (if detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) = 0
  rw [if_neg h1, if_neg h2]

/-- The number of strands that close up when one crossing is erased. -/
theorem closedStrands_singleton (D : PD) (c : D.Crossing) {P Q : Prop} [Decidable P]
    [Decidable Q] (hP : D.edge (c, 0) = (c, 2) ↔ P)
    (hQ : detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) ↔ Q) :
    D.closedStrands [c] = (if P then 1 else 0) + (if Q then 1 else 0) := by
  rw [closedStrands_cons]
  change 0 + (if D.edge (c, 0) = (c, 2) then 1 else 0) +
    (if detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) = _
  rw [if_congr hP rfl rfl, if_congr hQ rfl rfl, Nat.zero_add]

/-- The number of strands that close up when two crossings are erased, if none closes up when
only the second one is erased. -/
theorem closedStrands_pair (D : PD) (c c' : D.Crossing) {P Q : Prop} [Decidable P]
    [Decidable Q] (h0 : D.closedStrands [c'] = 0)
    (hP : D.straightened [c'] (c, 0) = (c, 2) ↔ P)
    (hQ : detach (D.straightened [c']) (c, 0) (c, 2) (c, 1) = (c, 3) ↔ Q) :
    D.closedStrands [c, c'] = (if P then 1 else 0) + (if Q then 1 else 0) := by
  rw [closedStrands_cons, h0, if_congr hP rfl rfl, if_congr hQ rfl rfl, Nat.zero_add]

end PD

end Diagram
