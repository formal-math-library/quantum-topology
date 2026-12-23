import Canon.CobordismLow.DimensionOne.Proofs.Lists.Family

/-!
# Turns of components

A component is determined up to names by the side on which it starts and by the slabs in which it
turns, which form a zigzag.  Seen by new levels it is the straight walk through the images of
these slabs, so its pieces have at most as many turns, a cut between two pieces using one of
them.

## Main definitions

* `Lists.turns`, `Lists.startsUp`: the slabs of the turns, and the first sign.
* `Lists.Zigzag`, `Lists.finish`, `Lists.path`: the possible turn slabs and the slabs visited.
* `Lists.expand`: straight walks through given slabs; `Lists.word`: the component of a word.

## Main results

* `Lists.shape_eq_word`: a component is the walk of its word.
* `Lists.sum_turns_split`: the turns are shared out among the pieces.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' : ℕ}

/-- The slabs of the turns of a sequence of crossings, in their order. -/
def turns : List (Crossing k α) → List ℕ
  | [] => []
  | [_] => []
  | p :: q :: l => if p.1.2 = q.1.2 then turns (q :: l) else p.1.out :: turns (q :: l)

/-- Whether a sequence of crossings starts upwards. -/
def startsUp (l : List (Crossing k α)) : Bool := (l.head?.map fun p => p.1.2).getD true

/-- The crossings without their names. -/
def shape (l : List (Crossing k α)) : List (Crossing k Unit) :=
  l.map (Prod.map id fun _ => ())

/-- The names do not matter for the turns. -/
theorem turns_shape (l : List (Crossing k α)) : turns (shape l) = turns l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      simp only [shape, List.map_cons] at ih ⊢
      simp only [turns, Prod.map_fst, id_eq, ih]

/-- The names do not matter for the first sign. -/
theorem startsUp_shape (l : List (Crossing k α)) : startsUp (shape l) = startsUp l := by
  cases l <;> rfl

/-- Pieces of the shape are the shapes of the pieces. -/
theorem pieces_shape (θ : Fin (k' + 1) →o Fin (k + 1)) (l : List (Crossing k α)) :
    pieces θ (shape l) = (pieces θ l).map shape :=
  pieces_map θ _ l

/-- A crossing into an inner slab begins the first part of what follows it. -/
theorem split_cons {p : Crossing k α} (hp : ¬IsEnd k p.1.out) {l h : List (Crossing k α)}
    {t : List (List (Crossing k α))} (e : split l = h :: t) :
    split (p :: l) = (p :: h) :: t := by
  simp only [split] at e ⊢
  rw [cutAfter, if_neg (by simpa using hp), e]

/-- The turns of two sequences put one after the other. -/
theorem turns_append (l : List (Crossing k α)) {p q : Crossing k α} (m : List (Crossing k α)) :
    turns (l ++ p :: q :: m) = turns (l ++ [p]) ++
      (if p.1.2 = q.1.2 then [] else [p.1.out]) ++ turns (q :: m) := by
  induction l with
  | nil => by_cases h : p.1.2 = q.1.2 <;> simp [turns, h]
  | cons x l ih =>
    cases l with
    | nil =>
      by_cases h : x.1.2 = p.1.2 <;> by_cases h' : p.1.2 = q.1.2 <;> simp_all [turns]
    | cons y l =>
      simp only [List.cons_append] at ih ⊢
      by_cases h : x.1.2 = y.1.2 <;> simp [turns, h, ih]

/-- A crossing from the bottom slab goes up. -/
theorem sign_of_inn_zero {p : Mark k} (h : p.inn = 0) : p.2 = true := by
  obtain ⟨j, _ | _⟩ := p <;> simp_all [Mark.inn]

/-- A crossing from the top slab goes down. -/
theorem sign_of_inn_top {p : Mark k} (h : p.inn = k + 1) : p.2 = false := by
  obtain ⟨⟨j, hj⟩, _ | _⟩ := p <;> simp_all [Mark.inn]; omega

/-- A crossing into the bottom slab goes down. -/
theorem sign_of_out_zero {p : Mark k} (h : p.out = 0) : p.2 = false := by
  obtain ⟨j, _ | _⟩ := p <;> simp_all [Mark.out]

/-- A crossing into the top slab goes up. -/
theorem sign_of_out_top {p : Mark k} (h : p.out = k + 1) : p.2 = true := by
  obtain ⟨⟨j, hj⟩, _ | _⟩ := p <;> simp_all [Mark.out]; omega

/-! ### Zigzags -/

/-- The slabs `t` can be the turns of a walk leaving the slab `u` upwards if `up`: they are inner
and lie alternately above and below one another. -/
def Zigzag (k : ℕ) : Bool → ℕ → List ℕ → Prop
  | _, _, [] => True
  | up, u, x :: t => 1 ≤ x ∧ x ≤ k ∧ (if up then u < x else x < u) ∧ Zigzag k (!up) x t

/-- The outer slab reached after the given turns. -/
def finish (k : ℕ) : Bool → List ℕ → ℕ
  | up, [] => if up then k + 1 else 0
  | up, _ :: t => finish k (!up) t

/-- The slab in which a component starts. -/
def startSlab (k : ℕ) (up : Bool) : ℕ := if up then 0 else k + 1

/-- The slabs of a word: the start, the turns and the end. -/
def path (k : ℕ) (up : Bool) (t : List ℕ) : List ℕ := startSlab k up :: t ++ [finish k up t]

/-- A walk ends in an outer slab. -/
theorem finish_isEnd (k : ℕ) (up : Bool) (t : List ℕ) : IsEnd k (finish k up t) := by
  induction t generalizing up with
  | nil => cases up <;> simp [finish, IsEnd]
  | cons x t ih => exact ih _

/-- The slab of the start is outer. -/
theorem startSlab_isEnd (k : ℕ) (up : Bool) : IsEnd k (startSlab k up) := by
  cases up <;> simp [startSlab, IsEnd]

/-- The straight walks through given slabs, one after another. -/
def expand (k : ℕ) : List ℕ → List (Crossing k Unit)
  | [] => []
  | [_] => []
  | u :: v :: P => (straight k u v).map (·, ()) ++ expand k (v :: P)

/-- The walk of a word. -/
def word (k : ℕ) (up : Bool) (t : List ℕ) : List (Crossing k Unit) := expand k (path k up t)

/-- A component is determined by its start and its turns. -/
theorem shape_eq_expand {l : List (Crossing k α)} {u b : ℕ} (h : Walk u l b) (hl : l ≠ [])
    (hb : IsEnd k b) (hs : split l = [l]) :
    Zigzag k (startsUp l) u (turns l) ∧ b = finish k (startsUp l) (turns l) ∧
      shape l = expand k (u :: turns l ++ [b]) := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    obtain ⟨rfl, hw⟩ := h
    have hpi := p.1.inn_le
    have hpo := p.1.out_le
    cases l with
    | nil =>
      obtain rfl := walk_nil.1 hw
      obtain ⟨⟨⟨j, hj⟩, _ | _⟩, x⟩ := p
      · rcases hb with hb | hb <;> simp [Mark.out] at hb
        · subst hb
          refine ⟨trivial, rfl, ?_⟩
          simp [shape, expand, turns, Mark.inn, Mark.out,
            straight_cons_down (k := k) (u := 1) (v := 0) one_pos (by omega)]
        · omega
      · rcases hb with hb | hb <;> simp [Mark.out] at hb
        subst hb
        refine ⟨trivial, rfl, ?_⟩
        simp [shape, expand, turns, Mark.inn, Mark.out,
          straight_cons_up (Nat.lt_succ_self j) (le_refl (j + 1))]
    | cons q l =>
      have hp : ¬IsEnd k p.1.out := by
        intro hp
        simp [split, cutAfter, hp] at hs
      have hs' : split (q :: l) = [q :: l] := by
        cases e : split (q :: l) with
        | nil =>
          have := flatten_cutAfter (fun r : Crossing k α => decide (IsEnd k r.1.out)) (q :: l)
          rw [show cutAfter _ (q :: l) = split (q :: l) from rfl, e] at this
          simp at this
        | cons h t =>
          have hsplit : split (p :: q :: l) = (p :: h) :: t := split_cons hp e
          rw [hsplit] at hs
          simpa using hs
      obtain ⟨hz, hbf, he⟩ := ih hw (by simp) hs'
      obtain ⟨hq, -⟩ := hw
      have hin : 1 ≤ p.1.out ∧ p.1.out ≤ k := by
        simp only [IsEnd, not_or] at hp
        omega
      have hup : startsUp (p :: q :: l) = p.1.2 := rfl
      have hup' : startsUp (q :: l) = q.1.2 := rfl
      rw [hup'] at hz hbf
      rw [hup]
      by_cases hpq : p.1.2 = q.1.2
      · have ht : turns (p :: q :: l) = turns (q :: l) := by simp [turns, hpq]
        rw [ht, hpq]
        obtain ⟨v, P, hvP⟩ := List.exists_cons_of_ne_nil
          (List.concat_ne_nil b (turns (q :: l)) : turns (q :: l) ++ [b] ≠ [])
        have hv : v ≤ k + 1 ∧ if q.1.2 then p.1.out ≤ v else v ≤ p.1.out := by
          cases e : turns (q :: l) with
          | nil =>
            rw [e] at hvP hbf
            obtain rfl : b = v := by simpa using (List.cons.inj hvP).1
            cases hs₂ : q.1.2 <;> simp [hs₂, finish] at hbf ⊢ <;> subst hbf <;> omega
          | cons x r =>
            rw [e] at hvP hz
            obtain rfl : x = v := (List.cons.inj hvP).1
            obtain ⟨-, hx, hx', -⟩ := hz
            refine ⟨by omega, ?_⟩
            cases hs₂ : q.1.2 <;> simp [hs₂] at hx' ⊢ <;> omega
        refine ⟨?_, hbf, ?_⟩
        · cases e : turns (q :: l) with
          | nil => trivial
          | cons x r =>
            rw [e] at hz
            obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
            refine ⟨h₁, h₂, ?_, h₄⟩
            obtain ⟨⟨j, _ | _⟩, y⟩ := p <;> simp_all [Mark.inn, Mark.out, ← hpq] <;> omega
        · change Prod.map id (fun _ => ()) p :: shape (q :: l) = _
          rw [he, List.cons_append, List.cons_append, hvP]
          simp only [expand]
          obtain ⟨hv₁, hv₂⟩ := hv
          obtain ⟨⟨⟨j, hj⟩, _ | _⟩, y⟩ := p
          · simp [← hpq, Mark.out] at hv₂
            simp only [Mark.inn, Mark.out, Bool.false_eq_true, if_false]
            rw [straight_cons_down (u := j + 1) (v := v) (by omega) (by omega)]
            simp
          · simp [← hpq, Mark.out] at hv₂
            simp only [Mark.inn, Mark.out, if_true]
            rw [straight_cons_up (u := j) (v := v) (by omega) hv₁]
            simp
      · have ht : turns (p :: q :: l) = p.1.out :: turns (q :: l) := by simp [turns, hpq]
        have hneg : q.1.2 = !p.1.2 := by
          revert hpq
          cases p.1.2 <;> cases q.1.2 <;> simp
        rw [ht]
        refine ⟨⟨hin.1, hin.2, ?_, hneg ▸ hz⟩, ?_, ?_⟩
        · obtain ⟨⟨j, _ | _⟩, y⟩ := p <;> simp [Mark.inn, Mark.out]
        · rw [hbf, hneg]
          rfl
        · change Prod.map id (fun _ => ()) p :: shape (q :: l) = _
          rw [he]
          obtain ⟨⟨⟨j, hj⟩, _ | _⟩, y⟩ := p
          · simp [expand, Mark.inn, Mark.out,
              straight_cons_down (k := k) (Nat.lt_succ_self j) (by omega)]
          · simp [expand, Mark.inn, Mark.out,
              straight_cons_up (k := k) (Nat.lt_succ_self j) (by omega)]

/-- A component is the walk of its word. -/
theorem shape_eq_word {l : List (Crossing k α)} (h : IsList l) :
    Zigzag k (startsUp l) (startSlab k (startsUp l)) (turns l) ∧
      shape l = word k (startsUp l) (turns l) := by
  obtain ⟨⟨a, b, ha, hb, hw⟩, hs⟩ := h
  have hne : l ≠ [] := IsList.ne_nil ⟨⟨a, b, ha, hb, hw⟩, hs⟩
  obtain ⟨hz, rfl, he⟩ := shape_eq_expand hw hne hb hs
  have : a = startSlab k (startsUp l) := by
    cases l with
    | nil => exact absurd rfl hne
    | cons p l =>
      obtain ⟨rfl, -⟩ := hw
      rcases ha with ha | ha
      · simp [startsUp, startSlab, ha, sign_of_inn_zero ha]
      · simp [startsUp, startSlab, ha, sign_of_inn_top ha]
  subst this
  exact ⟨hz, he⟩

/-! ### Turns of straight walks through given slabs -/

/-- A straight walk does not turn, and has the sign of its direction. -/
theorem sign_of_mem_straight {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) {p : Mark k}
    (h : p ∈ straight k u v) : p.2 = decide (u < v) := by
  rcases mem_straight hu hv h with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
  · simp [e, show u < v by omega]
  · simp [e, show ¬u < v by omega]

/-- A sequence of crossings of one sign has no turn. -/
theorem turns_eq_nil {l : List (Crossing k α)} {s : Bool} (h : ∀ p ∈ l, p.1.2 = s) :
    turns l = [] := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      simp only [turns]
      rw [if_pos ((h p (by simp)).trans (h q (by simp)).symm)]
      exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

/-- A straight walk between different slabs has a crossing. -/
theorem straight_ne_nil {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) (h : u ≠ v) :
    straight k u v ≠ [] := by
  rcases lt_or_gt_of_ne h with h | h
  · simp [straight_cons_up h hv]
  · simp [straight_cons_down h hu]

/-- The number of steps between different slabs in a list of slabs. -/
def moves : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: P => (if u = v then 0 else 1) + moves (v :: P)

/-- The walks through given slabs turn less often than they move. -/
theorem length_turns_expand {P : List ℕ} (hP : ∀ x ∈ P, x ≤ k + 1) :
    expand k P = [] ∨ (turns (expand k P)).length + 1 ≤ moves P := by
  induction P with
  | nil => exact Or.inl rfl
  | cons u P ih =>
    cases P with
    | nil => exact Or.inl rfl
    | cons v P =>
      have ih := ih fun x hx => hP x (List.mem_cons_of_mem _ hx)
      simp only [expand, moves]
      by_cases h : u = v
      · subst h
        simpa using ih
      · refine Or.inr ?_
        rw [if_neg h]
        have hu := hP u (by simp)
        have hv := hP v (by simp)
        set A := (straight k u v).map (fun j => (j, ())) with hA
        have hA' : turns A = [] := turns_eq_nil (s := decide (u < v)) fun p hp => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          exact sign_of_mem_straight hu hv hj
        have hAne : A ≠ [] := by simpa [hA] using straight_ne_nil hu hv h
        cases hR : expand k (v :: P) with
        | nil =>
          simp [hA']
        | cons q R =>
          rw [hR] at ih
          rcases ih with ih | ih
          · simp at ih
          rw [← List.dropLast_append_getLast hAne, List.append_assoc, List.singleton_append,
            turns_append, List.dropLast_append_getLast hAne, hA']
          split_ifs <;> simp <;> omega

/-- The turns of a walk are shared out among its parts between outer slabs, each cut using
one. -/
theorem sum_turns_split {l : List (Crossing k α)} {u b : ℕ} (h : Walk u l b) (hl : l ≠ []) :
    (((split l).map fun c => (turns c).length + 1)).sum = (turns l).length + 1 := by
  induction l generalizing u with
  | nil => exact absurd rfl hl
  | cons p l ih =>
    obtain ⟨-, hw⟩ := h
    cases l with
    | nil => by_cases hp : IsEnd k p.1.out <;> simp [split, cutAfter, hp, turns]
    | cons q l =>
      have ih := ih hw (by simp)
      obtain ⟨hq, -⟩ := hw
      by_cases hp : IsEnd k p.1.out
      · have hpq : p.1.2 ≠ q.1.2 := by
          rcases hp with hp | hp
          · rw [sign_of_out_zero hp, sign_of_inn_zero (hq.trans hp)]
            simp
          · rw [sign_of_out_top hp, sign_of_inn_top (hq.trans hp)]
            simp
        have hsplit : split (p :: q :: l) = [p] :: split (q :: l) := by
          simp [split, cutAfter, hp]
        simp [hsplit, turns, hpq, ih]
        omega
      · cases e : split (q :: l) with
        | nil =>
          have := flatten_cutAfter (fun r : Crossing k α => decide (IsEnd k r.1.out)) (q :: l)
          rw [show cutAfter _ (q :: l) = split (q :: l) from rfl, e] at this
          simp at this
        | cons h t =>
          have hsplit : split (p :: q :: l) = (p :: h) :: t := split_cons hp e
          have hhead : ∃ r, h = q :: r := by
            have := flatten_cutAfter (fun r : Crossing k α => decide (IsEnd k r.1.out)) (q :: l)
            rw [show cutAfter _ (q :: l) = split (q :: l) from rfl, e] at this
            cases h with
            | nil => exact absurd rfl (ne_nil_of_mem_cutAfter (P := fun r : Crossing k α =>
                decide (IsEnd k r.1.out)) (l := q :: l)
                (show [] ∈ split (q :: l) by rw [e]; exact List.mem_cons_self ..))
            | cons r₀ r =>
              simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at this
              exact ⟨r, by rw [this.1]⟩
          obtain ⟨r, rfl⟩ := hhead
          rw [e] at ih
          simp only [hsplit, List.map_cons, List.sum_cons, turns] at ih ⊢
          split_ifs
          · omega
          · simp only [List.length_cons]
            omega

end CobordismLow.DimensionOne.Lists
