import Canon.Lemmas.Complexity.CircuitAcceptance.Defs

/-!
# Symbolic runs of the gadgets of the universal circuit

The symbolic executor `Complexity.CircuitAcceptance.srun` is local: a run that succeeds on a
list of slots succeeds in the same way when further slots are put before or behind the list.
With this the effect of the building blocks of the universal circuit is computed: a slot slides
over its neighbours (`slide`, `slideL`), a control bit rotates or exchanges blocks (`crot`,
`cswap`), and the gadget of a gate flag applies its gate to the bench or to the first three
groups of the rings.
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ} {X : Type}

/-! ### Repetitions -/

/-- No repetition of a word is the empty word. -/
theorem rep_zero {α : Type} (w : List α) : rep 0 w = [] := rfl

/-- One more repetition of a word, at the front. -/
theorem rep_succ {α : Type} (k : ℕ) (w : List α) : rep (k + 1) w = w ++ rep k w := by
  simp [rep, List.replicate_succ]

/-- One more repetition of a word, at the end. -/
theorem rep_succ' {α : Type} (k : ℕ) (w : List α) : rep (k + 1) w = rep k w ++ w := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, ih, ← List.append_assoc, ← rep_succ, ih]

/-- Repetitions of a one-letter word. -/
theorem rep_singleton {α : Type} (k : ℕ) (a : α) : rep k [a] = List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih, List.replicate_succ]; rfl

/-! ### Runs of composite words -/

/-- The run of the empty word. -/
theorem srun_nil (s : SymState N X) : srun [] s = some s := rfl

/-- The run of a word begins with its first instruction. -/
theorem srun_cons (i : Instr N) (w : List (Instr N)) (s : SymState N X) :
    srun (i :: w) s = (sstep i s).bind (srun w) := by
  simp only [srun, List.foldlM_cons]
  rfl

/-- The run of a concatenation is the run of the first word followed by that of the second. -/
theorem srun_append (w₁ w₂ : List (Instr N)) (s : SymState N X) :
    srun (w₁ ++ w₂) s = (srun w₁ s).bind (srun w₂) := by
  simp only [srun, List.foldlM_append]
  rfl

/-- Two runs that succeed one after the other give the run of the concatenation. -/
theorem srun_append_of {w₁ w₂ : List (Instr N)} {s s₁ s₂ : SymState N X}
    (h₁ : srun w₁ s = some s₁) (h₂ : srun w₂ s₁ = some s₂) : srun (w₁ ++ w₂) s = some s₂ := by
  rw [srun_append, h₁, Option.bind_some, h₂]

/-! ### Single steps -/

/-- A move to the right. -/
theorem sstep_inc (p : ℕ) (S : List (Slot X)) (t : List (Fin N × X × X × X)) :
    sstep (.inc : Instr N) ⟨p, S, t⟩ = some ⟨p + 1, S, t⟩ := rfl

/-- A move to the left, away from the qubit `0`. -/
theorem sstep_dec (p : ℕ) (S : List (Slot X)) (t : List (Fin N × X × X × X)) :
    sstep (.dec : Instr N) ⟨p + 1, S, t⟩ = some ⟨p, S, t⟩ := by
  simp [sstep]

/-- A SWAP at two slots. -/
theorem sstep_sw_of {p : ℕ} {S : List (Slot X)} {a c : Slot X} (ha : S[p]? = some a)
    (hc : S[p + 1]? = some c) (t : List (Fin N × X × X × X)) :
    sstep (.sw : Instr N) ⟨p, S, t⟩ = some ⟨p, (S.set p c).set (p + 1) a, t⟩ := by
  simp only [sstep, ha, hc]

/-- A FREDKIN whose control slot holds the bit `b`. -/
theorem sstep_fr_of {p : ℕ} {S : List (Slot X)} {b : Bool} {a c : Slot X}
    (hb : S[p]? = some (.bit b)) (ha : S[p + 1]? = some a) (hc : S[p + 2]? = some c)
    (t : List (Fin N × X × X × X)) :
    sstep (.fr : Instr N) ⟨p, S, t⟩ =
      some ⟨p, if b then (S.set (p + 1) c).set (p + 2) a else S, t⟩ := by
  simp only [sstep, hb, ha, hc]
  cases b <;> rfl

/-- A gate at three slots that hold simulated qubits. -/
theorem sstep_gate_of {p : ℕ} {S : List (Slot X)} {e₀ e₁ e₂ : X} (h₀ : S[p]? = some (.coord e₀))
    (h₁ : S[p + 1]? = some (.coord e₁)) (h₂ : S[p + 2]? = some (.coord e₂)) (i : Fin N)
    (t : List (Fin N × X × X × X)) :
    sstep (.gate i) ⟨p, S, t⟩ = some ⟨p, S, t ++ [(i, e₀, e₁, e₂)]⟩ := by
  simp only [sstep, h₀, h₁, h₂]

/-- What a successful step was: one of the five cases. -/
theorem sstep_cases {i : Instr N} {p p' : ℕ} {S S' : List (Slot X)}
    {t t' : List (Fin N × X × X × X)} (h : sstep i ⟨p, S, t⟩ = some ⟨p', S', t'⟩) :
    (i = .inc ∧ p' = p + 1 ∧ S' = S ∧ t' = t) ∨
    (i = .dec ∧ p = p' + 1 ∧ S' = S ∧ t' = t) ∨
    (∃ a c, i = .sw ∧ S[p]? = some a ∧ S[p + 1]? = some c ∧ p' = p ∧
      S' = (S.set p c).set (p + 1) a ∧ t' = t) ∨
    (∃ b a c, i = .fr ∧ S[p]? = some (.bit b) ∧ S[p + 1]? = some a ∧ S[p + 2]? = some c ∧
      p' = p ∧ S' = (if b then (S.set (p + 1) c).set (p + 2) a else S) ∧ t' = t) ∨
    (∃ j e₀ e₁ e₂, i = .gate j ∧ S[p]? = some (.coord e₀) ∧ S[p + 1]? = some (.coord e₁) ∧
      S[p + 2]? = some (.coord e₂) ∧ p' = p ∧ S' = S ∧ t' = t ++ [(j, e₀, e₁, e₂)]) := by
  cases i with
  | inc =>
    simp only [sstep, Option.some.injEq, SymState.mk.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  | dec =>
    simp only [sstep] at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, SymState.mk.injEq] at h
      exact Or.inr (Or.inl ⟨rfl, by omega, h.2.1.symm, h.2.2.symm⟩)
  | sw =>
    simp only [sstep] at h
    split at h
    · rename_i a c ha hc
      simp only [Option.some.injEq, SymState.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inl ⟨a, c, rfl, ha, hc, h.1.symm, h.2.1.symm, h.2.2.symm⟩))
    · exact absurd h (by simp)
  | fr =>
    simp only [sstep] at h
    split at h
    · rename_i b a c hb ha hc
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, a, c, rfl, hb, ha, hc, ?_⟩)))
      cases b
      · simp only [Bool.false_eq_true, if_false, Option.some.injEq, SymState.mk.injEq] at h ⊢
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
      · simp only [if_true, Option.some.injEq, SymState.mk.injEq] at h ⊢
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact absurd h (by simp)
  | gate j =>
    simp only [sstep] at h
    split at h
    · rename_i e₀ e₁ e₂ h₀ h₁ h₂
      simp only [Option.some.injEq, SymState.mk.injEq] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨j, e₀, e₁, e₂, rfl, h₀, h₁, h₂, h.1.symm, h.2.1.symm, h.2.2.symm⟩)))
    · exact absurd h (by simp)

/-! ### Locality -/

/-- A position at which a list has an entry lies inside the list. -/
theorem lt_length_of_getElem?_eq_some {α : Type} {l : List α} {k : ℕ} {a : α}
    (h : l[k]? = some a) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- A step that succeeds also succeeds, in the same way, with one more slot in front. -/
theorem sstep_cons {i : Instr N} {p p' : ℕ} {S S' : List (Slot X)}
    {t t' : List (Fin N × X × X × X)} (h : sstep i ⟨p, S, t⟩ = some ⟨p', S', t'⟩) (x : Slot X) :
    sstep i ⟨p + 1, x :: S, t⟩ = some ⟨p' + 1, x :: S', t'⟩ := by
  rcases sstep_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨a, c, rfl, ha, hc, rfl, rfl, rfl⟩ | ⟨b, a, c, rfl, hb, ha, hc, rfl, rfl, rfl⟩ |
    ⟨j, e₀, e₁, e₂, rfl, h₀, h₁, h₂, rfl, rfl, rfl⟩
  · rfl
  · exact sstep_dec _ _ _
  · rw [sstep_sw_of (a := a) (c := c) (by simpa using ha) (by simpa using hc)]
    simp
  · rw [sstep_fr_of (b := b) (a := a) (c := c) (by simpa using hb) (by simpa using ha)
      (by simpa using hc)]
    cases b <;> simp
  · rw [sstep_gate_of (e₀ := e₀) (e₁ := e₁) (e₂ := e₂) (by simpa using h₀) (by simpa using h₁)
      (by simpa using h₂)]

/-- A step that succeeds also succeeds, in the same way, with more slots behind. -/
theorem sstep_append {i : Instr N} {p p' : ℕ} {S S' : List (Slot X)}
    {t t' : List (Fin N × X × X × X)} (h : sstep i ⟨p, S, t⟩ = some ⟨p', S', t'⟩)
    (b : List (Slot X)) : sstep i ⟨p, S ++ b, t⟩ = some ⟨p', S' ++ b, t'⟩ := by
  rcases sstep_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨a, c, rfl, ha, hc, rfl, rfl, rfl⟩ | ⟨d, a, c, rfl, hd, ha, hc, rfl, rfl, rfl⟩ |
    ⟨j, e₀, e₁, e₂, rfl, h₀, h₁, h₂, rfl, rfl, rfl⟩
  · rfl
  · exact sstep_dec _ _ _
  · have l₀ := lt_length_of_getElem?_eq_some ha
    have l₁ := lt_length_of_getElem?_eq_some hc
    rw [sstep_sw_of (a := a) (c := c) (by rw [List.getElem?_append_left l₀, ha])
      (by rw [List.getElem?_append_left l₁, hc]), List.set_append_left _ _ l₀,
      List.set_append_left _ _ (by rw [List.length_set]; exact l₁)]
  · have l₁ := lt_length_of_getElem?_eq_some ha
    have l₂ := lt_length_of_getElem?_eq_some hc
    rw [sstep_fr_of (b := d) (a := a) (c := c)
      (by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some hd), hd])
      (by rw [List.getElem?_append_left l₁, ha]) (by rw [List.getElem?_append_left l₂, hc])]
    cases d
    · rfl
    · simp only [if_true]
      rw [List.set_append_left _ _ l₁, List.set_append_left _ _ (by rw [List.length_set]; exact l₂)]
  · rw [sstep_gate_of (e₀ := e₀) (e₁ := e₁) (e₂ := e₂)
      (by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h₀), h₀])
      (by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h₁), h₁])
      (by rw [List.getElem?_append_left (lt_length_of_getElem?_eq_some h₂), h₂])]

/-- A step that succeeds also succeeds, in the same way, after a longer log. -/
theorem sstep_log {i : Instr N} {p p' : ℕ} {S S' : List (Slot X)}
    {t t' : List (Fin N × X × X × X)} (h : sstep i ⟨p, S, t⟩ = some ⟨p', S', t'⟩)
    (t₀ : List (Fin N × X × X × X)) : sstep i ⟨p, S, t₀ ++ t⟩ = some ⟨p', S', t₀ ++ t'⟩ := by
  rcases sstep_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨a, c, rfl, ha, hc, rfl, rfl, rfl⟩ | ⟨d, a, c, rfl, hd, ha, hc, rfl, rfl, rfl⟩ |
    ⟨j, e₀, e₁, e₂, rfl, h₀, h₁, h₂, rfl, rfl, rfl⟩
  · rfl
  · exact sstep_dec _ _ _
  · rw [sstep_sw_of ha hc]
  · rw [sstep_fr_of hd ha hc]
  · rw [sstep_gate_of h₀ h₁ h₂, List.append_assoc]

/-- The state `s` with the slots `a` put in front of its slots, the slots `b` behind them, and
the log `t₀` before its log. -/
def SymState.frame (a b : List (Slot X)) (t₀ : List (Fin N × X × X × X)) (s : SymState N X) :
    SymState N X :=
  ⟨a.length + s.pos, a ++ s.slots ++ b, t₀ ++ s.log⟩

/-- A step that succeeds also succeeds, in the same way, inside a longer list of slots and after
a longer log. -/
theorem sstep_frame {i : Instr N} {s s' : SymState N X} (h : sstep i s = some s')
    (a b : List (Slot X)) (t₀ : List (Fin N × X × X × X)) :
    sstep i (s.frame a b t₀) = some (s'.frame a b t₀) := by
  obtain ⟨p, S, t⟩ := s
  obtain ⟨p', S', t'⟩ := s'
  have h₁ := sstep_log (sstep_append h b) t₀
  induction a with
  | nil => simpa [SymState.frame] using h₁
  | cons x a ih =>
    have := sstep_cons ih x
    simpa [SymState.frame, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

/-- A run that succeeds also succeeds, in the same way, inside a longer list of slots and after
a longer log. -/
theorem srun_frame {w : List (Instr N)} {s s' : SymState N X} (h : srun w s = some s')
    (a b : List (Slot X)) (t₀ : List (Fin N × X × X × X)) :
    srun w (s.frame a b t₀) = some (s'.frame a b t₀) := by
  induction w generalizing s with
  | nil =>
    rw [srun_nil] at h ⊢
    rw [Option.some.inj h]
  | cons i w ih =>
    rw [srun_cons] at h ⊢
    cases hi : sstep i s with
    | none => rw [hi] at h; exact absurd h (by simp)
    | some s₁ =>
      rw [hi, Option.bind_some] at h
      rw [sstep_frame hi, Option.bind_some]
      exact ih h

/-- A run on a window, started with an empty log, inside a longer list of slots and after a
log. -/
theorem srun_window {w : List (Instr N)} {p p' : ℕ} {S S' : List (Slot X)}
    {t' : List (Fin N × X × X × X)} (h : srun w ⟨p, S, []⟩ = some ⟨p', S', t'⟩)
    (a b : List (Slot X)) (t₀ : List (Fin N × X × X × X)) :
    srun w ⟨a.length + p, a ++ S ++ b, t₀⟩ = some ⟨a.length + p', a ++ S' ++ b, t₀ ++ t'⟩ := by
  simpa [SymState.frame] using srun_frame h a b t₀

/-! ### Moves of the pointer -/

/-- The pointer moves `k` places to the right. -/
theorem srun_inc (k p : ℕ) (S : List (Slot X)) (t : List (Fin N × X × X × X)) :
    srun (List.replicate k (.inc : Instr N)) ⟨p, S, t⟩ = some ⟨p + k, S, t⟩ := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, srun_cons, sstep_inc, Option.bind_some, ih]
    congr 2
    omega

/-- The pointer moves `k` places to the left. -/
theorem srun_dec (k p : ℕ) (S : List (Slot X)) (t : List (Fin N × X × X × X)) :
    srun (List.replicate k (.dec : Instr N)) ⟨p + k, S, t⟩ = some ⟨p, S, t⟩ := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, srun_cons, ← Nat.add_assoc, sstep_dec, Option.bind_some, ih]

/-! ### Sliding a slot -/

/-- A slot slides to the right over the slots `u`. -/
theorem srun_slide (a : Slot X) (u rest : List (Slot X)) :
    srun (slide u.length : List (Instr N)) ⟨0, a :: (u ++ rest), []⟩ =
      some ⟨u.length, u ++ a :: rest, []⟩ := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have h₁ : srun ([.sw, .inc] : List (Instr N)) ⟨0, a :: x :: (u ++ rest), []⟩ =
        some ⟨1, x :: a :: (u ++ rest), []⟩ := rfl
    have h₂ := srun_window ih [x] [] []
    rw [List.length_cons, slide, rep_succ]
    refine srun_append_of h₁ ?_
    simpa [slide, Nat.add_comm] using h₂

/-- A slot slides to the left over the slots `u`. -/
theorem srun_slideL (a : Slot X) (u rest : List (Slot X)) :
    srun (slideL u.length : List (Instr N)) ⟨u.length, u ++ a :: rest, []⟩ =
      some ⟨0, a :: (u ++ rest), []⟩ := by
  induction u using List.reverseRecOn generalizing rest with
  | nil => rfl
  | append_singleton u x ih =>
    have h₀ : srun ([.dec, .sw] : List (Instr N)) ⟨1, x :: a :: rest, []⟩ =
        some ⟨0, a :: x :: rest, []⟩ := rfl
    have h₁ := srun_window h₀ u [] []
    have h₂ := ih (x :: rest)
    rw [List.length_append, List.length_singleton, slideL, rep_succ]
    refine srun_append_of (s₁ := ⟨u.length, u ++ a :: x :: rest, []⟩) ?_ ?_
    · simpa using h₁
    · simpa [slideL] using h₂

/-! ### Rotations and exchanges under a control bit -/

/-- The word `crot` for one more slot. -/
theorem crot_succ (m : ℕ) :
    (crot (m + 2) : List (Instr N)) = [.fr, .sw, .inc] ++ crot (m + 1) := by
  simp [crot, rep_succ]

/-- A control bit passes the slots `x :: u` and, when it is set, carries `x` to their end. -/
theorem srun_crot (b : Bool) (x : Slot X) (u rest : List (Slot X)) :
    srun (crot (u.length + 1) : List (Instr N)) ⟨0, .bit b :: x :: (u ++ rest), []⟩ =
      some ⟨u.length + 1, (if b then u ++ [x] else x :: u) ++ .bit b :: rest, []⟩ := by
  induction u generalizing x with
  | nil => cases b <;> rfl
  | cons y u ih =>
    rw [List.length_cons, crot_succ]
    cases b
    · have h₁ : srun ([.fr, .sw, .inc] : List (Instr N))
          ⟨0, .bit false :: x :: y :: (u ++ rest), []⟩ =
          some ⟨1, x :: .bit false :: y :: (u ++ rest), []⟩ := rfl
      have h₂ := srun_window (ih y) [x] [] []
      refine srun_append_of h₁ ?_
      simpa [Nat.add_comm] using h₂
    · have h₁ : srun ([.fr, .sw, .inc] : List (Instr N))
          ⟨0, .bit true :: x :: y :: (u ++ rest), []⟩ =
          some ⟨1, y :: .bit true :: x :: (u ++ rest), []⟩ := rfl
      have h₂ := srun_window (ih x) [y] [] []
      refine srun_append_of h₁ ?_
      simpa [Nat.add_comm] using h₂

/-- A control bit passes a block of slots, rotates it by one place when it is set, and returns;
this `k` times. -/
theorem srun_rotations (b : Bool) (l rest : List (Slot X)) (hl : l ≠ []) (k : ℕ) :
    srun (rep k (crot l.length ++ slideL l.length) : List (Instr N))
        ⟨0, .bit b :: (l ++ rest), []⟩ =
      some ⟨0, .bit b :: ((if b then l.rotate k else l) ++ rest), []⟩ := by
  induction k with
  | zero => cases b <;> simp [rep_zero, srun_nil]
  | succ k ih =>
    rw [rep_succ']
    refine srun_append_of ih ?_
    set l' := if b then l.rotate k else l with hl'
    have hlen : l'.length = l.length := by
      rw [hl']; split <;> simp
    have hne : l' ≠ [] := by
      intro h
      rw [h] at hlen
      exact hl (List.length_eq_zero_iff.mp hlen.symm)
    obtain ⟨x, u, hxu⟩ := List.exists_cons_of_ne_nil hne
    have h₁ := srun_crot (N := N) b x u rest
    have h₂ := srun_slideL (N := N) (.bit b) (if b then u ++ [x] else x :: u) rest
    have hlen₂ : (if b then u ++ [x] else x :: u).length = l.length := by
      rw [← hlen, hxu]; split <;> simp
    rw [hlen₂] at h₂
    have hlen₃ : u.length + 1 = l.length := by rw [← hlen, hxu]; rfl
    rw [hlen₃] at h₁
    rw [hxu]
    refine (srun_append_of h₁ h₂).trans ?_
    congr 3
    cases b
    · simp only [Bool.false_eq_true, if_false] at hl' ⊢
      rw [← hxu, hl']
    · simp only [if_true] at hl' ⊢
      rw [← List.rotate_rotate, ← hl', hxu, List.rotate_cons_succ, List.rotate_zero]

/-- A control bit exchanges, when it is set, two blocks of slots of the same length. -/
theorem srun_cswap (b : Bool) (u v rest : List (Slot X)) (h : u.length = v.length) :
    srun (cswap u.length : List (Instr N)) ⟨0, .bit b :: (u ++ v ++ rest), []⟩ =
      some ⟨0, .bit b :: ((if b then v ++ u else u ++ v) ++ rest), []⟩ := by
  by_cases hu : u = []
  · subst hu
    have hv : v = [] := List.length_eq_zero_iff.mp h.symm
    subst hv
    cases b <;> rfl
  · have hne : u ++ v ≠ [] := by simp [hu]
    have hlen : (u ++ v).length = 2 * u.length := by rw [List.length_append, ← h]; omega
    have := srun_rotations (N := N) b (u ++ v) rest hne u.length
    rw [hlen] at this
    rw [cswap, this, List.rotate_append_length_eq]

/-! ### Relabelling gates and simulated qubits -/

/-- An instruction with its gate relabelled along `g`. -/
def Instr.map {N' : ℕ} (g : Fin N → Fin N') : Instr N → Instr N'
  | .inc => .inc
  | .dec => .dec
  | .sw => .sw
  | .fr => .fr
  | .gate i => .gate (g i)

/-- A slot with its simulated qubit relabelled along `f`. -/
def Slot.map {Y : Type} (f : X → Y) : Slot X → Slot Y
  | .bit b => .bit b
  | .coord e => .coord (f e)

/-- A symbolic state with its gates relabelled along `g` and its simulated qubits along `f`. -/
def SymState.map {N' : ℕ} {Y : Type} (g : Fin N → Fin N') (f : X → Y) (s : SymState N X) :
    SymState N' Y :=
  ⟨s.pos, s.slots.map (Slot.map f), s.log.map fun t => (g t.1, f t.2.1, f t.2.2.1, f t.2.2.2)⟩

/-- A step that succeeds also succeeds, in the same way, after a relabelling of the gates and of
the simulated qubits. -/
theorem sstep_map {N' : ℕ} {Y : Type} (g : Fin N → Fin N') (f : X → Y) {i : Instr N}
    {s s' : SymState N X} (h : sstep i s = some s') :
    sstep (i.map g) (s.map g f) = some (s'.map g f) := by
  obtain ⟨p, S, t⟩ := s
  obtain ⟨p', S', t'⟩ := s'
  rcases sstep_cases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨a, c, rfl, ha, hc, rfl, rfl, rfl⟩ | ⟨d, a, c, rfl, hd, ha, hc, rfl, rfl, rfl⟩ |
    ⟨j, e₀, e₁, e₂, rfl, h₀, h₁, h₂, rfl, rfl, rfl⟩
  · rfl
  · exact sstep_dec _ _ _
  · simp only [SymState.map, Instr.map]
    rw [sstep_sw_of (a := Slot.map f a) (c := Slot.map f c) (by rw [List.getElem?_map, ha]; rfl)
      (by rw [List.getElem?_map, hc]; rfl), List.map_set, List.map_set]
  · simp only [SymState.map, Instr.map]
    rw [sstep_fr_of (b := d) (a := Slot.map f a) (c := Slot.map f c)
      (by rw [List.getElem?_map, hd]; rfl) (by rw [List.getElem?_map, ha]; rfl)
      (by rw [List.getElem?_map, hc]; rfl)]
    cases d
    · rfl
    · simp only [if_true]
      rw [List.map_set, List.map_set]
  · simp only [SymState.map, Instr.map]
    rw [sstep_gate_of (e₀ := f e₀) (e₁ := f e₁) (e₂ := f e₂) (by rw [List.getElem?_map, h₀]; rfl)
      (by rw [List.getElem?_map, h₁]; rfl) (by rw [List.getElem?_map, h₂]; rfl), List.map_append]
    rfl

/-- A run that succeeds also succeeds, in the same way, after a relabelling of the gates and of
the simulated qubits. -/
theorem srun_map {N' : ℕ} {Y : Type} (g : Fin N → Fin N') (f : X → Y) {w : List (Instr N)}
    {s s' : SymState N X} (h : srun w s = some s') :
    srun (w.map (Instr.map g)) (s.map g f) = some (s'.map g f) := by
  induction w generalizing s with
  | nil =>
    rw [srun_nil] at h
    rw [List.map_nil, srun_nil, Option.some.inj h]
  | cons i w ih =>
    rw [srun_cons] at h
    rw [List.map_cons, srun_cons]
    cases hi : sstep i s with
    | none => rw [hi] at h; exact absurd h (by simp)
    | some s₁ =>
      rw [hi, Option.bind_some] at h
      rw [sstep_map g f hi, Option.bind_some]
      exact ih h

/-- Relabelling commutes with repetition. -/
theorem map_rep {α β : Type} (f : α → β) (k : ℕ) (w : List α) :
    (rep k w).map f = rep k (w.map f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, rep_succ, List.map_append, ih]

variable {N' : ℕ} (g : Fin N → Fin N')

/-- The word `slide` has no gate to relabel. -/
theorem map_slide (k : ℕ) : (slide k : List (Instr N)).map (Instr.map g) = slide k := by
  simp [slide, map_rep, Instr.map]

/-- The word `slideL` has no gate to relabel. -/
theorem map_slideL (k : ℕ) : (slideL k : List (Instr N)).map (Instr.map g) = slideL k := by
  simp [slideL, map_rep, Instr.map]

/-- The word `crot` has no gate to relabel. -/
theorem map_crot (k : ℕ) : (crot k : List (Instr N)).map (Instr.map g) = crot k := by
  simp [crot, map_rep, Instr.map]

/-- The word `cswap` has no gate to relabel. -/
theorem map_cswap (k : ℕ) : (cswap k : List (Instr N)).map (Instr.map g) = cswap k := by
  simp [cswap, map_rep, map_crot, map_slideL]

/-- The word `toCopy` has no gate to relabel. -/
theorem map_toCopy : (toCopy : List (Instr N)).map (Instr.map g) = toCopy := by
  simp [toCopy, moveL, List.map_flatMap, map_slideL, Instr.map]

/-- The word `fromCopy` has no gate to relabel. -/
theorem map_fromCopy : (fromCopy : List (Instr N)).map (Instr.map g) = fromCopy := by
  simp [fromCopy, moveR, List.map_flatMap, map_slide, Instr.map]

/-! ### The gadget of a gate flag -/

deriving instance DecidableEq for SymState

/-- The gadget of the flag of the gate `i` after the flag has passed the counter. -/
def gateCore (i : Fin N) : List (Instr N) :=
  toCopy ++ cswap 15 ++ [.inc] ++ rep 5 [.gate i, .inc, .inc, .inc] ++
    List.replicate 16 .dec ++ cswap 15 ++ fromCopy ++ slide 15

/-- The gadget of a gate flag: the flag passes the counter, then does its work. -/
theorem gateGadget_eq (i : Fin N) : gateGadget i = slide 6 ++ gateCore i := by
  simp [gateGadget, gateCore, List.append_assoc]

/-- Relabelling the gate of the gadget of a gate flag. -/
theorem map_gateCore (i : Fin N) : (gateCore i).map (Instr.map g) = gateCore (g i) := by
  simp [gateCore, map_rep, map_toCopy, map_fromCopy, map_cswap, map_slide, Instr.map]

/-- The work of a gate flag on the bench `0, …, 14` and the three groups `15, …, 29`, by
evaluation. -/
theorem srun_gateCore_closed (b : Bool) :
    srun (gateCore (0 : Fin 1)) ⟨0, .bit b :: (List.range 30).map Slot.coord, []⟩ =
      some ⟨15, (List.range 15).map Slot.coord ++ .bit b :: (List.range' 15 15).map Slot.coord,
        if b then [(0, 15, 20, 25), (0, 16, 21, 26), (0, 17, 22, 27), (0, 18, 23, 28),
          (0, 19, 24, 29)]
        else [(0, 0, 1, 2), (0, 3, 4, 5), (0, 6, 7, 8), (0, 9, 10, 11), (0, 12, 13, 14)]⟩ := by
  cases b <;> decide +kernel

/-- The gadget of the flag of the gate `i`, with the bit `b`: the flag passes the counter `K`
and the bench `x 0, …, x 14` (three qubits for each copy); the gate is recorded at the bench of
each copy when `b = false`, and at the qubits of each copy in the three groups `x 15, …, x 29`
(five qubits each) when `b = true`. -/
theorem srun_gateGadget (i : Fin N) (b : Bool) (K : List (Slot X)) (hK : K.length = 6)
    (x : ℕ → X) (rest : List (Slot X)) :
    srun (gateGadget i)
        ⟨0, .bit b :: (K ++ (((List.range 30).map fun k => Slot.coord (x k)) ++ rest)), []⟩ =
      some ⟨21, K ++ (((List.range 15).map fun k => Slot.coord (x k)) ++
          .bit b :: (((List.range' 15 15).map fun k => Slot.coord (x k)) ++ rest)),
        if b then [(i, x 15, x 20, x 25), (i, x 16, x 21, x 26), (i, x 17, x 22, x 27),
          (i, x 18, x 23, x 28), (i, x 19, x 24, x 29)]
        else [(i, x 0, x 1, x 2), (i, x 3, x 4, x 5), (i, x 6, x 7, x 8), (i, x 9, x 10, x 11),
          (i, x 12, x 13, x 14)]⟩ := by
  have h₁ := srun_slide (N := N) (.bit b) K
    (((List.range 30).map fun k => Slot.coord (x k)) ++ rest)
  rw [hK] at h₁
  have h₂ := srun_window (srun_map (fun _ : Fin 1 => i) x (srun_gateCore_closed b)) K rest []
  rw [map_gateCore] at h₂
  rw [gateGadget_eq]
  refine srun_append_of h₁ ?_
  rw [hK] at h₂
  cases b
  · simpa [SymState.map, Slot.map, Function.comp_def] using h₂
  · simpa [SymState.map, Slot.map, Function.comp_def] using h₂

/-! ### The end of the universal circuit -/

/-- Relabelling the gates of the end of the universal circuit. -/
theorem map_finalWord (iX iF : Fin N) :
    (finalWord iX iF).map (Instr.map g) = finalWord (g iX) (g iF) := by
  simp [finalWord, map_rep, map_slideL, List.map_flatMap, Instr.map]

/-- The end of the universal circuit on the counter `0, …, 5`, the bench `6, …, 20` and the
first group `21, …, 25`, by evaluation. -/
theorem srun_finalWord_closed :
    srun (finalWord (0 : Fin 2) 1) ⟨0, (List.range 26).map Slot.coord, []⟩ =
      some ⟨0, (0 :: List.range' 21 5 ++ List.range' 1 20).map Slot.coord,
        [(0, 1, 2, 3), (0, 2, 3, 4), (0, 3, 4, 5)] ++
          (List.range 5).flatMap fun t =>
            [(1, 21 + t, 4, 5), (1, 21 + t, 3, 4), (1, 21 + t, 2, 3), (1, 21 + t, 1, 2),
              (1, 21 + t, 0, 1)]⟩ := by
  decide +kernel

/-- The end of the universal circuit, on the counter `x 0, …, x 5`, the bench
`x 6, …, x 20` and the first group `x 21, …, x 25` of the rings: the first qubit of the counter
ends at the qubit `0`, and the recorded gates are three NOT gates on the counter and, for each
qubit of the group, five FREDKIN gates that it controls. -/
theorem srun_finalWord (iX iF : Fin N) (x : ℕ → X) (rest : List (Slot X)) :
    srun (finalWord iX iF) ⟨0, ((List.range 26).map fun k => Slot.coord (x k)) ++ rest, []⟩ =
      some ⟨0, ((0 :: List.range' 21 5 ++ List.range' 1 20).map fun k => Slot.coord (x k)) ++ rest,
        [(iX, x 1, x 2, x 3), (iX, x 2, x 3, x 4), (iX, x 3, x 4, x 5)] ++
          (List.range 5).flatMap fun t =>
            [(iF, x (21 + t), x 4, x 5), (iF, x (21 + t), x 3, x 4), (iF, x (21 + t), x 2, x 3),
              (iF, x (21 + t), x 1, x 2), (iF, x (21 + t), x 0, x 1)]⟩ := by
  have h := srun_window (srun_map ![iX, iF] x srun_finalWord_closed) [] rest []
  rw [map_finalWord] at h
  simpa [SymState.map, Slot.map, Function.comp_def, List.map_flatMap] using h

end Complexity.CircuitAcceptance
