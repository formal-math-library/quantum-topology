/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Development
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.FinCases

/-!
# Normal forms of words in the development and positivity

Every word of moves is similar to one of the form prefix, body, suffix, where the body is a
concatenation of the two turns `rot · glue` and `rot · rot · glue`, the prefix is empty or one
gluing and the suffix is at most two rotations.  The two turns act by triangular matrices with
positive entries, up to one sign pattern.  Hence every coordinate of a developed cusp is, up to
sign, positive or zero, with the sign of the integer coordinate, and the coordinate against the
starting cusp vanishes only for a power of the parabolic move around that cusp.

## Main results

* `Cluster.Farey.Chart.exists_sim_normalWord`: the normal form.
* `Cluster.Farey.Chart.agree_act_fst`: the first coordinate of a developed cusp agrees in sign
  with that of the integer cusp.
* `Cluster.Farey.Chart.exists_sim_of_actInt_fst_eq_zero`: it is zero only for powers of the
  parabolic around the starting cusp.
-/

namespace Cluster.Farey

/-- The turn of one of the two kinds: `rot · glue` for `false`, `rot · rot · glue` for `true`. -/
def turn : Bool → List Move
  | false => [.rot, .glue]
  | true => [.rot, .rot, .glue]

/-- The concatenation of a list of turns. -/
def turns : List Bool → List Move
  | [] => []
  | b :: l => turn b ++ turns l

/-- The suffixes of normal words. -/
def tail : Fin 3 → List Move
  | 0 => []
  | 1 => [.rot]
  | 2 => [.rot, .rot]

/-- A normal word: a prefix, turns and a suffix. -/
def normalWord (p : Bool) (l : List Bool) (i : Fin 3) : List Move :=
  (if p then [Move.glue] else []) ++ turns l ++ tail i

/-- Repeated turns of one kind. -/
theorem turns_replicate_succ (b : Bool) (n : ℕ) :
    turns (List.replicate (n + 1) b) = turn b ++ turns (List.replicate n b) :=
  rfl

/-- A gluing, turns of the second kind and two rotations make a power of the inverse of the turn
of the first kind. -/
theorem glue_turns_true_tail (n : ℕ) :
    normalWord true (List.replicate n true) 2 =
      (List.replicate (n + 1) [Move.glue, Move.rot, Move.rot]).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n + 1), List.flatten_cons, ← ih]
    simp [normalWord, turns_replicate_succ, turn]

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- Every word is similar to a normal word. -/
theorem exists_sim_normalWord (d : D) (w : List Move) :
    ∃ p l i, C.Sim d w (normalWord p l i) := by
  induction w generalizing d with
  | nil => exact ⟨false, [], 0, Sim.refl d _⟩
  | cons m w ih =>
    cases m with
    | glue =>
      obtain ⟨p, l, i, h⟩ := ih (C.glue d)
      have h' : C.Sim d ([.glue] ++ w) ([.glue] ++ normalWord p l i) :=
        Sim.append_left [.glue] h
      cases p with
      | false => exact ⟨true, l, i, h'⟩
      | true =>
        refine ⟨false, l, i, h'.trans ?_⟩
        simpa [normalWord] using (C.sim_glue_glue d).append_right (turns l ++ tail i)
    | rot =>
      obtain ⟨p, l, i, h⟩ := ih (C.rot d)
      have h' : C.Sim d ([.rot] ++ w) ([.rot] ++ normalWord p l i) :=
        Sim.append_left [.rot] h
      cases p with
      | true =>
        refine ⟨false, false :: l, i, ?_⟩
        simpa [normalWord, turns, turn] using h'
      | false =>
        cases l with
        | nil =>
          match i, h' with
          | 0, h' => exact ⟨false, [], 1, by simpa [normalWord, turns, tail] using h'⟩
          | 1, h' => exact ⟨false, [], 2, by simpa [normalWord, turns, tail] using h'⟩
          | 2, h' =>
            refine ⟨false, [], 0, h'.trans ?_⟩
            simpa [normalWord, turns, tail] using C.sim_rot_rot_rot d
        | cons b l =>
          cases b with
          | false =>
            refine ⟨false, true :: l, i, ?_⟩
            simpa [normalWord, turns, turn] using h'
          | true =>
            refine ⟨true, l, i, h'.trans ?_⟩
            simpa [normalWord, turns, turn] using
              (C.sim_rot_rot_rot d).append_right ([Move.glue] ++ turns l ++ tail i)

/-- A vector and an integer vector are in the positive cone of the turns or in its negative: for
the sign `ε`, the first coordinates times `ε` and the negatives of the second ones times `ε`
agree with nonnegative integers, not both zero. -/
def InCone (ε : ℤ) (v : L × L) (n : ℤ × ℤ) : Prop :=
  Agree C.pos ((ε : L) * v.1) (ε * n.1) ∧ Agree C.pos (-((ε : L) * v.2)) (-(ε * n.2)) ∧
    0 ≤ ε * n.1 ∧ ε * n.2 ≤ 0 ∧ ε * (n.1 - n.2) ≠ 0

/-- The first turn on vectors. -/
theorem act_turn_false (d : D) (v : L × L) :
    C.act d (turn false) v =
      (-(C.cornerA d * C.y (C.rot d) * v.1), -v.2 + C.cornerB d * C.y (C.rot d) * v.1) := by
  simp only [turn, act]
  ext <;> ring

/-- The second turn on vectors. -/
theorem act_turn_true (d : D) (v : L × L) :
    C.act d (turn true) v =
      (C.cornerA d * v.2 - C.y (C.rot (C.rot d)) * v.1, -(C.cornerB d * v.2)) := by
  have h1 := C.x_ne_zero d
  have h2 := C.x_ne_zero (C.rot d)
  have h3 := C.x_ne_zero (C.rot (C.rot d))
  simp only [turn, act, cornerA, cornerB, C.rot_rot_rot]
  ext <;> field_simp
  all_goals ring

/-- The first turn on integer vectors. -/
theorem actInt_turn_false (n : ℤ × ℤ) : actInt (turn false) n = (-n.1, -n.2 + n.1) := rfl

/-- The second turn on integer vectors. -/
theorem actInt_turn_true (n : ℤ × ℤ) : actInt (turn true) n = (n.2 - n.1, -n.2) := by
  simp only [turn, actInt]
  ext <;> simp
  all_goals ring

variable {C}

/-- A turn keeps the cone, changing the sign. -/
theorem InCone.turn {ε : ℤ} {d : D} (b : Bool) {v : L × L} {n : ℤ × ℤ} (h : C.InCone ε v n) :
    C.InCone (-ε) (C.act d (Farey.turn b) v) (actInt (Farey.turn b) n) := by
  obtain ⟨h1, h2, hn1, hn2, hne⟩ := h
  cases b with
  | false =>
    rw [act_turn_false, actInt_turn_false]
    have hy := C.mono_mem_pos (C.y_mem (C.rot d))
    refine ⟨?_, ?_, by simpa using hn1, by linarith, ?_⟩
    · convert h1.mul_mem_left (C.mul_mem_one (C.cornerA_mem d) hy).1 (C.mul_mem_one (C.cornerA_mem d) hy).2 using 1
      · push_cast; ring
      · ring
    · convert h2.add (h1.mul_mem_left (C.mul_mem_one (C.cornerB_mem d) hy).1 (C.mul_mem_one (C.cornerB_mem d) hy).2)
        (mul_nonneg (by linarith) hn1) using 1
      · push_cast; ring
      · ring
    · intro h
      apply hne
      linarith
  | true =>
    rw [act_turn_true, actInt_turn_true]
    have hy := C.mono_mem_pos (C.y_mem (C.rot (C.rot d)))
    refine ⟨?_, ?_, by linarith, by linarith, ?_⟩
    · convert (h2.mul_mem_left (C.cornerA_mem d).1 (C.cornerA_mem d).2).add (h1.mul_mem_left hy.1 hy.2)
        (mul_nonneg (by linarith) hn1) using 1
      · push_cast; ring
      · ring
    · convert h2.mul_mem_left (C.cornerB_mem d).1 (C.cornerB_mem d).2 using 1
      · push_cast; ring
      · ring
    · intro h
      apply hne
      linarith

/-- Turns keep the cone. -/
theorem InCone.turns (d : D) (l : List Bool) {ε : ℤ} {v : L × L} {n : ℤ × ℤ}
    (h : C.InCone ε v n) :
    C.InCone ((-1) ^ l.length * ε) (C.act d (Farey.turns l) v) (actInt (Farey.turns l) n) := by
  induction l generalizing d with
  | nil => simpa [Farey.turns, act, actInt] using h
  | cons b l ih =>
    rw [Farey.turns, act_append, actInt_append]
    simpa [pow_succ, mul_comm, mul_left_comm] using (ih _).turn b

variable (C)

/-- The suffixes send the starting cusp into the cone. -/
theorem inCone_tail (d : D) (i : Fin 3) :
    C.InCone (-1) (C.act d (tail i) (0, 1)) (actInt (tail i) (0, 1)) := by
  match i with
  | 0 =>
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt], by simp [tail, actInt]⟩
    · simpa [tail, act, actInt] using (Agree.zero (S := C.pos))
    · simpa [tail, act, actInt] using Agree.of_mem C.pos.one_mem C.pos.value_one
  | 1 =>
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt], by simp [tail, actInt]⟩
    · simpa [tail, act, actInt] using Agree.of_mem (C.cornerA_mem d).1 (C.cornerA_mem d).2
    · simpa [tail, act, actInt] using Agree.of_mem (C.cornerB_mem d).1 (C.cornerB_mem d).2
  | 2 =>
    have h1 := C.x_ne_zero d
    have h2 := C.x_ne_zero (C.rot d)
    have h3 := C.x_ne_zero (C.rot (C.rot d))
    refine ⟨?_, ?_, by simp [tail, actInt], by simp [tail, actInt], by simp [tail, actInt]⟩
    · have : C.cornerA d * C.cornerB (C.rot d) = 1 := by
        simp only [cornerA, cornerB, C.rot_rot_rot]
        field_simp
      simpa [tail, act, actInt, this] using Agree.of_mem C.pos.one_mem C.pos.value_one
    · have : -C.cornerA (C.rot d) + C.cornerB d * C.cornerB (C.rot d) = 0 := by
        simp only [cornerA, cornerB, C.rot_rot_rot]
        field_simp
        ring
      simpa [tail, act, actInt, this] using (Agree.zero (S := C.pos))

/-- Turns and a suffix send the starting cusp into the cone. -/
theorem inCone_turns_tail (d : D) (l : List Bool) (i : Fin 3) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      C.InCone ε (C.act d (turns l ++ tail i) (0, 1)) (actInt (turns l ++ tail i) (0, 1)) := by
  refine ⟨_, ?_, by rw [act_append, actInt_append]; exact (C.inCone_tail _ i).turns d l⟩
  rcases neg_one_pow_eq_or ℤ l.length with h | h <;> simp [h]

/-- The first coordinate of a developed cusp agrees in sign with the first coordinate of the
integer cusp. -/
theorem agree_act_fst (d : D) (w : List Move) :
    Agree C.pos (C.act d w (0, 1)).1 (actInt w (0, 1)).1 := by
  obtain ⟨p, l, i, -, η, hη, m, hm, ha, hi⟩ := C.exists_sim_normalWord d w
  suffices h : Agree C.pos (C.act d (normalWord p l i) (0, 1)).1
      (actInt (normalWord p l i) (0, 1)).1 by
    rw [ha, hi]
    rcases hη with rfl | rfl
    · simpa using h.mul_mem_left (C.mono_le hm) (C.value_mono hm)
    · simpa using (h.mul_mem_left (C.mono_le hm) (C.value_mono hm)).neg
  cases p with
  | false =>
    obtain ⟨ε, hε, h, -⟩ := C.inCone_turns_tail d l i
    rcases hε with rfl | rfl
    · simpa [normalWord] using h
    · simpa [normalWord] using h.neg
  | true =>
    obtain ⟨ε, hε, -, h, -⟩ := C.inCone_turns_tail (C.glue d) l i
    have h' : Agree C.pos (-(C.act (C.glue d) (turns l ++ tail i) (0, 1)).2)
        (-(actInt (turns l ++ tail i) (0, 1)).2) := by
      rcases hε with rfl | rfl
      · simpa using h
      · simpa using h.neg
    simpa [normalWord, act, actInt] using h'

/-- The integer coordinates of turns and a suffix at the starting cusp: the first is zero only for
turns of the first kind and no suffix, the second only for turns of the second kind and two
rotations. -/
theorem eq_replicate_of_actInt_turns_tail_eq_zero (l : List Bool) (i : Fin 3) :
    ((actInt (turns l ++ tail i) (0, 1)).1 = 0 → l = List.replicate l.length false ∧ i = 0) ∧
      ((actInt (turns l ++ tail i) (0, 1)).2 = 0 → l = List.replicate l.length true ∧ i = 2) := by
  -- the invariant: after negation by a sign the first coordinate is `≥ 0`, the second `≤ 0`
  have hcone : ∀ l : List Bool, ∀ i : Fin 3,
      let n := actInt (turns l ++ tail i) (0, 1)
      (0 ≤ n.1 ∧ n.2 ≤ 0 ∨ n.1 ≤ 0 ∧ 0 ≤ n.2) ∧ n.1 - n.2 ≠ 0 := by
    intro l i
    induction l with
    | nil => fin_cases i <;> simp [turns, tail, actInt]
    | cons b l ih =>
      obtain ⟨h, hne⟩ := ih
      rw [turns, List.append_assoc, actInt_append]
      cases b <;> simp only [actInt_turn_false, actInt_turn_true] <;> omega
  induction l with
  | nil => fin_cases i <;> simp [turns, tail, actInt]
  | cons b l ih =>
    obtain ⟨h, hne⟩ := hcone l i
    rw [turns, List.append_assoc, actInt_append]
    cases b with
    | false =>
      rw [actInt_turn_false]
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · obtain ⟨hl, hi⟩ := ih.1 (neg_eq_zero.1 h0)
        refine ⟨?_, hi⟩
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons false) hl
      · simp only at h0
        omega
    | true =>
      rw [actInt_turn_true]
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · simp only at h0
        omega
      · obtain ⟨hl, hi⟩ := ih.2 (neg_eq_zero.1 h0)
        refine ⟨?_, hi⟩
        simp only [List.length_cons, List.replicate_succ]
        exact congrArg (List.cons true) hl

/-- A word whose integer cusp is the starting one is similar to a power of the turn around it or
of its inverse. -/
theorem exists_sim_of_actInt_fst_eq_zero (d : D) (w : List Move)
    (hw : (actInt w (0, 1)).1 = 0) :
    ∃ n, C.Sim d w (List.replicate n (turn false)).flatten ∨
      C.Sim d w (List.replicate n [Move.glue, Move.rot, Move.rot]).flatten := by
  obtain ⟨p, l, i, h⟩ := C.exists_sim_normalWord d w
  have h0 : (actInt (normalWord p l i) (0, 1)).1 = 0 := by
    obtain ⟨-, ε, hε, -, -, -, hi⟩ := h
    rw [hi] at hw
    rcases hε with rfl | rfl <;> simpa using hw
  cases p with
  | false =>
    obtain ⟨hl, rfl⟩ :=
      (eq_replicate_of_actInt_turns_tail_eq_zero l i).1 (by simpa [normalWord] using h0)
    refine ⟨l.length, Or.inl ?_⟩
    have key : ∀ n, normalWord false (List.replicate n false) 0 =
        (List.replicate n (turn false)).flatten := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ (a := turn false), List.flatten_cons, ← ih]
        simp [normalWord, turns_replicate_succ, tail]
    rwa [hl, key] at h
  | true =>
    have h0' : (actInt (turns l ++ tail i) (0, 1)).2 = 0 := by
      simpa [normalWord, actInt] using h0
    obtain ⟨hl, rfl⟩ := (eq_replicate_of_actInt_turns_tail_eq_zero l i).2 h0'
    refine ⟨l.length + 1, Or.inr ?_⟩
    rwa [hl, glue_turns_true_tail] at h

end Chart

end Cluster.Farey
