import Canon.Lemmas.Complexity.CircuitAcceptance.Code
import Canon.Lemmas.Complexity.CircuitAcceptance.Flags

/-!
# The symbolic run of the universal circuit on a program

On the program of a circuit `c` the word `uword` of the universal circuit runs without failure:
the flags of each symbol rotate the rings or apply a gate, the recorded gates are those of
`fullTrace`, and at the end the first qubit of the majority counter is at the qubit `0` of the
register (`Complexity.CircuitAcceptance.srun_uword`).
-/

namespace Complexity.CircuitAcceptance

variable {N : ℕ}

/-! ### The work block -/

/-- The slots of the majority counter. -/
def counterSlots (L : ℕ) : List (Slot (Coord L)) :=
  (List.finRange 6).map fun k => .coord (.inl k)

/-- The slots of the benches, copy by copy. -/
def benchSlots (L : ℕ) : List (Slot (Coord L)) :=
  (List.finRange 5).flatMap fun j => (List.range 3).map fun q => .coord (rcoord L j q)

/-- The slots of the qubits `q` of the five rings. -/
def groupSlots (L q : ℕ) : List (Slot (Coord L)) :=
  (List.finRange 5).map fun j => .coord (rcoord L j (q + 3))

/-- The groups of the rings after `r` rotations to the left. -/
def ringGroups (L r : ℕ) : List (List (Slot (Coord L))) :=
  (List.range L).map fun q => groupSlots L ((q + r) % L)

/-- The slots of the work block after `r` rotations to the left. -/
def block (L r : ℕ) : List (Slot (Coord L)) :=
  counterSlots L ++ (benchSlots L ++ (ringGroups L r).flatten)

/-- The counter has six slots. -/
theorem length_counterSlots (L : ℕ) : (counterSlots L).length = 6 := by
  simp [counterSlots]

/-- The benches have fifteen slots. -/
theorem length_benchSlots (L : ℕ) : (benchSlots L).length = 15 := rfl

/-- A group has five slots. -/
theorem length_groupSlots (L q : ℕ) : (groupSlots L q).length = 5 := by
  simp [groupSlots]

/-- The work qubits in their initial order are the work block without rotation. -/
theorem map_coord_coordList (L : ℕ) : (coordList L).map Slot.coord = block L 0 := by
  have h₁ : ((List.finRange 6).map Sum.inl).map Slot.coord = counterSlots L := by
    simp [counterSlots]
  have h₂ : (List.flatMap (fun j => (List.range 3).map (rcoord L j)) (List.finRange 5)).map
      Slot.coord = benchSlots L := by
    rw [List.map_flatMap]
    rfl
  have h₃ : (List.flatMap (fun p => (List.finRange 5).map fun j => rcoord L j (p + 3))
      (List.range L)).map Slot.coord = (ringGroups L 0).flatten := by
    rw [List.map_flatMap, List.flatMap_def, ringGroups]
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [show (q + 0) % L = q from Nat.mod_eq_of_lt (List.mem_range.mp hq), groupSlots,
      List.map_map]
    rfl
  rw [coordList, block, List.map_append, List.map_append, h₁, h₂, h₃, List.append_assoc]

/-- The groups of the rings, the first one apart. -/
theorem ringGroups_succ (n r : ℕ) :
    ringGroups (n + 1) r = groupSlots (n + 1) (r % (n + 1)) ::
      (List.range n).map fun q => groupSlots (n + 1) ((q + 1 + r) % (n + 1)) := by
  simp [ringGroups, List.range_succ_eq_map]

/-- The groups of the rings after one more rotation, the last one apart: it is the group that
was the first one. -/
theorem ringGroups_succ_right (n r : ℕ) :
    ringGroups (n + 1) (r + 1) = ((List.range n).map fun q =>
      groupSlots (n + 1) ((q + 1 + r) % (n + 1))) ++ [groupSlots (n + 1) (r % (n + 1))] := by
  simp only [ringGroups, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · refine List.map_congr_left fun q _ => ?_
    rw [show q + (r + 1) = q + 1 + r by omega]
  · rw [show n + (r + 1) = r + (n + 1) by omega, Nat.add_mod_right]

/-- The groups of the rings, the last one apart. -/
theorem ringGroups_succ_last (n r : ℕ) :
    ringGroups (n + 1) r = ((List.range n).map fun q =>
      groupSlots (n + 1) ((q + r) % (n + 1))) ++ [groupSlots (n + 1) ((n + r) % (n + 1))] := by
  simp [ringGroups, List.range_succ]

/-- The groups of the rings, the first three apart. -/
theorem ringGroups_three (m r : ℕ) :
    ringGroups (m + 3) r = groupSlots (m + 3) ((0 + r) % (m + 3)) ::
      groupSlots (m + 3) ((1 + r) % (m + 3)) :: groupSlots (m + 3) ((2 + r) % (m + 3)) ::
      (List.range m).map fun q => groupSlots (m + 3) ((q + 3 + r) % (m + 3)) := by
  simp [ringGroups, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc]

/-! ### The work of one flag -/

/-- The work of a flag "rotate left" with the bit `b`, the rings being rotated by `r` places:
they are rotated by one more place when the bit is set. -/
theorem srun_rot_flag (n r : ℕ) (b : Bool) (F R : List (Slot (Coord (n + 1))))
    (t : List (Fin N × Coord (n + 1) × Coord (n + 1) × Coord (n + 1))) :
    srun (evalP (rotPattern : Pattern N) n)
        ⟨F.length + 1, F ++ .bit b :: (block (n + 1) r ++ R), t⟩ =
      some ⟨F.length, F ++ (block (n + 1) (if b then r + 1 else r) ++ .bit b :: R), t⟩ := by
  set g₀ := groupSlots (n + 1) (r % (n + 1)) with hg₀
  set gs := (List.range n).map fun q => groupSlots (n + 1) ((q + 1 + r) % (n + 1)) with hgs'
  have hgs : ∀ g ∈ gs, g.length = 5 := by
    intro g hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    exact length_groupSlots _ _
  have hn : gs.length = n := by simp [gs]
  have hw := srun_rotPattern (N := N) b (counterSlots (n + 1) ++ benchSlots (n + 1))
    (by rw [List.length_append, length_counterSlots, length_benchSlots]) g₀ gs
    (length_groupSlots _ _) hgs R
  have hf := srun_window hw F [] t
  rw [hn] at hf
  have e₁ : block (n + 1) r =
      (counterSlots (n + 1) ++ benchSlots (n + 1)) ++ (g₀ :: gs).flatten := by
    rw [block, ringGroups_succ, List.append_assoc]
  have e₂ : block (n + 1) (if b then r + 1 else r) =
      (counterSlots (n + 1) ++ benchSlots (n + 1)) ++
        (if b then gs ++ [g₀] else g₀ :: gs).flatten := by
    cases b
    · simpa using e₁
    · simp only [if_true]
      rw [block, ringGroups_succ_right, List.append_assoc]
  rw [e₁, e₂]
  simpa [List.append_assoc] using hf

/-- The work of a flag "rotate right" that is set, the rings being rotated by `r + 1` places:
they are then rotated by `r` places. -/
theorem srun_unrot_flag_true (n r : ℕ) (F R : List (Slot (Coord (n + 1))))
    (t : List (Fin N × Coord (n + 1) × Coord (n + 1) × Coord (n + 1))) :
    srun (evalP (unrotPattern : Pattern N) n)
        ⟨F.length + 1, F ++ .bit true :: (block (n + 1) (r + 1) ++ R), t⟩ =
      some ⟨F.length, F ++ (block (n + 1) r ++ .bit true :: R), t⟩ := by
  set g₀ := groupSlots (n + 1) (r % (n + 1)) with hg₀
  set gs := (List.range n).map fun q => groupSlots (n + 1) ((q + 1 + r) % (n + 1)) with hgs'
  have hgs : ∀ g ∈ gs, g.length = 5 := by
    intro g hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    exact length_groupSlots _ _
  have hn : gs.length = n := by simp [gs]
  have hw := srun_unrotPattern (N := N) true (counterSlots (n + 1) ++ benchSlots (n + 1))
    (by rw [List.length_append, length_counterSlots, length_benchSlots]) gs g₀
    (length_groupSlots _ _) hgs R
  have hf := srun_window hw F [] t
  rw [hn] at hf
  have e₁ : block (n + 1) (r + 1) =
      (counterSlots (n + 1) ++ benchSlots (n + 1)) ++ (gs ++ [g₀]).flatten := by
    rw [block, ringGroups_succ_right, List.append_assoc]
  have e₂ : block (n + 1) r =
      (counterSlots (n + 1) ++ benchSlots (n + 1)) ++ (g₀ :: gs).flatten := by
    rw [block, ringGroups_succ, List.append_assoc]
  rw [e₁, e₂]
  simpa [List.append_assoc] using hf

/-- The work of a flag "rotate right" that is not set: nothing changes. -/
theorem srun_unrot_flag_false (n r : ℕ) (F R : List (Slot (Coord (n + 1))))
    (t : List (Fin N × Coord (n + 1) × Coord (n + 1) × Coord (n + 1))) :
    srun (evalP (unrotPattern : Pattern N) n)
        ⟨F.length + 1, F ++ .bit false :: (block (n + 1) r ++ R), t⟩ =
      some ⟨F.length, F ++ (block (n + 1) r ++ .bit false :: R), t⟩ := by
  set g₁ := groupSlots (n + 1) ((n + r) % (n + 1)) with hg₁
  set gs := (List.range n).map fun q => groupSlots (n + 1) ((q + r) % (n + 1)) with hgs'
  have hgs : ∀ g ∈ gs, g.length = 5 := by
    intro g hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    exact length_groupSlots _ _
  have hn : gs.length = n := by simp [gs]
  have hw := srun_unrotPattern (N := N) false (counterSlots (n + 1) ++ benchSlots (n + 1))
    (by rw [List.length_append, length_counterSlots, length_benchSlots]) gs g₁
    (length_groupSlots _ _) hgs R
  have hf := srun_window hw F [] t
  rw [hn] at hf
  have e₁ : block (n + 1) r =
      (counterSlots (n + 1) ++ benchSlots (n + 1)) ++ (gs ++ [g₁]).flatten := by
    rw [block, ringGroups_succ_last, List.append_assoc]
  rw [e₁]
  simpa [List.append_assoc] using hf

/-- The gates recorded by the flag of the gate `i` with the bit `b`, the rings being rotated by
`r` places: the gate at the first three qubits of each ring when the bit is set, at each bench
otherwise. -/
def flagEntries (L r : ℕ) (i : Fin N) (b : Bool) : List (Fin N × Coord L × Coord L × Coord L) :=
  (List.finRange 5).map fun j =>
    if b then (i, rcoord L j (r + 3), rcoord L j (r + 4), rcoord L j (r + 5))
    else (i, rcoord L j 0, rcoord L j 1, rcoord L j 2)

/-- The work of the flag of the gate `i` with the bit `b`, the rings being rotated by `r`
places: the slots do not change, and the gate is recorded. -/
theorem srun_gate_flag (m r : ℕ) (i : Fin N) (b : Bool) (hr : b = true → r + 2 < m + 3)
    (F R : List (Slot (Coord (m + 3))))
    (t : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3))) :
    srun (evalP (gatePattern i) (m + 2))
        ⟨F.length + 1, F ++ .bit b :: (block (m + 3) r ++ R), t⟩ =
      some ⟨F.length, F ++ (block (m + 3) r ++ .bit b :: R), t ++ flagEntries (m + 3) r i b⟩ := by
  set gs := (List.range m).map fun q => groupSlots (m + 3) ((q + 3 + r) % (m + 3)) with hgs'
  have hgs : ∀ g ∈ gs, g.length = 5 := by
    intro g hg
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hg
    exact length_groupSlots _ _
  have hn : gs.length = m := by simp [gs]
  set x : ℕ → Coord (m + 3) := fun k =>
    if k < 15 then rcoord (m + 3) (Fin.ofNat 5 (k / 3)) (k % 3)
    else rcoord (m + 3) (Fin.ofNat 5 ((k - 15) % 5)) (((k - 15) / 5 + r) % (m + 3) + 3) with hx
  have e₀ : benchSlots (m + 3) ++ (groupSlots (m + 3) ((0 + r) % (m + 3)) ++
      (groupSlots (m + 3) ((1 + r) % (m + 3)) ++ groupSlots (m + 3) ((2 + r) % (m + 3)))) =
      (List.range 30).map fun k => Slot.coord (x k) := rfl
  have hw := srun_gatePattern i b (counterSlots (m + 3)) (length_counterSlots _) x gs hgs R
  have hf := srun_window hw F [] t
  rw [hn, ← e₀] at hf
  have e₁ : block (m + 3) r = counterSlots (m + 3) ++ ((benchSlots (m + 3) ++
      (groupSlots (m + 3) ((0 + r) % (m + 3)) ++ (groupSlots (m + 3) ((1 + r) % (m + 3)) ++
        groupSlots (m + 3) ((2 + r) % (m + 3))))) ++ gs.flatten) := by
    rw [block, ringGroups_three]
    simp [List.append_assoc, hgs']
  have e₂ : (if b then [(i, x 15, x 20, x 25), (i, x 16, x 21, x 26), (i, x 17, x 22, x 27),
        (i, x 18, x 23, x 28), (i, x 19, x 24, x 29)]
      else [(i, x 0, x 1, x 2), (i, x 3, x 4, x 5), (i, x 6, x 7, x 8), (i, x 9, x 10, x 11),
        (i, x 12, x 13, x 14)]) = flagEntries (m + 3) r i b := by
    cases b
    · rfl
    · have h := hr rfl
      have h₀ : r % (m + 3) = r := Nat.mod_eq_of_lt (by omega)
      have h₁ : (1 + r) % (m + 3) = r + 1 := by
        rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
      have h₂ : (2 + r) % (m + 3) = r + 2 := by
        rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
      simp only [if_true, flagEntries, hx]
      norm_num [h₀, h₁, h₂]
      rfl
  rw [e₂] at hf
  rw [e₁]
  simpa [List.append_assoc] using hf

/-- The word of two patterns one after the other. -/
theorem evalP_append (P Q : Pattern N) (n : ℕ) : evalP (P ++ Q) n = evalP P n ++ evalP Q n := by
  simp [evalP]

/-- The work of the flags of the gates of the list `is`, the flag of the gate `i` holding the
bit `f i` and the rings being rotated by `r` places: the slots of the work block do not change,
the used flags go behind it, and each gate is recorded. -/
theorem srun_gate_flags (m r : ℕ) (f : Fin N → Bool) (hr : ∀ i, f i = true → r + 2 < m + 3)
    (is : List (Fin N)) (F R : List (Slot (Coord (m + 3))))
    (t : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3))) :
    srun (evalP (is.flatMap gatePattern) (m + 2))
        ⟨F.length + is.length,
          F ++ ((is.map fun i => Slot.bit (f i)).reverse ++ (block (m + 3) r ++ R)), t⟩ =
      some ⟨F.length,
        F ++ (block (m + 3) r ++ ((is.map fun i => Slot.bit (f i)).reverse ++ R)),
        t ++ is.flatMap fun i => flagEntries (m + 3) r i (f i)⟩ := by
  induction is generalizing R t with
  | nil => simp [evalP, srun_nil]
  | cons i is ih =>
    rw [List.flatMap_cons, evalP_append]
    have h₁ := srun_gate_flag m r i (f i) (hr i)
      (F ++ (is.map fun i => Slot.bit (f i)).reverse) R t
    have h₂ := ih (.bit (f i) :: R) (t ++ flagEntries (m + 3) r i (f i))
    refine srun_append_of (s₁ := ⟨F.length + is.length,
      F ++ ((is.map fun i => Slot.bit (f i)).reverse ++
        (block (m + 3) r ++ .bit (f i) :: R)), t ++ flagEntries (m + 3) r i (f i)⟩) ?_ ?_
    · simpa [List.append_assoc, Nat.add_assoc] using h₁
    · simpa [List.append_assoc] using h₂

/-! ### The work of the flags of one symbol -/

/-- The effect of a symbol of a program on the rotation `r` of the rings, with the gates that
its flags record; a rotation to the right needs `r > 0`, a gate needs three qubits of the ring
from the place `r` on. -/
def symEffect (L : ℕ) : Sym N → ℕ → Option (ℕ × List (Fin N × Coord L × Coord L × Coord L))
  | .rot, r => some (r + 1, symTrace L none)
  | .unrot, 0 => none
  | .unrot, r + 1 => some (r, symTrace L none)
  | .gate i, r => if r + 2 < L then some (r, symTrace L (some (i, r))) else none

/-- The gates recorded by gate flags that are not set are those of a symbol without gate. -/
theorem flatMap_flagEntries_false (L r : ℕ) :
    ((List.finRange N).flatMap fun i => flagEntries L r i false) = symTrace L none := rfl

/-- The gates recorded by the gate flags of the symbol of the gate `i`. -/
theorem flatMap_flagEntries_decide (L r : ℕ) (i : Fin N) :
    ((List.finRange N).flatMap fun j => flagEntries L r j (decide (j = i))) =
      symTrace L (some (i, r)) := by
  simp only [symTrace, flagEntries]
  refine List.flatMap_congr fun j _ => List.map_congr_left fun k _ => ?_
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- The work of the `N + 2` flags of one symbol of a program: the rings are rotated, or the gate
of the symbol is applied to them, and all the other gates to the benches. -/
theorem srun_cell (m : ℕ) (σ : Sym N) (r r' : ℕ)
    (lg : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3)))
    (h : symEffect (m + 3) σ r = some (r', lg)) (F R : List (Slot (Coord (m + 3))))
    (t : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3))) :
    ∃ R', srun (evalP cellPattern (m + 2))
        ⟨F.length + (N + 2), F ++ (((onehot σ).map Slot.bit).reverse ++ (block (m + 3) r ++ R)),
          t⟩ =
      some ⟨F.length, F ++ (block (m + 3) r' ++ R'), t ++ lg⟩ := by
  rw [cellPattern, evalP_append, evalP_append]
  cases σ with
  | rot =>
    simp only [symEffect, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    set fl : List (Slot (Coord (m + 3))) :=
      ((List.finRange N).map fun _ => Slot.bit false).reverse with hfl
    have hlen : fl.length = N := by simp [hfl]
    have e : ((onehot (Sym.rot : Sym N)).map Slot.bit).reverse =
        fl ++ [Slot.bit false, Slot.bit true] := by
      simp [onehot, hfl]
    have h₁ := srun_rot_flag (N := N) (m + 2) r true (F ++ fl ++ [.bit false]) R t
    have h₂ := srun_unrot_flag_false (N := N) (m + 2) (r + 1) (F ++ fl) (.bit true :: R) t
    have h₃ := srun_gate_flags (m := m) (r := r + 1) (fun _ : Fin N => false) (by simp)
      (List.finRange N) F (.bit false :: .bit true :: R) t
    refine ⟨fl ++ .bit false :: .bit true :: R, ?_⟩
    rw [e]
    refine srun_append_of (srun_append_of (s₁ := ⟨F.length + N + 1,
      F ++ fl ++ [.bit false] ++ (block (m + 3) (r + 1) ++ .bit true :: R), t⟩)
      (s₂ := ⟨F.length + N, F ++ fl ++ (block (m + 3) (r + 1) ++ .bit false :: .bit true :: R),
        t⟩) ?_ ?_) ?_
    · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₁
    · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₂
    · rw [flatMap_flagEntries_false] at h₃
      have hfl' : fl = List.replicate N (Slot.bit false) := by simp [hfl]
      simpa [hfl', List.append_assoc, Nat.add_assoc] using h₃
  | unrot =>
    cases r with
    | zero => simp [symEffect] at h
    | succ r =>
      simp only [symEffect, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      set fl : List (Slot (Coord (m + 3))) :=
        ((List.finRange N).map fun _ => Slot.bit false).reverse with hfl
      have hlen : fl.length = N := by simp [hfl]
      have e : ((onehot (Sym.unrot : Sym N)).map Slot.bit).reverse =
          fl ++ [Slot.bit true, Slot.bit false] := by
        simp [onehot, hfl]
      have h₁ := srun_rot_flag (N := N) (m + 2) (r + 1) false (F ++ fl ++ [.bit true]) R t
      have h₂ := srun_unrot_flag_true (N := N) (m + 2) r (F ++ fl) (.bit false :: R) t
      have h₃ := srun_gate_flags (m := m) (r := r) (fun _ : Fin N => false) (by simp)
        (List.finRange N) F (.bit true :: .bit false :: R) t
      refine ⟨fl ++ .bit true :: .bit false :: R, ?_⟩
      rw [e]
      refine srun_append_of (srun_append_of (s₁ := ⟨F.length + N + 1,
        F ++ fl ++ [.bit true] ++ (block (m + 3) (r + 1) ++ .bit false :: R), t⟩)
        (s₂ := ⟨F.length + N, F ++ fl ++ (block (m + 3) r ++ .bit true :: .bit false :: R),
          t⟩) ?_ ?_) ?_
      · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₁
      · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₂
      · rw [flatMap_flagEntries_false] at h₃
        have hfl' : fl = List.replicate N (Slot.bit false) := by simp [hfl]
        simpa [hfl', List.append_assoc, Nat.add_assoc] using h₃
  | gate i =>
    simp only [symEffect] at h
    split at h
    · rename_i hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      set fl : List (Slot (Coord (m + 3))) :=
        ((List.finRange N).map fun j => Slot.bit (decide (j = i))).reverse with hfl
      have hlen : fl.length = N := by simp [hfl]
      have e : ((onehot (Sym.gate i : Sym N)).map Slot.bit).reverse =
          fl ++ [Slot.bit false, Slot.bit false] := by
        simp [onehot, hfl, Function.comp_def]
      have h₁ := srun_rot_flag (N := N) (m + 2) r false (F ++ fl ++ [.bit false]) R t
      have h₂ := srun_unrot_flag_false (N := N) (m + 2) r (F ++ fl) (.bit false :: R) t
      have h₃ := srun_gate_flags (m := m) (r := r) (fun j : Fin N => decide (j = i))
        (fun _ _ => hr) (List.finRange N) F (.bit false :: .bit false :: R) t
      refine ⟨fl ++ .bit false :: .bit false :: R, ?_⟩
      rw [e]
      refine srun_append_of (srun_append_of (s₁ := ⟨F.length + N + 1,
        F ++ fl ++ [.bit false] ++ (block (m + 3) r ++ .bit false :: R), t⟩)
        (s₂ := ⟨F.length + N, F ++ fl ++ (block (m + 3) r ++ .bit false :: .bit false :: R),
          t⟩) ?_ ?_) ?_
      · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₁
      · simpa [hlen, List.append_assoc, Nat.add_assoc] using h₂
      · rw [flatMap_flagEntries_decide] at h₃
        simpa [← hfl, List.append_assoc, Nat.add_assoc] using h₃
    · exact absurd h (by simp)

/-! ### The work of the flags of a list of symbols -/

/-- The effect of a list of symbols on the rotation `r` of the rings, with the gates that their
flags record. -/
def symsEffect (L : ℕ) : List (Sym N) → ℕ → Option (ℕ × List (Fin N × Coord L × Coord L × Coord L))
  | [], r => some (r, [])
  | σ :: l, r => (symEffect L σ r).bind fun a => (symsEffect L l a.1).map fun b => (b.1, a.2 ++ b.2)

/-- The work of the flags of a list of symbols: the cells of the universal circuit, one for each
symbol, rotate the rings and record the gates as the list of symbols says. -/
theorem srun_cells (m : ℕ) (syms : List (Sym N)) (r r' : ℕ)
    (lg : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3)))
    (h : symsEffect (m + 3) syms r = some (r', lg)) (F R : List (Slot (Coord (m + 3))))
    (t : List (Fin N × Coord (m + 3) × Coord (m + 3) × Coord (m + 3))) :
    ∃ R', srun (rep syms.length (evalP cellPattern (m + 2)))
        ⟨F.length + (N + 2) * syms.length,
          F ++ (((syms.flatMap onehot).map Slot.bit).reverse ++ (block (m + 3) r ++ R)), t⟩ =
      some ⟨F.length, F ++ (block (m + 3) r' ++ R'), t ++ lg⟩ := by
  induction syms generalizing r r' R t lg with
  | nil =>
    simp only [symsEffect, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨R, by simp [rep_zero, srun_nil]⟩
  | cons σ l ih =>
    simp only [symsEffect, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨r₁, lg₁⟩, h₁, ⟨r₂, lg₂⟩, h₂, h₃⟩ := h
    simp only [Prod.mk.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    set fl : List (Slot (Coord (m + 3))) := ((l.flatMap onehot).map Slot.bit).reverse with hfl
    have hlen : fl.length = (N + 2) * l.length := by
      rw [hfl, List.length_reverse, List.length_map, length_flatMap_onehot]
    obtain ⟨R₁, hc⟩ := srun_cell m σ r r₁ lg₁ h₁ (F ++ fl) R t
    obtain ⟨R₂, hi⟩ := ih (r := r₁) (r' := r₂) (lg := lg₂) h₂ (R := R₁) (t := t ++ lg₁)
    refine ⟨R₂, ?_⟩
    rw [List.length_cons, rep_succ]
    refine srun_append_of (s₁ := ⟨F.length + (N + 2) * l.length,
      F ++ (fl ++ (block (m + 3) r₁ ++ R₁)), t ++ lg₁⟩) ?_ ?_
    · have e : (((σ :: l).flatMap onehot).map Slot.bit).reverse =
          fl ++ ((onehot σ).map Slot.bit).reverse := by
        simp [hfl]
      rw [e]
      simpa [hlen, List.append_assoc, Nat.add_assoc, Nat.mul_succ] using hc
    · simpa [List.append_assoc] using hi

/-- The effect of two lists of symbols one after the other. -/
theorem symsEffect_append (L : ℕ) (l₁ l₂ : List (Sym N)) (r : ℕ) :
    symsEffect L (l₁ ++ l₂) r =
      (symsEffect L l₁ r).bind fun a => (symsEffect L l₂ a.1).map fun b => (b.1, a.2 ++ b.2) := by
  induction l₁ generalizing r with
  | nil => simp [symsEffect]
  | cons σ l ih =>
    simp only [List.cons_append, symsEffect, ih]
    cases symEffect L σ r with
    | none => rfl
    | some a =>
      simp only [Option.bind_some]
      cases symsEffect L l a.1 with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Option.bind_some]
        cases symsEffect L l₂ b.1 with
        | none => rfl
        | some d => simp [List.append_assoc]

/-- The effect of `k` rotations to the left. -/
theorem symsEffect_rot (L k r : ℕ) :
    symsEffect L (List.replicate k (.rot : Sym N)) r = some (r + k, rep k (symTrace L none)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, symsEffect, symEffect, Option.bind_some, ih, rep_succ]
    simp [Nat.add_assoc, Nat.add_comm 1 k]

/-- The effect of `k` rotations to the right after `k` rotations to the left. -/
theorem symsEffect_unrot (L k r : ℕ) :
    symsEffect L (List.replicate k (.unrot : Sym N)) (r + k) =
      some (r, rep k (symTrace L none)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, symsEffect, ← Nat.add_assoc, symEffect, Option.bind_some, ih, rep_succ]
    rfl

/-- The effect of the symbols of a circuit whose gates fit into the rings: the rings end
unrotated, and the recorded gates are those of `gateTrace`. -/
theorem symsEffect_stream (L : ℕ) (c : List (Fin N × ℕ)) (hL : ∀ s ∈ c, s.2 + 3 ≤ L) :
    symsEffect L (stream c) 0 = some (0, gateTrace L c) := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    obtain ⟨i, p⟩ := s
    have hp : p + 2 < L := by
      have := hL (i, p) (List.mem_cons_self ..)
      simp only at this
      omega
    have h₁ := symsEffect_rot (N := N) L p 0
    have h₂ := symsEffect_unrot (N := N) L p 0
    rw [Nat.zero_add] at h₁ h₂
    rw [stream_cons, symsEffect_append, h₁, Option.bind_some, symsEffect, symEffect, if_pos hp,
      Option.bind_some, symsEffect_append, h₂, Option.bind_some,
      ih fun s hs => hL s (List.mem_cons_of_mem _ hs)]
    simp [gateTrace, List.append_assoc]

/-! ### The whole run -/

/-- A circuit without symbols is empty. -/
theorem eq_nil_of_stream_eq_nil {c : List (Fin N × ℕ)} (h : stream c = []) : c = [] := by
  cases c with
  | nil => rfl
  | cons s c =>
    rw [stream_cons] at h
    simp at h

/-- The run of the cells of the universal circuit on the program of the circuit `c`: the work
block is as at the start, behind it are the used flags, and the recorded gates are those of
`gateTrace`. -/
theorem srun_cells_progCode (c : List (Fin N × ℕ)) (n : ℕ) (hn : n = (progCode c).length) :
    ∃ R', srun (rep (stream c).length (evalP cellPattern n))
        ⟨n, (progCode c).map Slot.bit ++ block (n + 1) 0, []⟩ =
      some ⟨0, block (n + 1) 0 ++ R', gateTrace (n + 1) c⟩ := by
  rcases Nat.eq_zero_or_pos (stream c).length with h0 | hpos
  · have hc : c = [] := eq_nil_of_stream_eq_nil (List.length_eq_zero_iff.mp h0)
    subst hc
    have hn0 : n = 0 := by simpa [progCode, stream] using hn
    subst hn0
    exact ⟨[], by simp [stream, progCode, gateTrace, rep_zero, srun_nil]⟩
  · have hlen := length_progCode c
    have h2 : 2 ≤ n := by
      rw [hn, hlen]
      calc 2 ≤ N + 2 := by omega
        _ ≤ (N + 2) * (stream c).length := Nat.le_mul_of_pos_right _ hpos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hL : ∀ s ∈ c, s.2 + 3 ≤ m + 3 := by
      intro s hs
      have := add_three_le_length_progCode c s hs
      omega
    obtain ⟨R', h⟩ := srun_cells m (stream c) 0 0 (gateTrace (m + 3) c)
      (symsEffect_stream (m + 3) c hL) [] [] []
    refine ⟨R', ?_⟩
    have e : ((List.flatMap onehot (stream c)).map
        (Slot.bit : Bool → Slot (Coord (m + 3)))).reverse = (progCode c).map Slot.bit := by
      rw [progCode, List.map_reverse]
    rw [e] at h
    have hpos' : (N + 2) * (stream c).length = m + 2 := by rw [← hlen, ← hn]
    simpa [hpos'] using h

/-- On the program of a circuit `c` the universal circuit runs without failure: at the end the
first qubit of the majority counter is at the qubit `0` of the register, and the recorded gates
are those of `fullTrace`. -/
theorem srun_uword (iX iF : Fin N) (c : List (Fin N × ℕ)) :
    ∃ p' S', srun (uword iX iF (progCode c).length)
        ⟨0, (progCode c).map .bit ++ (coordList ((progCode c).length + 1)).map .coord, []⟩ =
      some ⟨p', .coord (.inl 0) :: S', fullTrace ((progCode c).length + 1) iX iF c⟩ := by
  obtain ⟨n, hn⟩ : ∃ n, n = (progCode c).length := ⟨_, rfl⟩
  rw [← hn, map_coord_coordList]
  obtain ⟨R', hcells⟩ := srun_cells_progCode c n hn
  have hdiv : n / (N + 2) = (stream c).length := by
    rw [hn, length_progCode, Nat.mul_div_cancel_left _ (by omega : 0 < N + 2)]
  have hpre : srun (evalP (prePattern : Pattern N) n)
      ⟨0, (progCode c).map Slot.bit ++ block (n + 1) 0, []⟩ =
      some ⟨n, (progCode c).map Slot.bit ++ block (n + 1) 0, []⟩ := by
    have := srun_inc (N := N) n 0 ((progCode c).map Slot.bit ++ block (n + 1) 0) []
    simpa [evalP, prePattern, rep_singleton] using this
  set gs := (List.range n).map fun q => groupSlots (n + 1) ((q + 1 + 0) % (n + 1)) with hgs
  set x : ℕ → Coord (n + 1) := fun k =>
    if k < 6 then .inl (Fin.ofNat 6 k)
    else if k < 21 then rcoord (n + 1) (Fin.ofNat 5 ((k - 6) / 3)) ((k - 6) % 3)
    else rcoord (n + 1) (Fin.ofNat 5 (k - 21)) 3 with hx
  have e₀ : counterSlots (n + 1) ++ (benchSlots (n + 1) ++ groupSlots (n + 1) 0) =
      (List.range 26).map fun k => Slot.coord (x k) := rfl
  have e₁ : block (n + 1) 0 = ((List.range 26).map fun k => Slot.coord (x k)) ++ gs.flatten := by
    rw [← e₀, block, ringGroups_succ, Nat.zero_mod]
    simp [List.append_assoc, hgs]
  have hfin := srun_window (srun_finalWord iX iF x (gs.flatten ++ R')) [] []
    (gateTrace (n + 1) c)
  have e₂ : ([(iX, x 1, x 2, x 3), (iX, x 2, x 3, x 4), (iX, x 3, x 4, x 5)] ++
      (List.range 5).flatMap fun t =>
        [(iF, x (21 + t), x 4, x 5), (iF, x (21 + t), x 3, x 4), (iF, x (21 + t), x 2, x 3),
          (iF, x (21 + t), x 1, x 2), (iF, x (21 + t), x 0, x 1)]) =
      majTrace (n + 1) iX iF := rfl
  have e₃ : x 0 = Sum.inl 0 := rfl
  rw [e₂] at hfin
  refine ⟨0, ((List.range' 21 5 ++ List.range' 1 20).map fun k => Slot.coord (x k)) ++
    (gs.flatten ++ R'), ?_⟩
  rw [uword, hdiv]
  refine srun_append_of (srun_append_of hpre hcells) ?_
  rw [e₁]
  simpa [fullTrace, List.append_assoc, e₃] using hfin

end Complexity.CircuitAcceptance
