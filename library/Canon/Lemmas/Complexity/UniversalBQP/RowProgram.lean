import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Quantum.Wire.Counting
import Canon.Lemmas.Quantum.Wire.StraightLine

/-!
# Reversible programs that write a row of wires

A row of assignments writes to wires that none of them reads. Its program can put its results
anywhere in the register, also before the wires from which it reads them.

## Main results

* `Quantum.Wire.runOps_row`: the values of the wires after the program of a row.
* `Quantum.Wire.rowOps`: the row with the targets `dst j` and the terms `terms j`, `j < m`.
* `Quantum.Wire.moveOps`, `Quantum.Wire.runOps_moveOps`: the program that moves a word.
-/

namespace Quantum.Wire

/-- After the program of assignments with distinct targets, none of which is a control wire, every
target holds its former value plus, modulo two, the value of its terms, and no other wire has
changed. -/
theorem runOps_row (A : List (ℕ × List (List ℕ))) (hA : (A.map Prod.fst).Nodup)
    (hctl : ∀ a ∈ A, ∀ ctl ∈ a.2, ∀ i ∈ ctl, ∀ b ∈ A, i ≠ b.1) (s : ℕ → Bool) :
    (∀ a ∈ A, runOps (A.flatMap assignOps) s a.1 = xor (s a.1) (termsVal a.2 s)) ∧
      ∀ i, (∀ a ∈ A, i ≠ a.1) → runOps (A.flatMap assignOps) s i = s i := by
  induction A generalizing s with
  | nil => exact ⟨by simp, fun _ _ => rfl⟩
  | cons a A ih =>
    rw [List.map_cons, List.nodup_cons] at hA
    have ha (b) (hb : b ∈ A) : b.1 ≠ a.1 := fun e => hA.1 (e ▸ List.mem_map_of_mem hb)
    obtain ⟨h₁, h₂⟩ := ih hA.2 (fun b hb ctl hc i hi b' hb' =>
      hctl b (List.mem_cons_of_mem _ hb) ctl hc i hi b' (List.mem_cons_of_mem _ hb'))
      (Function.update s a.1 (xor (s a.1) (termsVal a.2 s)))
    rw [List.flatMap_cons, runOps_append, runOps_assignOps a s fun ctl hc i hi =>
      hctl a List.mem_cons_self ctl hc i hi a List.mem_cons_self]
    refine ⟨fun b hb => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · rw [h₂ b.1 fun c hc => (ha c hc).symm, Function.update_self]
      · rw [h₁ b hb, Function.update_of_ne (ha b hb)]
        refine congrArg _ (termsVal_congr fun ctl hc i hi => Function.update_of_ne ?_ _ _)
        exact hctl b (List.mem_cons_of_mem _ hb) ctl hc i hi a List.mem_cons_self
    · rw [h₂ i fun b hb => hi b (List.mem_cons_of_mem _ hb),
        Function.update_of_ne (hi a List.mem_cons_self)]

/-- The program of the row with the targets `dst j` and the terms `terms j`, for `j < m`. -/
def rowOps (dst : ℕ → ℕ) (terms : ℕ → List (List ℕ)) (m : ℕ) : List (List ℕ) :=
  ((List.range m).map fun j => (dst j, terms j)).flatMap assignOps

section Row

variable {dst : ℕ → ℕ} {terms : ℕ → List (List ℕ)} {m : ℕ}

/-- After the program of a row the target `dst j` holds its former value plus, modulo two, the value
of the terms `terms j`, and no other wire has changed. -/
theorem runOps_rowOps (hdst : ∀ i < m, ∀ j < m, dst i = dst j → i = j)
    (hctl : ∀ i < m, ∀ ctl ∈ terms i, ∀ a ∈ ctl, ∀ j < m, a ≠ dst j) (s : ℕ → Bool) :
    (∀ j < m, runOps (rowOps dst terms m) s (dst j) = xor (s (dst j)) (termsVal (terms j) s)) ∧
      ∀ i, (∀ j < m, i ≠ dst j) → runOps (rowOps dst terms m) s i = s i := by
  obtain ⟨h₁, h₂⟩ := runOps_row ((List.range m).map fun j => (dst j, terms j))
    (by
      rw [List.map_map]
      exact List.nodup_range.map_on fun i hi j hj h =>
        hdst i (List.mem_range.1 hi) j (List.mem_range.1 hj) h)
    (by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩ ctl hc a ha _ ⟨j, hj, rfl⟩
      exact hctl i hi ctl hc a ha j hj) s
  refine ⟨fun j hj => h₁ (dst j, terms j) (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩),
    fun i hi => h₂ i ?_⟩
  simp only [List.mem_map, List.mem_range]
  rintro _ ⟨j, hj, rfl⟩
  exact hi j hj

/-- The controlled negations of the program of a row whose terms have at most two controls. -/
theorem forall_mem_rowOps {n : ℕ} (hdst : ∀ j < m, dst j < n)
    (hctl : ∀ j < m, ∀ ctl ∈ terms j, ctl.length ≤ 2 ∧ ctl.Nodup ∧ ∀ a ∈ ctl, a ≠ dst j ∧ a < n) :
    ∀ op ∈ rowOps dst terms m, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < n := by
  intro op hop
  simp only [rowOps, assignOps, List.mem_flatMap, List.mem_map, List.mem_range] at hop
  obtain ⟨_, ⟨j, hj, rfl⟩, ctl, hc, rfl⟩ := hop
  obtain ⟨h₁, h₂, h₃⟩ := hctl j hj ctl hc
  refine ⟨by simp, by simp; omega, ?_, fun a ha => ?_⟩
  · refine List.nodup_append.2 ⟨h₂, List.nodup_singleton _, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    exact hb ▸ (h₃ a ha).1
  · rcases List.mem_append.1 ha with ha | ha
    · exact (h₃ a ha).2
    · exact List.mem_singleton.1 ha ▸ hdst j hj

end Row

open Complexity in
/-- The program of a row is written in polynomial time. -/
theorem polyTime_rowOps {γ : Type} [PCode γ] {dst : γ → ℕ → ℕ} {terms : γ → ℕ → List (List ℕ)}
    {m : γ → ℕ} (hdst : PolyTime fun p : γ × ℕ => dst p.1 p.2)
    (hterms : PolyTime fun p : γ × ℕ => terms p.1 p.2)
    (hm : PolyTime fun c => List.replicate (m c) ()) :
    PolyTime fun c => rowOps (dst c) (terms c) (m c) :=
  PolyTime.flatMap (g := fun (_ : γ) a => assignOps a) (by unfold assignOps; fun_prop)
    (PolyTime.map (g := fun c j => (dst c j, terms c j)) (hdst.prodMk hterms)
      (PolyTime.listRange hm))

/-- Copying the first `k` wires to the wires from `d` on. -/
theorem runOps_rowOps_copy {d k : ℕ} (h : k ≤ d) (s : ℕ → Bool) :
    runOps (rowOps (fun i => d + i) (fun i => [[i]]) k) s =
      fun j => if d ≤ j ∧ j < d + k then xor (s j) (s (j - d)) else s j := by
  obtain ⟨h₁, h₂⟩ := runOps_rowOps (dst := fun i => d + i) (terms := fun i => [[i]]) (m := k)
    (fun i _ j _ h => by omega) (by simp; omega) s
  funext j
  split_ifs with hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj.1
    rw [h₁ i (by omega), Nat.add_sub_cancel_left, termsVal_cons, termsVal_nil]
    simp
  · exact h₂ j fun i hi => by omega

/-- Adding the wires from `d` on to the first `k` wires, modulo two. -/
theorem runOps_rowOps_clear {d k : ℕ} (h : k ≤ d) (s : ℕ → Bool) :
    runOps (rowOps (fun i => i) (fun i => [[d + i]]) k) s =
      fun j => if j < k then xor (s j) (s (d + j)) else s j := by
  obtain ⟨h₁, h₂⟩ := runOps_rowOps (dst := fun i => i) (terms := fun i => [[d + i]]) (m := k)
    (fun i _ j _ h => h) (by simp; omega) s
  funext j
  split_ifs with hj
  · rw [h₁ j hj, termsVal_cons, termsVal_nil]
    simp
  · exact h₂ j fun i hi => by omega

/-- The program that moves the values of the first `n` wires to the wires from `d` on, on which it
starts with `false`: each value is copied, and the copy clears the original. -/
def moveOps (d n : ℕ) : List (List ℕ) :=
  rowOps (fun i => d + i) (fun i => [[i]]) n ++ rowOps (fun i => i) (fun i => [[d + i]]) n

/-- The program that moves a word takes it from the first wires to the wires from `d` on. -/
theorem runOps_moveOps {d : ℕ} (x : List Bool) (h : x.length ≤ d) :
    runOps (moveOps d x.length) (loadWord 0 x) = loadWord d x := by
  have hget (d j : ℕ) : loadWord d x j = if d ≤ j ∧ j < d + x.length then x.getD (j - d) false
      else false := by
    unfold loadWord
    split_ifs with hj
    · simp [hj.1]
    · by_cases hd : d ≤ j
      · rw [List.getD_eq_default _ _ (by omega), Bool.and_false]
      · simp [hd]
  rw [moveOps, runOps_append, runOps_rowOps_copy h, runOps_rowOps_clear h]
  funext j
  simp only [hget, Nat.sub_zero, Nat.zero_add, Nat.zero_le, true_and, Nat.add_sub_cancel_left]
  split_ifs <;> first | rfl | omega | simp

/-- The controlled negations of the program that moves a word. -/
theorem forall_mem_moveOps {d n : ℕ} (h : n ≤ d) : ∀ op ∈ moveOps d n,
    op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, a < d + n := by
  intro op hop
  rcases List.mem_append.1 hop with hop | hop
  · exact forall_mem_rowOps (fun j hj => by omega) (by simp; omega) op hop
  · exact forall_mem_rowOps (fun j hj => by omega) (by simp; omega) op hop

end Quantum.Wire
