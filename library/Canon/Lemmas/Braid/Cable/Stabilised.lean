import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Braid.HMWords
import Canon.Lemmas.Braid.LiftLetter
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid
import Canon.Lemmas.Soergel.Coloured.Complex

/-!
# A cabled word next to one more cable

A word on `n + 1` cables, read with one more cable behind them, becomes the same word in the
Artin generators of the strands, and the blocks of the first cables stay.

## Main results

* `Braid.exists_word_cableBraid_snoc`: one word for both cables.
* `Braid.cableBlock_snoc_castLE`, `Braid.cableBlock_snoc_of_le`: the blocks.
-/

noncomputable section

namespace Braid

open Garside QuantumInvariant

variable {n : ℕ}

/-- The slots with a last cable left in its place. -/
def extendSlots (e : Fin n ≃ Fin n) : Fin (n + 1) ≃ Fin (n + 1) :=
  finSuccEquivLast.trans (e.optionCongr.trans finSuccEquivLast.symm)

/-- The first cables stand as before. -/
@[simp]
theorem extendSlots_castSucc (e : Fin n ≃ Fin n) (a : Fin n) :
    extendSlots e a.castSucc = (e a).castSucc := by
  simp [extendSlots]

/-- The last cable stands last. -/
@[simp]
theorem extendSlots_last (e : Fin n ≃ Fin n) : extendSlots e (Fin.last n) = Fin.last n := by
  simp [extendSlots]

/-- Reading sizes through the slots commutes with adding a last cable. -/
theorem snoc_comp_extendSlots_symm (s : Fin n → ℕ) (r : ℕ) (e : Fin n ≃ Fin n) :
    (Fin.snoc (α := fun _ => ℕ) s r) ∘ (extendSlots e).symm =
      Fin.snoc (α := fun _ => ℕ) (s ∘ e.symm) r := by
  funext x
  obtain ⟨y, rfl⟩ := (extendSlots e).surjective x
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.lastCases ?_ (fun a => ?_) y
  · simp
  · simp

/-- A letter exchanges the first cables and leaves the last. -/
theorem extendSlots_trans_slotSwap (e : Fin n ≃ Fin n) (l : Fin (n - 1) × Bool) :
    (extendSlots e).trans (slotSwap (liftLetter l).1) = extendSlots (e.trans (slotSwap l.1)) := by
  refine Equiv.ext fun x => Fin.ext ?_
  have := l.1.isLt
  refine Fin.lastCases ?_ (fun a => ?_) x
  · simp only [Equiv.trans_apply, extendSlots_last, val_slotSwap, liftLetter, Fin.val_last]
    split_ifs <;> omega
  · simp only [Equiv.trans_apply, extendSlots_castSucc, Fin.val_castSucc, val_slotSwap,
      liftLetter]

/-- The slots after a word on the first cables. -/
theorem slotsAfter_map_liftLetter_extendSlots (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) :
    slotsAfter (w.map liftLetter) (extendSlots e) = extendSlots (slotsAfter w e) := by
  induction w generalizing e with
  | nil => rfl
  | cons l w ih => rw [List.map_cons, slotsAfter, slotsAfter, extendSlots_trans_slotSwap, ih]

/-- Exchanging two cables and adding a last one commute. -/
theorem snoc_comp_slotSwap (s : Fin n → ℕ) (r : ℕ) (l : Fin (n - 1) × Bool) :
    (Fin.snoc (α := fun _ => ℕ) s r) ∘ slotSwap (liftLetter l).1 =
      Fin.snoc (α := fun _ => ℕ) (s ∘ slotSwap l.1) r := by
  have hfwd := extendSlots_trans_slotSwap (Equiv.refl (Fin n)) l
  funext x
  have := l.1.isLt
  refine Fin.lastCases ?_ (fun a => ?_) x
  · have h : slotSwap (liftLetter l).1 (Fin.last n) = Fin.last n := by
      simpa using congrArg (fun f => f (Fin.last n)) hfwd
    simp [h]
  · have h : slotSwap (liftLetter l).1 a.castSucc = (slotSwap l.1 a).castSucc := by
      simpa using congrArg (fun f => f a.castSucc) hfwd
    simp [h]

/-- The offsets of the first cables do not see the last. -/
theorem bundleOffset_snoc (s : Fin n → ℕ) (r : ℕ) {j : ℕ} (hj : j ≤ n) :
    bundleOffset id (Fin.snoc (α := fun _ => ℕ) s r) j = bundleOffset id s j := by
  simp [bundleOffset, Fin.sum_univ_castSucc, Nat.not_lt.2 hj]

/-- The word of a letter on cables of sizes `κ`, counted by slots. -/
def letterWord (κ : Fin n → ℕ) (l : Fin (n - 1) × Bool) : List (ℕ × Bool) :=
  if l.2 then
    blockCrossingWord (bundleOffset id κ l.1.val) (κ ⟨l.1.val + 1, by omega⟩)
      (κ ⟨l.1.val, by omega⟩)
  else
    invWord (blockCrossingWord (bundleOffset id (κ ∘ slotSwap l.1) l.1.val)
      ((κ ∘ slotSwap l.1) ⟨l.1.val + 1, by omega⟩) ((κ ∘ slotSwap l.1) ⟨l.1.val, by omega⟩))

/-- A letter of a cabled braid is the value of its word. -/
theorem cableStep_eq_evalWord (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (e : Fin n ≃ Fin n)
    (l : Fin (n - 1) × Bool) :
    cableStep s hN e l = evalWord (BraidGroup.σNat N) (letterWord (s ∘ e.symm) l) := by
  obtain ⟨i, b⟩ := l
  cases b
  · rw [letterWord, if_neg Bool.false_ne_true, evalWord_invWord, evalWord_blockCrossingWord]
    exact cableStep_false id s hN e i
  · rw [letterWord, if_pos rfl, evalWord_blockCrossingWord]
    exact cableStep_true id s hN e i

/-- The letters of the word of a letter lie inside the strands. -/
theorem lt_of_mem_letterWord {κ : Fin n → ℕ} {N : ℕ} (hN : ∑ a, κ a = N)
    {l : Fin (n - 1) × Bool} {x : ℕ × Bool} (hx : x ∈ letterWord κ l) : x.1 + 1 < N := by
  have key : ∀ κ' : Fin n → ℕ, ∑ a, κ' a = N → ∀ y ∈ blockCrossingWord
      (bundleOffset id κ' l.1.val) (κ' ⟨l.1.val + 1, by omega⟩) (κ' ⟨l.1.val, by omega⟩),
      y.1 + 1 < N := by
    intro κ' hκ y hy
    obtain ⟨-, h, -⟩ := mem_blockCrossingWord hy
    have h1 := bundleOffset_succ id κ' ⟨l.1.val, by omega⟩
    have h2 := bundleOffset_add_le_sum id κ' ⟨l.1.val + 1, by omega⟩
    simp only [id_eq, hκ] at h1 h2
    omega
  unfold letterWord at hx
  split_ifs at hx
  · exact key κ hN x hx
  · simp only [invWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact key _ ((Equiv.sum_comp (slotSwap l.1) κ).trans hN) y hy

/-- The word of a letter on the first cables does not see the last cable. -/
theorem letterWord_snoc (κ : Fin n → ℕ) (r : ℕ) (l : Fin (n - 1) × Bool) :
    letterWord (Fin.snoc (α := fun _ => ℕ) κ r) (liftLetter l) = letterWord κ l := by
  have hlt : l.1.val + 1 < n := by omega
  unfold letterWord
  rw [snoc_comp_slotSwap]
  simp only [liftLetter]
  rw [bundleOffset_snoc κ r (by omega), bundleOffset_snoc (κ ∘ slotSwap l.1) r (by omega),
    show (⟨l.1.val + 1, by omega⟩ : Fin (n + 1)) = (⟨l.1.val + 1, hlt⟩ : Fin n).castSucc from rfl,
    show (⟨l.1.val, by omega⟩ : Fin (n + 1)) = (⟨l.1.val, by omega⟩ : Fin n).castSucc from rfl]
  simp only [Fin.snoc_castSucc]

/-- **One word for both cables.** -/
theorem exists_word_cableBraid_snoc (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (r : ℕ) {M : ℕ}
    (hM : ∑ a, Fin.snoc (α := fun _ => ℕ) s r a = M) (w : List (Fin (n - 1) × Bool))
    (e : Fin n ≃ Fin n) :
    ∃ U : List (ℕ × Bool), (∀ x ∈ U, x.1 + 1 < N) ∧
      cableBraid s hN w e = evalWord (BraidGroup.σNat N) U ∧
      cableBraid (Fin.snoc (α := fun _ => ℕ) s r) hM (w.map liftLetter) (extendSlots e) =
        evalWord (BraidGroup.σNat M) U := by
  induction w generalizing e with
  | nil => exact ⟨[], fun x hx => absurd hx List.not_mem_nil, rfl, rfl⟩
  | cons l w ih =>
    obtain ⟨U, hU, h₁, h₂⟩ := ih (e.trans (slotSwap l.1))
    refine ⟨letterWord (s ∘ e.symm) l ++ U, fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact lt_of_mem_letterWord (sum_cableSizes_symm s hN e) hx
      · exact hU x hx
    · rw [cableBraid, h₁, cableStep_eq_evalWord, evalWord_append]
    · rw [List.map_cons, cableBraid, extendSlots_trans_slotSwap, h₂, cableStep_eq_evalWord,
        snoc_comp_extendSlots_symm, letterWord_snoc, evalWord_append]

/-- Two last cables of one size can be exchanged. -/
theorem snoc_comp_slotSwap_last (s : Fin (n + 1) → ℕ) :
    (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) ∘ slotSwap (Fin.last n) =
      Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n)) := by
  funext x
  have hp : (⟨(Fin.last n).val, by simp⟩ : Fin (n + 1 + 1)) = (Fin.last n).castSucc := rfl
  have hq : (⟨(Fin.last n).val + 1, by simp⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) := rfl
  simp only [Function.comp_apply, slotSwap, hp, hq, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, Fin.snoc_last, Fin.snoc_castSucc]
  · rw [h2, Fin.snoc_last, Fin.snoc_castSucc]
  · rfl

/-- The word of the crossing of the last two cables of one size. -/
theorem letterWord_snoc_last (s : Fin (n + 1) → ℕ) (b : Bool) :
    letterWord (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) (Fin.last n, b) =
      if b then blockCrossingWord (bundleOffset id s n) (s (Fin.last n)) (s (Fin.last n))
      else invWord (blockCrossingWord (bundleOffset id s n) (s (Fin.last n)) (s (Fin.last n))) := by
  have hswap := snoc_comp_slotSwap_last s
  unfold letterWord
  rw [hswap]
  rw [bundleOffset_snoc s _ (by simp),
    show (⟨(Fin.last n).val + 1, by simp⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) from rfl,
    show (⟨(Fin.last n).val, by simp⟩ : Fin (n + 1 + 1)) = (Fin.last n).castSucc from rfl]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]

/-- The strands of the block of a variable. -/
theorem exists_eq_bundleOffset_add (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (x : Fin N) :
    ∃ j < s (cableBlock s hN x),
      (x : ℕ) = bundleOffset id s (cableBlock s hN x).val + j := by
  obtain ⟨⟨a, j⟩, rfl⟩ := (cableSlot s hN (Equiv.refl _)).surjective x
  refine ⟨j.val, ?_, ?_⟩ <;> simp only [cableBlock, Equiv.symm_apply_apply]
  · exact j.isLt
  · exact val_cableSlot id s hN (Equiv.refl _) ⟨a, j⟩

/-- The block of a variable is the cable whose strands contain it. -/
theorem cableBlock_eq_of_le_of_lt (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) {x : Fin N}
    {a : Fin n} (h₁ : bundleOffset id s a.val ≤ x.val)
    (h₂ : x.val < bundleOffset id s a.val + s a) : cableBlock s hN x = a := by
  obtain ⟨j, hj, hx⟩ := exists_eq_bundleOffset_add s hN x
  rcases lt_trichotomy (cableBlock s hN x).val a.val with h | h | h
  · have := bundleOffset_add_le id s (j := cableBlock s hN x) h
    simp only [id_eq] at this
    omega
  · exact Fin.ext h
  · have := bundleOffset_add_le id s (j := a) h
    simp only [id_eq] at this
    omega

/-- The blocks of the first cables stay. -/
theorem cableBlock_snoc_castLE (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (r : ℕ) {M : ℕ}
    (hM : ∑ a, Fin.snoc (α := fun _ => ℕ) s r a = M) (hle : N ≤ M) (x : Fin N) :
    cableBlock (Fin.snoc (α := fun _ => ℕ) s r) hM (x.castLE hle) =
      (cableBlock s hN x).castSucc := by
  obtain ⟨j, hj, hx⟩ := exists_eq_bundleOffset_add s hN x
  refine cableBlock_eq_of_le_of_lt _ hM ?_ ?_ <;>
    rw [Fin.val_castSucc, bundleOffset_snoc s r (by omega), Fin.val_castLE, hx]
  · omega
  · rw [Fin.snoc_castSucc]
    omega

/-- The strands behind the first cables form the last block. -/
theorem cableBlock_snoc_of_le (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N) (r : ℕ) {M : ℕ}
    (hM : ∑ a, Fin.snoc (α := fun _ => ℕ) s r a = M) (x : Fin M) (hx : N ≤ x.val) :
    cableBlock (Fin.snoc (α := fun _ => ℕ) s r) hM x = Fin.last n := by
  have hoff : bundleOffset id s n = N := by simp [bundleOffset, hN]
  have hMN : M = N + r := by
    rw [← hM, Fin.sum_univ_castSucc]
    simp [hN]
  have := x.isLt
  refine cableBlock_eq_of_le_of_lt _ hM ?_ ?_ <;>
    rw [Fin.val_last, bundleOffset_snoc s r le_rfl, hoff]
  · exact hx
  · rw [Fin.snoc_last]
    omega

/-- The last block. -/
theorem cableBlock_eq_last (s : Fin (n + 1) → ℕ) {N : ℕ} (hN : ∑ a, s a = N) {x : Fin N}
    (hx : bundleOffset id s n ≤ x.val) : cableBlock s hN x = Fin.last n := by
  have h := bundleOffset_succ id s (Fin.last n)
  have htot : bundleOffset id s (n + 1) = N := by
    rw [← hN]
    exact Finset.sum_congr rfl fun i _ => if_pos i.isLt
  simp only [id_eq, Fin.val_last] at h
  exact cableBlock_eq_of_le_of_lt s hN (by rw [Fin.val_last]; exact hx)
    (by rw [Fin.val_last, ← h, htot]; exact x.isLt)

end Braid
