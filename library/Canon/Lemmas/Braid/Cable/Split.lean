import Canon.Lemmas.Braid.Cable.Stabilised
import Canon.Lemmas.Braid.Garside
import Canon.Soergel.Singular.BraidComplex

/-!
# A crossing of cables with one of them split

A cable of `x + y` strands is a cable of `x` strands next to one of `y` strands.  The crossing of
two cables is then the product of the two crossings of the parts, and the blocks of the strands,
at the start and at the end, are unions of the finer blocks.

## Main results

* `Braid.splitSlot`: the sizes with one slot split; `Fin.predAbove` joins the two slots again.
* `Braid.cableBraid_split_hi`, `Braid.cableBraid_split_lo`: the crossing is the product of the
  crossings of the parts.
* `Braid.cableBlock_splitSlot`, `Braid.cableEndBlock_split_hi`, `Braid.cableEndBlock_split_lo`:
  the blocks.
* `Braid.endColours_split_hi`, `Braid.endColours_split_lo`: the sizes at the end.
-/

noncomputable section

namespace Braid

open Garside QuantumInvariant Soergel.Singular

/-! ### Crossings with more strands -/

/-- More strands in the first cable cross one after the other. -/
theorem blockCrossingWord_add_left (a m m' n : ℕ) :
    blockCrossingWord a (m + m') n =
      blockCrossingWord a m n ++ blockCrossingWord (a + m) m' n := by
  induction m' with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc m k 1, blockCrossingWord_succ_left, ih, blockCrossingWord_succ_left,
      List.append_assoc, Nat.add_assoc a m k]

/-- More strands in the second cable: those standing last cross first. -/
theorem evalWord_blockCrossingWord_add_right {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}
    (h : Garside.ArtinFamily s M) {a m n n' : ℕ} (hM : a + m + (n + n') ≤ M + 1) :
    evalWord s (blockCrossingWord a m (n + n')) =
      evalWord s (blockCrossingWord (a + n) m n') * evalWord s (blockCrossingWord a m n) := by
  induction n' with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc n k 1, h.evalWord_blockCrossingWord_succ_right (by omega), ih (by omega),
      h.evalWord_blockCrossingWord_succ_right (by omega), mul_assoc, Nat.add_assoc a n k]

variable {n : ℕ}

/-! ### Sizes with one slot split -/

/-- The sizes `μ` with the slot `p` split into a slot of `x` strands and one of `y` behind it. -/
def splitSlot (μ : Fin n → ℕ) (p : Fin n) (x y : ℕ) (z : Fin (n + 1)) : ℕ :=
  if z.val = p.val then x else if z.val = p.val + 1 then y else μ (p.predAbove z)

/-- The slot that a slot of the split sizes comes from. -/
theorem val_predAbove (p : Fin n) (z : Fin (n + 1)) :
    (p.predAbove z).val = if p.val < z.val then z.val - 1 else z.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem splitSlot_fst (μ : Fin n → ℕ) {p : Fin n} (x y : ℕ) {z : Fin (n + 1)}
    (h : z.val = p.val) : splitSlot μ p x y z = x :=
  if_pos h

theorem splitSlot_snd (μ : Fin n → ℕ) {p : Fin n} (x y : ℕ) {z : Fin (n + 1)}
    (h : z.val = p.val + 1) : splitSlot μ p x y z = y := by
  rw [splitSlot, if_neg (by omega), if_pos h]

theorem splitSlot_of_lt (μ : Fin n → ℕ) {p : Fin n} (x y : ℕ) {z : Fin (n + 1)} {w : Fin n}
    (h : z.val < p.val) (hw : w.val = z.val) : splitSlot μ p x y z = μ w := by
  rw [splitSlot, if_neg (by omega), if_neg (by omega)]
  refine congrArg μ (Fin.ext ?_)
  rw [val_predAbove, hw, if_neg (by omega)]

theorem splitSlot_of_gt (μ : Fin n → ℕ) {p : Fin n} (x y : ℕ) {z : Fin (n + 1)} {w : Fin n}
    (h : p.val + 1 < z.val) (hw : w.val + 1 = z.val) : splitSlot μ p x y z = μ w := by
  rw [splitSlot, if_neg (by omega), if_neg (by omega)]
  refine congrArg μ (Fin.ext ?_)
  rw [val_predAbove, if_pos (by omega)]
  omega

/-- The offsets of the split sizes. -/
theorem bundleOffset_splitSlot (μ : Fin n → ℕ) {p : Fin n} {x y : ℕ} (hxy : μ p = x + y) {z : ℕ}
    (hz : z ≤ n + 1) :
    bundleOffset id (splitSlot μ p x y) z =
      if z ≤ p.val then bundleOffset id μ z
      else if z = p.val + 1 then bundleOffset id μ p.val + x
      else bundleOffset id μ (z - 1) := by
  induction z with
  | zero => simp [bundleOffset]
  | succ z ih =>
    have h := bundleOffset_succ id (splitSlot μ p x y) ⟨z, by omega⟩
    rw [ih (by omega)] at h
    rw [h, id_eq]
    have hp := bundleOffset_succ id μ p
    rw [id_eq, hxy] at hp
    rcases lt_trichotomy z p.val with hlt | heq | hgt
    · rw [if_pos hlt.le, if_pos (by omega),
        splitSlot_of_lt μ x y (w := ⟨z, by omega⟩) hlt rfl]
      exact (bundleOffset_succ id μ ⟨z, _⟩).symm
    · rw [if_pos heq.le, if_neg (by omega), if_pos (by omega), splitSlot_fst μ x y heq, heq]
    · rw [if_neg (by omega), if_neg (by omega : ¬ z + 1 ≤ p.val), if_neg (by omega : z + 1 ≠ _)]
      split_ifs with hz'
      · rw [splitSlot_snd μ x y hz', hz', Nat.add_sub_cancel, hp, Nat.add_assoc]
      · obtain ⟨v, rfl⟩ : ∃ v, z = v + 1 := ⟨z - 1, by omega⟩
        rw [splitSlot_of_gt μ x y (w := ⟨v, by omega⟩) (show p.val + 1 < v + 1 by omega) rfl]
        exact (bundleOffset_succ id μ ⟨v, _⟩).symm

/-- The number of strands stays. -/
theorem sum_splitSlot (μ : Fin n → ℕ) {p : Fin n} {x y : ℕ} (hxy : μ p = x + y) :
    ∑ z, splitSlot μ p x y z = ∑ a, μ a := by
  have htot : ∀ {m : ℕ} (κ : Fin m → ℕ), bundleOffset id κ m = ∑ a, κ a := fun κ =>
    Finset.sum_congr rfl fun i _ => if_pos i.isLt
  rw [← htot, ← htot, bundleOffset_splitSlot μ hxy le_rfl, if_neg (by omega)]
  split_ifs with hp
  · have := bundleOffset_succ id μ p
    rw [id_eq, hxy, show p.val + 1 = n by omega] at this
    omega
  · rw [Nat.add_sub_cancel]

/-- **The blocks are unions of the finer blocks.** -/
theorem cableBlock_splitSlot (μ : Fin n → ℕ) {p : Fin n} {x y : ℕ} (hxy : μ p = x + y) {N : ℕ}
    (hN : ∑ a, μ a = N) (hN' : ∑ z, splitSlot μ p x y z = N) (t : Fin N) :
    p.predAbove (cableBlock (splitSlot μ p x y) hN' t) = cableBlock μ hN t := by
  obtain ⟨j, hj, ht⟩ := exists_eq_bundleOffset_add (splitSlot μ p x y) hN' t
  set z := cableBlock (splitSlot μ p x y) hN' t
  rw [bundleOffset_splitSlot μ hxy (by omega)] at ht
  symm
  rcases lt_trichotomy z.val p.val with hlt | heq | hgt
  · rw [splitSlot_of_lt μ x y (w := p.predAbove z) hlt
      (by rw [val_predAbove, if_neg (by omega)])] at hj
    rw [if_pos hlt.le] at ht
    refine cableBlock_eq_of_le_of_lt μ hN ?_ ?_ <;> rw [val_predAbove, if_neg (by omega)] <;>
      omega
  · rw [splitSlot_fst μ x y heq] at hj
    rw [if_pos heq.le, heq] at ht
    have hz : p.predAbove z = p := Fin.ext (by rw [val_predAbove, if_neg (by omega), heq])
    rw [hz]
    exact cableBlock_eq_of_le_of_lt μ hN (by omega) (by omega)
  · rw [if_neg (by omega)] at ht
    rcases eq_or_ne z.val (p.val + 1) with heq | hne
    · rw [splitSlot_snd μ x y heq] at hj
      rw [if_pos heq] at ht
      have hz : p.predAbove z = p := Fin.ext (by rw [val_predAbove, if_pos (by omega)]; omega)
      rw [hz]
      exact cableBlock_eq_of_le_of_lt μ hN (by omega) (by omega)
    · rw [splitSlot_of_gt μ x y (w := p.predAbove z) (by omega)
        (by rw [val_predAbove, if_pos hgt]; omega)] at hj
      rw [if_neg hne] at ht
      refine cableBlock_eq_of_le_of_lt μ hN ?_ ?_ <;> rw [val_predAbove, if_pos hgt] <;> omega

/-! ### Letters -/

/-- A letter on the slots one further. -/
def raiseLetter (l : Fin (n - 1) × Bool) : Fin (n + 1 - 1) × Bool :=
  (⟨l.1.val + 1, by omega⟩, l.2)

/-- The word of a letter in the sizes before it. -/
theorem letterWord_eq (κ : Fin n → ℕ) (l : Fin (n - 1) × Bool) {a b : Fin n}
    (ha : a.val = l.1.val) (hb : b.val = l.1.val + 1) :
    letterWord κ l =
      if l.2 then blockCrossingWord (bundleOffset id κ l.1.val) (κ b) (κ a)
      else invWord (blockCrossingWord (bundleOffset id κ l.1.val) (κ a) (κ b)) := by
  rw [show κ a = κ ⟨l.1.val, by omega⟩ from congrArg κ (Fin.ext ha),
    show κ b = κ ⟨l.1.val + 1, by omega⟩ from congrArg κ (Fin.ext hb)]
  unfold letterWord
  split_ifs
  · rfl
  · rw [bundleOffset_comp_slotSwap id κ l.1 (by omega)]
    simp [slotSwap]

/-- A letter from the first slots. -/
theorem cableBraid_singleton (μ : Fin n → ℕ) {N : ℕ} (hN : ∑ a, μ a = N)
    (l : Fin (n - 1) × Bool) :
    cableBraid μ hN [l] (Equiv.refl _) = evalWord (BraidGroup.σNat N) (letterWord μ l) := by
  rw [cableBraid, cableBraid, mul_one, cableStep_eq_evalWord]
  simp

/-- Two letters from the first slots. -/
theorem cableBraid_pair (μ : Fin n → ℕ) {N : ℕ} (hN : ∑ a, μ a = N)
    (l l' : Fin (n - 1) × Bool) :
    cableBraid μ hN [l, l'] (Equiv.refl _) =
      evalWord (BraidGroup.σNat N) (letterWord μ l) *
        evalWord (BraidGroup.σNat N) (letterWord (μ ∘ slotSwap l.1) l') := by
  rw [cableBraid, cableBraid, cableBraid, mul_one, cableStep_eq_evalWord, cableStep_eq_evalWord]
  simp [slotSwap]

/-- **A crossing with the second cable split.** -/
theorem cableBraid_split_hi (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) {x y : ℕ}
    (hxy : μ (Soergel.hi n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (hN' : ∑ z, splitSlot μ (Soergel.hi n j) x y z = N) :
    cableBraid (splitSlot μ (Soergel.hi n j) x y) hN' [liftLetter (j, e), raiseLetter (j, e)]
        (Equiv.refl _) =
      cableBraid μ hN [(j, e)] (Equiv.refl _) := by
  set lo : Fin n := Soergel.lo n j
  set hi : Fin n := Soergel.hi n j
  have hlo : lo.val = j.val := rfl
  have hhi : hi.val = j.val + 1 := rfl
  set ν := splitSlot μ hi x y
  let A : Fin (n + 1) := ⟨j.val, by omega⟩
  let B : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  let C : Fin (n + 1) := ⟨j.val + 2, by omega⟩
  set i := (liftLetter (j, e)).1
  have hA : ν A = μ lo := splitSlot_of_lt μ x y (by simp [A, hhi]) rfl
  have hB : ν B = x := splitSlot_fst μ x y rfl
  have hC : ν C = y := splitSlot_snd μ x y rfl
  have hB' : (ν ∘ slotSwap i) B = μ lo := by
    rw [Function.comp_apply, ← hA]
    exact congrArg ν (Fin.ext (by simp [val_slotSwap, i, A, B, liftLetter]))
  have hA' : (ν ∘ slotSwap i) A = x := by
    rw [Function.comp_apply, ← hB]
    exact congrArg ν (Fin.ext (by simp [val_slotSwap, i, A, B, liftLetter]))
  have hC' : (ν ∘ slotSwap i) C = y := by
    rw [Function.comp_apply, ← hC]
    exact congrArg ν (Fin.ext (by simp [val_slotSwap, i, C, liftLetter]))
  have hoff : bundleOffset id ν j.val = bundleOffset id μ j.val := by
    rw [bundleOffset_splitSlot μ hxy (by omega), if_pos (by omega)]
  have hoff' : bundleOffset id (ν ∘ slotSwap i) (j.val + 1) = bundleOffset id μ j.val + x := by
    rw [bundleOffset_succ id (ν ∘ slotSwap i) A, id_eq, hA']
    exact congrArg (· + x) ((bundleOffset_comp_slotSwap id ν i (by simp [i, A, liftLetter])).trans
      hoff)
  have hle : bundleOffset id μ j.val + μ lo + (x + y) ≤ N := by
    have h1 := bundleOffset_succ id μ lo
    have h2 := bundleOffset_add_le_sum id μ hi
    simp only [id_eq, hlo, hhi, hxy, hN] at h1 h2
    omega
  rw [cableBraid_pair, cableBraid_singleton,
    letterWord_eq μ (j, e) (a := lo) (b := hi) hlo hhi,
    letterWord_eq ν (liftLetter (j, e)) (a := A) (b := B) rfl rfl,
    letterWord_eq (ν ∘ slotSwap i) (raiseLetter (j, e)) (a := B) (b := C) rfl rfl,
    hA, hB, hB', hC', hxy]
  simp only [liftLetter, raiseLetter, hoff, hoff']
  cases e
  · simp only [Bool.false_eq_true, if_false, evalWord_invWord]
    rw [evalWord_blockCrossingWord_add_right (artinFamily_σNat N) (by omega), mul_inv_rev]
  · simp only [if_true]
    rw [blockCrossingWord_add_left, evalWord_append]

/-- **A crossing with the first cable split.** -/
theorem cableBraid_split_lo (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) {x y : ℕ}
    (hxy : μ (Soergel.lo n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (hN' : ∑ z, splitSlot μ (Soergel.lo n j) x y z = N) :
    cableBraid (splitSlot μ (Soergel.lo n j) x y) hN' [raiseLetter (j, e), liftLetter (j, e)]
        (Equiv.refl _) =
      cableBraid μ hN [(j, e)] (Equiv.refl _) := by
  set lo : Fin n := Soergel.lo n j
  set hi : Fin n := Soergel.hi n j
  have hlo : lo.val = j.val := rfl
  have hhi : hi.val = j.val + 1 := rfl
  set ν := splitSlot μ lo x y
  let A : Fin (n + 1) := ⟨j.val, by omega⟩
  let B : Fin (n + 1) := ⟨j.val + 1, by omega⟩
  let C : Fin (n + 1) := ⟨j.val + 2, by omega⟩
  set i := (raiseLetter (j, e)).1
  have hA : ν A = x := splitSlot_fst μ x y rfl
  have hB : ν B = y := splitSlot_snd μ x y rfl
  have hC : ν C = μ hi := splitSlot_of_gt μ x y (by simp [C, hlo]) rfl
  have hA' : (ν ∘ slotSwap i) A = x := by
    rw [Function.comp_apply, ← hA]
    exact congrArg ν (Fin.ext (by simp [val_slotSwap, i, A, raiseLetter]; omega))
  have hB' : (ν ∘ slotSwap i) B = μ hi := by
    rw [Function.comp_apply, ← hC]
    exact congrArg ν (Fin.ext (by simp [val_slotSwap, i, B, C, raiseLetter]))
  have hoff : bundleOffset id ν j.val = bundleOffset id μ j.val := by
    rw [bundleOffset_splitSlot μ hxy (by omega), if_pos (by omega)]
  have hoff₁ : bundleOffset id ν (j.val + 1) = bundleOffset id μ j.val + x := by
    rw [bundleOffset_succ id ν A, id_eq, hA]
    exact congrArg (· + x) hoff
  have hoff' : bundleOffset id (ν ∘ slotSwap i) j.val = bundleOffset id μ j.val :=
    (bundleOffset_comp_slotSwap id ν i (by simp [i, raiseLetter]; omega)).trans hoff
  have hle : bundleOffset id μ j.val + (x + y) + μ hi ≤ N := by
    have h1 := bundleOffset_succ id μ lo
    have h2 := bundleOffset_add_le_sum id μ hi
    simp only [id_eq, hlo, hhi, hxy, hN] at h1 h2
    omega
  rw [cableBraid_pair, cableBraid_singleton,
    letterWord_eq μ (j, e) (a := lo) (b := hi) hlo hhi,
    letterWord_eq ν (raiseLetter (j, e)) (a := B) (b := C) rfl rfl,
    letterWord_eq (ν ∘ slotSwap i) (liftLetter (j, e)) (a := A) (b := B) rfl rfl,
    hB, hC, hA', hB', hxy]
  simp only [liftLetter, raiseLetter, hoff₁, hoff']
  cases e
  · simp only [Bool.false_eq_true, if_false, evalWord_invWord]
    rw [blockCrossingWord_add_left, evalWord_append, mul_inv_rev]
  · simp only [if_true]
    rw [evalWord_blockCrossingWord_add_right (artinFamily_σNat N) (by omega)]

/-! ### The end of the words -/

/-- The sizes of the cables in their slots at the end of a word are the colours there. -/
theorem comp_slotsAfter_symm_eq_endColours (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    μ ∘ (slotsAfter w (Equiv.refl _)).symm = endColours w μ := by
  suffices h : ∀ e : Fin n ≃ Fin n,
      μ ∘ (slotsAfter w e).symm = endColours w (μ ∘ e.symm) by simpa using h (Equiv.refl _)
  induction w with
  | nil => exact fun _ => rfl
  | cons l w ih =>
    intro e
    rw [slotsAfter, ih, endColours]
    refine congrArg (endColours w) ?_
    funext z
    simp [slotSwap, BraidGroup.adjSwap]

/-- The sizes at the end of a crossing with the second cable split are the sizes after the
crossing, with the first slot split. -/
theorem endColours_split_hi (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) (x y : ℕ) :
    endColours [liftLetter (j, e), raiseLetter (j, e)] (splitSlot μ (Soergel.hi n j) x y) =
      splitSlot (endColours [(j, e)] μ) (Soergel.lo n j) x y := by
  funext z
  simp only [endColours, Function.comp_apply, splitSlot]
  simp only [BraidGroup.adjSwap, Soergel.lo, Soergel.hi, Equiv.swap_apply_def, liftLetter,
    raiseLetter, Fin.ext_iff, val_predAbove, apply_ite Fin.val]
  split_ifs <;> first
    | rfl
    | omega
    | (refine congrArg μ (Fin.ext ?_); simp only [val_predAbove]; split_ifs <;> omega)

/-- The sizes at the end of a crossing with the first cable split are the sizes after the
crossing, with the second slot split. -/
theorem endColours_split_lo (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) (x y : ℕ) :
    endColours [raiseLetter (j, e), liftLetter (j, e)] (splitSlot μ (Soergel.lo n j) x y) =
      splitSlot (endColours [(j, e)] μ) (Soergel.hi n j) x y := by
  funext z
  simp only [endColours, Function.comp_apply, splitSlot]
  simp only [BraidGroup.adjSwap, Soergel.lo, Soergel.hi, Equiv.swap_apply_def, liftLetter,
    raiseLetter, Fin.ext_iff, val_predAbove, apply_ite Fin.val]
  split_ifs <;> first
    | rfl
    | omega
    | (refine congrArg μ (Fin.ext ?_); simp only [val_predAbove]; split_ifs <;> omega)

/-- The blocks depend only on the sizes. -/
private theorem cableBlock_eq_of_eq {s s' : Fin n → ℕ} (h : s = s') {N : ℕ} (hN : ∑ a, s a = N)
    (hN' : ∑ a, s' a = N) (t : Fin N) : cableBlock s hN t = cableBlock s' hN' t := by
  subst h
  rfl

/-- The blocks at the end, the second cable split. -/
theorem cableEndBlock_split_hi (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) {x y : ℕ}
    (hxy : μ (Soergel.hi n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (hN' : ∑ z, splitSlot μ (Soergel.hi n j) x y z = N) (t : Fin N) :
    (Soergel.lo n j).predAbove (cableEndBlock (splitSlot μ (Soergel.hi n j) x y) hN'
        [liftLetter (j, e), raiseLetter (j, e)] t) = cableEndBlock μ hN [(j, e)] t := by
  have hend : endColours [(j, e)] μ (Soergel.lo n j) = x + y := by
    rw [endColours, endColours, colour_swap_lo, hxy]
  have hM : ∑ a, endColours [(j, e)] μ a = N := (Equiv.sum_comp _ μ).trans hN
  unfold cableEndBlock
  rw [cableBlock_eq_of_eq ((comp_slotsAfter_symm_eq_endColours _ _).trans
      (endColours_split_hi μ j e x y)) _ ((sum_splitSlot _ hend).trans hM),
    cableBlock_eq_of_eq (comp_slotsAfter_symm_eq_endColours μ _) _ hM]
  exact cableBlock_splitSlot _ hend hM _ t

/-- The blocks at the end, the first cable split. -/
theorem cableEndBlock_split_lo (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) {x y : ℕ}
    (hxy : μ (Soergel.lo n j) = x + y) {N : ℕ} (hN : ∑ a, μ a = N)
    (hN' : ∑ z, splitSlot μ (Soergel.lo n j) x y z = N) (t : Fin N) :
    (Soergel.hi n j).predAbove (cableEndBlock (splitSlot μ (Soergel.lo n j) x y) hN'
        [raiseLetter (j, e), liftLetter (j, e)] t) = cableEndBlock μ hN [(j, e)] t := by
  have hend : endColours [(j, e)] μ (Soergel.hi n j) = x + y := by
    rw [endColours, endColours, colour_swap_hi, hxy]
  have hM : ∑ a, endColours [(j, e)] μ a = N := (Equiv.sum_comp _ μ).trans hN
  unfold cableEndBlock
  rw [cableBlock_eq_of_eq ((comp_slotsAfter_symm_eq_endColours _ _).trans
      (endColours_split_lo μ j e x y)) _ ((sum_splitSlot _ hend).trans hM),
    cableBlock_eq_of_eq (comp_slotsAfter_symm_eq_endColours μ _) _ hM]
  exact cableBlock_splitSlot _ hend hM _ t

end Braid
