/-
The profiles of the discs that belong to many words.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Profiles
import Canon.JonesUnknot.Proofs.Halves.Lanes.Words

/-!
# Profiles of many words at once

Many discs of knot diagrams are made letter by letter, each with its own letters, and their gains
are found at the same time.

* `RefinedNotions.JonesUnknot.Profiles.letter`: the gains after each disc gets a letter.
* `RefinedNotions.JonesUnknot.Profiles.hasGains_readWords`: the gains of all discs.
-/

namespace RefinedNotions.JonesUnknot

open Lanes

namespace Profiles

section Program

variable (N : ℕ)

/-- The blocks of `x` in the lanes of the mask `c`, and those of `y` in the other lanes. -/
def select (c x y : ℕ) : ℕ := y ^^^ (copies N c 9 &&& (x ^^^ y))

/-- The rim of each disc is read from the place `a * p`, where `p` is the number of its lane. -/
def turnEach (m : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, x => x
  | c :: cs, a, x => turnEach m cs (2 * a) (select N c (turnRim N m a x) x)

/-- The gains after each disc gets the letter with the numbers of its lane: `ps` tells the place on
the rim, and `qs` the kind.  The number `k` of a state, for `k < K`, is for the discs with
`4 + 2 * k` arcs on their rims. -/
def letter (K : ℕ) (ps qs : List ℕ) (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  let y := fun k q => if k < K then extend N (qs.getD 0 0) (4 + 2 * k) q
    (turnEach N (4 + 2 * k) ps 1 (low (64 * (4 + 2 * k) * N) (call s k))) else 0
  widenAll N (4 + 2 * k) ((fun z => if k = 0 then z else select N (qs.getD 2 0)
    (if k = 1 then y 0 4 else select N (qs.getD 1 0) (y 2 6) (y 1 4)) z)
      (select N (qs.getD 1 0) (y k 2) (y (k + 1) 0)))

/-- The gains of a single crossing. -/
def start (_ : ℕ) : ℕ := widenAll N 4 (newEnds N (full N 1) 4 0 0)

/-- The lanes of such states; only the selection matters. -/
def lanes : Lanes ℕ where
  width := N
  zero := 0
  add a b := a ||| b
  neg := id
  times := id
  select := select N

end Program

variable {N j u c x y : ℕ}

/-- The blocks that are selected by a mask. -/
theorem mem_select (hj : j < N) : u ∈ blocks N j (select N c x y) ↔
    if u < 512 ∧ c.testBit j then u ∈ blocks N j x else u ∈ blocks N j y := by
  have h1 := mem_blocks_mask (u := u) (x := c) (k := 9) hj
  rw [mem_blocks] at h1
  rw [select, mem_blocks, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  split_ifs with h
  · rw [h1.2 h, Bool.true_and, ← Bool.xor_assoc, Bool.xor_comm (y.testBit _), Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false, mem_blocks]
  · rw [Bool.eq_false_iff.2 fun h' => h (h1.1 h'), Bool.false_and, Bool.xor_false, mem_blocks]

end Profiles

namespace Disc

open Profiles

variable {A : Disc} {K N j : ℕ}

/-- **The rim of each disc is read from the place with the number of its lane.** -/
theorem hasGain_turnEach (hj : j < N) (h4 : 4 ≤ A.rim.length) (h8 : A.rim.length ≤ 8)
    {cs : List ℕ} : ∀ {k p x : ℕ}, (A.rotate p).IsWellFormed → 2 ^ k * digit cs j < 8 →
      (∀ v ∈ blocks N j x, (A.rotate p).HasGain v) →
        ∀ u ∈ blocks N j (turnEach N A.rim.length cs (2 ^ k) x),
          (A.rotate (p + 2 ^ k * digit cs j)).HasGain u := by
  induction cs with
  | nil => exact fun _ _ hx => hx
  | cons c cs ih =>
    intro k p x hA hk hx
    rw [digit] at hk ⊢
    rw [turnEach, ← pow_succ']
    have hl := length_rim_rotate A p
    cases hc : c.testBit j <;> rw [hc] at hk
    · rw [Bool.toNat_false, zero_add, ← mul_assoc, ← pow_succ] at hk ⊢
      refine ih hA hk fun v hv => hx v ?_
      simpa [hc] using (mem_select hj).1 hv
    · rw [Bool.toNat_true, mul_add, mul_one, ← mul_assoc, ← pow_succ] at hk ⊢
      rw [← add_assoc]
      have h2 : 2 ^ k ≤ 4 := by
        have h3 : k < 3 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (show 2 ^ k < 2 ^ 3 by omega)
        exact Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ h3)
      refine ih (rotate_rotate A p _ ▸ hA.rotate _) ((Nat.le_add_left _ _).trans_lt hk)
        fun v hv => ?_
      rw [mem_select hj] at hv
      rw [← rotate_rotate]
      split_ifs at hv with h3
      · rw [← hl] at hv
        exact hasGain_turnRim hA hj (by omega) (by omega) hx v hv
      · have := (hx v hv).1
        exact absurd ⟨by omega, hc⟩ h3

/-- The state `s` has gains of the disc `A` in the lane `j`, if there are less than `4 + 2 * K` arcs
on its rim. -/
def HasGains (K N : ℕ) (A : Disc) (s : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ k < K, A.rim.length = 4 + 2 * k → ∀ u < 512, u ∈ blocks N j (s k) → A.HasGain u

/-- The binary digits of the number of a lane. -/
theorem testBit_getD {cs : List ℕ} {k j : ℕ} :
    (cs.getD k 0).testBit j = (digit cs j).testBit k := by
  induction cs generalizing k with
  | nil => simp [digit]
  | cons c cs ih =>
    have h1 := (c.testBit j).toNat_lt
    rw [digit]
    cases k with
    | zero => cases h : c.testBit j <;> simp [h]
    | succ k =>
      rw [List.getD_cons_succ, ih, Nat.testBit_succ,
        show ((c.testBit j).toNat + 2 * digit cs j) / 2 = digit cs j by omega]

/-- **The gains after each disc gets a letter.** -/
theorem HasGains.letter {s : ℕ → ℕ} (h : A.HasGains K N s j) (hK : K ≤ 3) (hj : j < N)
    (hA : A.IsGrown 10) (hm : A.rim.length ∈ [4, 6, 8]) {i : ℕ} (hi : CanRead A.rim.length i)
    {ps qs : List ℕ} (hp : digit ps j = letterPlace i) (hq : digit qs j = letterKind i) :
    (A.step i).HasGains K N (Profiles.letter N K ps qs s) j := by
  have hl := length_rim_step hi
  have hB := length_rim_rotate A (letterPlace i)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hbit : ∀ n < 8, n.testBit 0 = (n % 2 == 1) ∧ n.testBit 1 = (n / 2 % 2 == 1) ∧
      n.testBit 2 = (n / 4 == 1) := by decide
  obtain ⟨hc0, hc1, hc2⟩ := hbit _ (letter_lt hi).2
  rw [← hq, ← testBit_getD, hq] at hc0 hc1 hc2
  intro k hk hm'
  rw [hl] at hm'
  have hk' := kind_of_endsAfter_le hi (by omega)
  have hk2 : letterKind i < 6 ∧ 6 + 2 * k = A.rim.length + 2 * (letterKind i / 2) ∨
      letterKind i / 2 = 3 ∧ A.rim.length = 8 ∧ k = 2 := by
    unfold endsAfter at hm'
    unfold letterKind at hk' ⊢
    split_ifs at hm' hk' ⊢ <;> omega
  -- the gains of the old disc, read from the right place, lead to those of the new one
  have key : ∀ n q, A.rim.length = 4 + 2 * n → q / 2 = letterKind i / 2 → ∀ u ∈ blocks N j
      (if n < K then extend N (qs.getD 0 0) (4 + 2 * n) q (turnEach N (4 + 2 * n) ps 1
        (low (64 * (4 + 2 * n) * N) (call s n))) else 0), (A.step i).HasGain u := by
    intro n q hn hq' u hu
    split_ifs at hu with hnK
    · have h0 : A.rotate 0 = A := by simp [rotate]
      have h1 := hasGain_turnEach (A := A) (k := 0) (p := 0) (cs := ps) (N := N) (j := j)
        (x := low (64 * (4 + 2 * n) * N) (call s n)) hj (by omega) (by omega)
        (h0.symm ▸ hA.isWellFormed) (by rw [hp, pow_zero, one_mul]; exact (letter_lt hi).1)
        fun v hv => by
          rw [mem_blocks_low hj] at hv
          exact h0.symm ▸ h n hnK hn v (by omega) (call_eq s n ▸ hv.2)
      rw [pow_zero, one_mul, zero_add, hp, hn] at h1
      have h2 : ∀ {b m x}, extend N b m q x = extend N b m (letterKind i) x := by
        intro b m x
        rw [extend, extend, hq']
        exact if_congr (by omega) rfl rfl
      rw [h2, ← hn, ← hB] at hu
      rw [step_eq]
      rw [← hB] at hk'
      exact (hA.rotate _).hasGain_extend hj hc0 (by omega) (by omega) hk'
        (by rw [hB, hn]; exact h1) u hu
    · simp [mem_blocks] at hu
  have hw := fun {x} => (hA.step (by omega) (by omega) hi).hasGain_widenAll (x := x) hj
    (by omega) (by omega)
  rw [hl, hm'] at hw
  intro u hu h5
  refine hw (fun v hv h6 => ?_) u hu h5
  refine key (k + 1 - letterKind i / 2 + letterKind i / 6 * 2) (letterKind i / 2 * 2) (by omega)
    (by omega) v ?_
  have hk3 : k = 0 ∧ letterKind i / 2 < 2 ∨ k = 1 ∧ letterKind i / 2 < 3 ∨
      k = 2 ∧ 0 < letterKind i / 2 ∧ letterKind i / 2 < 4 := by omega
  rw [show letterKind i / 4 = letterKind i / 2 / 2 by omega] at hc2
  rw [show letterKind i / 6 = letterKind i / 2 / 3 by omega]
  generalize letterKind i / 2 = t, qs.getD 1 0 = c, qs.getD 2 0 = d at hc1 hc2 hk3 h6 ⊢
  rcases hk3 with ⟨rfl, h7⟩ | ⟨rfl, h7⟩ | ⟨rfl, h7, h8⟩ <;> interval_cases t <;>
    simpa [mem_select hj, hc1, hc2, hv] using h6

/-- The gains of a single crossing. -/
theorem hasGains_start (hj : j < N) : (single true).HasGains K N (start N) j := by
  have hA : (single true).IsGrown 4 := .single _
  have h1 : (full N 1).testBit j = true := by
    have := (mem_blocks_full (u := 0) (k := 1) hj).2 one_pos
    rwa [mem_blocks, zero_mul, zero_add] at this
  intro k _ hm u hu h
  obtain rfl : k = 0 := by
    have : (single true).rim.length = 4 := rfl
    omega
  refine hA.hasGain_widenAll hj (by decide) (by decide) (fun v _ hv => ?_) u hu h
  refine hA.hasGain_newEnds hj le_rfl (fun e he _ => ?_) (fun e _ h => absurd h (Nat.not_lt_zero _))
    v hv
  rw [h1, zero_add]
  exact gains_single he true

end Disc

/-- **The gains of all discs** with the numbers in the lanes, if they have less than `4 + 2 * K`
arcs on their rims. -/
theorem Profiles.hasGains_readWords {K N j : ℕ} (hK : K ≤ 3) (hj : j < N) {w : ℕ} {col : ℕ → ℕ}
    {a : ℕ} (hcol : ∀ i < w, (col i).testBit j = a.testBit i) (ha : a < 2 ^ w) {A : Disc}
    (hA : Spells a A) (h2 : 256 ≤ a) {n : ℕ} (hn : a < 2 * 256 ^ n) :
    A.HasGains K N (readWords (lanes N) w col (letter N K) (start N) n 0) j := by
  refine Lanes.readWords_of (L := lanes N) (H := fun A s => A.HasGains K N s j) (K := K)
    (M := A.size)
    (val := fun x j (u : Fin 512) => x.testBit (u * N + j))
    (fun c x y j hj => funext fun u => ?_) hj
    (fun _ _ h hs k hk hm u hu hu' => h k hk hm u hu ((congrFun (hs k hk) ⟨u, hu⟩).trans hu'))
    (fun h hi _ _ h' hp hq => h'.letter hK hj h.isGrown.2 h.isGrown.1 hi hp hq)
    (Disc.hasGains_start hj) hcol ha hA le_rfl h2 hn
  have h := mem_select (u := u) (c := c) (x := x) (y := y) hj
  simp only [u.2, true_and] at h
  exact Bool.eq_iff_iff.2 (h.trans (by split_ifs <;> rfl))

end RefinedNotions.JonesUnknot
