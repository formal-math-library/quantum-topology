/-
Lanes that change their places.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Basic

/-!
# Lanes that change their places

The lanes of long numbers are sorted or condensed by a network.  In each step of the first kind some
lanes exchange their places with the lanes at a fixed distance, and in each step of the second kind
some lanes move down by a fixed distance.

* `RefinedNotions.Lanes.exists_route`: each lane has a place when they are sorted.
* `RefinedNotions.Lanes.exists_condense`: each lane of a mask has a place when they are condensed.
-/

namespace RefinedNotions.Lanes

/-- The lanes of the mask `m` exchange their places with the lanes that are `s` places higher. -/
def exchange (s m c : ℕ) : ℕ :=
  let t := Nat.land (Nat.xor c (Nat.shiftRight c s)) m
  Nat.xor (Nat.xor c t) (Nat.shiftLeft t s)

/-- The steps of a network, one after the other: each one is a distance and a mask. -/
def route (ps : List (ℕ × ℕ)) : ℕ → ℕ := ps.rec id fun p _ f c => f (exchange p.1 p.2 c)

/-- The bits after a step. -/
theorem testBit_exchange {s m c i : ℕ} : (exchange s m c).testBit i =
    (c.testBit i ^^ (m.testBit i && (c.testBit i ^^ c.testBit (i + s))) ^^
      (decide (s ≤ i) && (m.testBit (i - s) && (c.testBit (i - s) ^^ c.testBit (i - s + s))))) := by
  change (c ^^^ ((c ^^^ c >>> s) &&& m) ^^^ ((c ^^^ c >>> s) &&& m) <<< s).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    add_comm s, Bool.and_comm (m.testBit _), ge_iff_le]

/-- The new place of a lane. -/
theorem exists_exchange {s m : ℕ} (h : m &&& m <<< s = 0) (j : ℕ) :
    ∃ j', ∀ c, (exchange s m c).testBit j' = c.testBit j := by
  have h' : ∀ i, m.testBit i → m.testBit (i + s) = false := fun i hi => by
    have := congrArg (Nat.testBit · (i + s)) h
    simpa [Nat.testBit_and, Nat.testBit_shiftLeft, hi] using this
  by_cases h1 : m.testBit j
  · refine ⟨j + s, fun c => ?_⟩
    rw [testBit_exchange, h' j h1, decide_eq_true (Nat.le_add_left s j), Nat.add_sub_cancel, h1]
    cases c.testBit j <;> cases c.testBit (j + s) <;> rfl
  rw [Bool.not_eq_true] at h1
  by_cases h2 : s ≤ j ∧ m.testBit (j - s)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2.1
    rw [Nat.add_sub_cancel] at h2
    refine ⟨i, fun c => ?_⟩
    have h3 : (decide (s ≤ i) && m.testBit (i - s)) = false := by
      by_cases h3 : s ≤ i
      · have h4 : m.testBit (i - s) = false := by
          by_contra h4
          have := h' _ (by simpa using h4)
          rw [Nat.sub_add_cancel h3, h2.2] at this
          exact Bool.false_ne_true this.symm
        rw [h4, Bool.and_false]
      · rw [decide_eq_false h3, Bool.false_and]
    rw [testBit_exchange, h2.2, ← Bool.and_assoc, h3]
    cases c.testBit i <;> cases c.testBit (i + s) <;> rfl
  · refine ⟨j, fun c => ?_⟩
    have h3 : (decide (s ≤ j) && m.testBit (j - s)) = false := by
      by_cases h3 : s ≤ j
      · rw [Bool.eq_false_iff.2 fun h4 => h2 ⟨h3, h4⟩, Bool.and_false]
      · rw [decide_eq_false h3, Bool.false_and]
    rw [testBit_exchange, h1, ← Bool.and_assoc, h3, Bool.false_and, Bool.false_and, Bool.xor_false,
      Bool.xor_false]

/-- **No lane is lost** when the lanes are sorted. -/
theorem exists_route {ps : List (ℕ × ℕ)} (h : ∀ p ∈ ps, p.2 &&& p.2 <<< p.1 = 0) (j : ℕ) :
    ∃ j', ∀ c, (route ps c).testBit j' = c.testBit j := by
  induction ps generalizing j with
  | nil => exact ⟨j, fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨i, hi⟩ := exists_exchange (h p (by simp)) j
    obtain ⟨k, hk⟩ := ih (fun q hq => h q (by simp [hq])) i
    exact ⟨k, fun c => (hk _).trans (hi c)⟩

/-- The lanes of the mask `m` move down by `s` places. -/
def slide (s m c : ℕ) : ℕ :=
  let t := Nat.land c m
  Nat.xor (Nat.xor c t) (Nat.shiftRight t s)

/-- The steps of a network that condenses lanes, one after the other: each one is a distance and a
mask. -/
def condense (ps : List (ℕ × ℕ)) : ℕ → ℕ := ps.rec id fun p _ f c => f (slide p.1 p.2 c)

/-- No lane of the mask `live` is lost in the steps of such a network. -/
def keeps (ps : List (ℕ × ℕ)) : ℕ → Bool :=
  ps.rec (fun _ => true) fun p _ f live =>
    let t := Nat.land live p.2
    let t' := Nat.shiftRight t p.1
    (Nat.land (Nat.xor live t) t').beq 0 && (Nat.shiftLeft t' p.1).beq t && f (slide p.1 p.2 live)

/-- The new place of a lane that moves or stays. -/
theorem exists_slide {s m live j : ℕ} (h1 : (live ^^^ (live &&& m)) &&& (live &&& m) >>> s = 0)
    (h2 : (live &&& m) >>> s <<< s = live &&& m) (hj : live.testBit j) :
    ∃ j', ∀ c, c &&& live = c → (slide s m c).testBit j' = c.testBit j := by
  have h3 : ∀ i, live.testBit i → m.testBit i = false → live.testBit (i + s) →
      m.testBit (i + s) = false := fun i hi hm hi' => by
    have := congrArg (Nat.testBit · i) h1
    simpa [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hi, hm, hi', add_comm s]
      using this
  have hbit : ∀ c i, (slide s m c).testBit i = (c.testBit i ^^ (c.testBit i && m.testBit i) ^^
      (c.testBit (i + s) && m.testBit (i + s))) := fun c i => by
    change (c ^^^ (c &&& m) ^^^ (c &&& m) >>> s).testBit i = _
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, add_comm s]
  have hc' : ∀ c, c &&& live = c → ∀ i, c.testBit i → live.testBit i := fun c hc i hi => by
    rw [← hc, Nat.testBit_and, Bool.and_eq_true] at hi
    exact hi.2
  cases hm : m.testBit j with
  | true =>
    have h4 := congrArg (Nat.testBit · j) h2
    simp only [Nat.testBit_shiftLeft, Nat.testBit_and, hj, hm, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq] at h4
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h4.1
    refine ⟨i, fun c hc => ?_⟩
    have h5 : (c.testBit i ^^ (c.testBit i && m.testBit i)) = false := by
      cases h5 : c.testBit i
      · rfl
      · cases h6 : m.testBit i
        · exact absurd ((h3 i (hc' c hc i h5) h6 hj).symm.trans hm) Bool.false_ne_true
        · rfl
    rw [hbit, h5, hm]
    simp
  | false =>
    refine ⟨j, fun c hc => ?_⟩
    have h5 : (c.testBit (j + s) && m.testBit (j + s)) = false := by
      cases h5 : c.testBit (j + s)
      · rfl
      · exact h3 j hj hm (hc' c hc _ h5)
    rw [hbit, h5, hm]
    simp

/-- **No lane of a mask is lost** when its lanes are condensed. -/
theorem exists_condense {ps : List (ℕ × ℕ)} {live : ℕ} (h : keeps ps live) {j : ℕ}
    (hj : live.testBit j) : ∃ j', ∀ c, (condense ps (c &&& live)).testBit j' = c.testBit j := by
  suffices H : ∃ j', ∀ c, c &&& live = c → (condense ps c).testBit j' = c.testBit j by
    obtain ⟨j', h'⟩ := H
    refine ⟨j', fun c => ?_⟩
    rw [h' _ (by rw [Nat.land_assoc, Nat.and_self]), Nat.testBit_and, hj, Bool.and_true]
  induction ps generalizing live j with
  | nil => exact ⟨j, fun _ _ => rfl⟩
  | cons p ps ih =>
    have h' : (((live ^^^ (live &&& p.2)) &&& (live &&& p.2) >>> p.1).beq 0 &&
        ((live &&& p.2) >>> p.1 <<< p.1).beq (live &&& p.2) &&
          keeps ps (slide p.1 p.2 live)) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h'
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.eq_of_beq_eq_true h2
    obtain ⟨i, hi⟩ := exists_slide h1 h2 hj
    obtain ⟨k, hk⟩ := ih h3 ((hi live (Nat.and_self _)).trans hj)
    refine ⟨k, fun c hc => (hk _ ?_).trans (hi c hc)⟩
    have hc' : ∀ i, c.testBit i → live.testBit i := fun i hi => by
      rw [← hc, Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
    have h4 : ∀ i, live.testBit i → p.2.testBit i = false → live.testBit (i + p.1) →
        p.2.testBit (i + p.1) = false := fun i hi hm hi' => by
      have := congrArg (Nat.testBit · i) h1
      simpa [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hi, hm, hi', add_comm p.1]
        using this
    refine Nat.eq_of_testBit_eq fun i => ?_
    have h5 := hc' i
    have h6 := hc' (i + p.1)
    have h7 := h4 i
    change ((c ^^^ (c &&& p.2) ^^^ (c &&& p.2) >>> p.1) &&&
      (live ^^^ (live &&& p.2) ^^^ (live &&& p.2) >>> p.1)).testBit i =
        (c ^^^ (c &&& p.2) ^^^ (c &&& p.2) >>> p.1).testBit i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, add_comm p.1]
    revert h5 h6 h7
    cases c.testBit i <;> cases c.testBit (i + p.1) <;> cases live.testBit i <;>
      cases live.testBit (i + p.1) <;> cases p.2.testBit i <;> cases p.2.testBit (i + p.1) <;> simp

end RefinedNotions.Lanes
