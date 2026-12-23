/-
The values of a flat function around a strip whose first arc is deleted.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.StripDelete

/-!
# Flat functions at a strip

A function that is flat for the deletion of the first arc of a strip has two values in the first
square, `A` at the corner of the crossing `0` and `B` at that of the crossing `k + 1`.  Along the
remaining arc its jump starts with their difference and changes at the points of the two
generators only.

## Main results

* `FloerAnalysis.Gadget.IsStrip.flat_jump`: the jumps of a flat function on the second arc.
* `FloerAnalysis.Gadget.IsStrip.alternation_bump`: the boundary of the half of the first square.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode alternation codeMap cornerSum endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}

theorem IsStrip.faceNext_rung (h : IsStrip hc o P L k N) {i : ℕ} (hi : i ≤ N) :
    faceNext edge (corner hc o i 3) = corner hc o (k + i) 0 ∧
      faceNext edge (corner hc o (k + i) 1) = corner hc o i 2 := by
  constructor
  · rw [faceNext, h.edge_rung hi]
    refine Prod.ext rfl ?_
    have : ∀ l : ZMod 4, l + 1 - 1 = l + 0 := by decide
    exact this _
  · rw [faceNext, h.rung i hi]
    refine Prod.ext rfl ?_
    have : ∀ l : ZMod 4, l + 3 - 1 = l + 2 := by decide
    exact this _

/-- The equation of a domain in the corners along the circle. -/
theorem IsStrip.alternation_pt (h : IsStrip hc o P L k N) (D : Fin m × ZMod 4 → ℤ) (n : ℕ) :
    alternation D (pt hc o n) = D (corner hc o n 1) - D (corner hc o n 2) -
      (D (corner hc o n 0) - D (corner hc o n 3)) := by
  have hj : endColour (pos hc o n) = false := (colour_pos hc o n).trans h.colour
  simp only [endColour, decide_eq_false_iff_not] at hj
  simp only [alternation, corner]
  generalize (pos hc o n).2 = j at hj
  have h4 : ∀ j : ZMod 4, ¬ (j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  rcases h4 j hj with rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
      show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl] <;> ring

theorem IsStrip.cornerSum_pt_corners (h : IsStrip hc o P L k N) (D : Fin m × ZMod 4 → ℤ) (n : ℕ) :
    cornerSum D (pt hc o n) = D (corner hc o n 0) + D (corner hc o n 1) + D (corner hc o n 2) +
      D (corner hc o n 3) := by
  have hj : endColour (pos hc o n) = false := (colour_pos hc o n).trans h.colour
  simp only [endColour, decide_eq_false_iff_not] at hj
  rw [cornerSum]
  simp only [corner]
  generalize (pos hc o n).2 = j at hj
  have h4 : ∀ j : ZMod 4, ¬ (j = 1 ∨ j = 3) → j = 0 ∨ j = 2 := by decide
  rcases h4 j hj with rfl | rfl
  · simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
      show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl]
  · simp only [show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl]
    ring

/-! ### Half of the first square -/

theorem bump_nonneg (d : Fin m × ZMod 4) : 0 ≤ bump hc o k d := by
  rw [bump]
  split_ifs <;> omega

theorem bump_of_ne (h : IsStrip hc o P L k N) {p : Fin m} (hp : ∀ i < L, pt hc o i ≠ p)
    (j : ZMod 4) : bump hc o k (p, j) = 0 := by
  refine if_neg ?_
  have := h.lt_right
  rintro (e | e) <;> exact hp _ (by omega) (congrArg Prod.fst e).symm

theorem IsStrip.bump_corner (h : IsStrip hc o P L k N) {n : ℕ} (hn : n < L) (j : ZMod 4) :
    bump hc o k (corner hc o n j) =
      if (n = 0 ∧ j = 3) ∨ (n = k ∧ j = 0) then 1 else 0 := by
  have := h.lt_right
  rw [bump]
  simp only [h.corner_inj hn (show 0 < L by omega), h.corner_inj hn (show k < L by omega)]

/-- The values of the half square at a crossing of the circle. -/
theorem IsStrip.bump_values (h : IsStrip hc o P L k N) {n : ℕ} (hn : n < L) :
    bump hc o k (corner hc o n 0) = unit k n ∧ bump hc o k (corner hc o n 1) = 0 ∧
      bump hc o k (corner hc o n 2) = 0 ∧ bump hc o k (corner hc o n 3) = unit 0 n := by
  simp only [h.bump_corner hn, unit,
    show ((1 : ZMod 4) = 3) = False by simp; decide, show ((2 : ZMod 4) = 3) = False by simp; decide,
    show ((1 : ZMod 4) = 0) = False by simp; decide, show ((2 : ZMod 4) = 0) = False by simp; decide,
    show ((0 : ZMod 4) = 3) = False by simp; decide, show ((3 : ZMod 4) = 0) = False by simp; decide,
    and_false, or_false, false_or, and_true, if_false, and_self]

theorem bump_le_interval {n : ℕ} (hn : 1 ≤ n)
    (d : Fin m × ZMod 4) : bump hc o k d ≤ interval hc o k 0 n d := by
  classical
  rw [bump, interval]
  split_ifs with h1 h2 h2 <;> try omega
  refine absurd ⟨1, by omega, hn, ?_⟩ h2
  rw [mem_square_iff]
  rcases h1 with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem IsStrip.bump_bigon (h : IsStrip hc o P L k N) {d : Fin m × ZMod 4}
    (hd : faceNext edge (faceNext edge d) = d) : bump hc o k d = 0 :=
  le_antisymm ((bump_le_interval le_rfl d).trans_eq (h.interval_bigon h.one_le hd))
    (bump_nonneg d)

theorem IsStrip.bump_of_mem (h : IsStrip hc o P L k N) {d : Fin m × ZMod 4} (hd : d ∈ P) :
    bump hc o k d = 0 := by
  refine le_antisymm ((bump_le_interval le_rfl d).trans_eq (if_neg ?_)) (bump_nonneg d)
  rintro ⟨i, h1, h2, hmem⟩
  exact h.off i (by omega) (h2.trans h.one_le) d hmem hd

/-- The half square is constant on regions away from the boundary arcs. -/
theorem IsStrip.bump_faceNext (h : IsStrip hc o P L k N) {d : Fin m × ZMod 4}
    (h1 : d ≠ corner hc o 1 2) (h2 : d ≠ corner hc o k 0) :
    bump hc o k (faceNext edge d) = bump hc o k d := by
  have e1 := faceNext_corner_two hc o 0
  have e2 := (h.faceNext_rung (Nat.zero_le N)).1
  rw [Nat.add_zero] at e2
  have hinj := faceNext_injective hc.edge_edge
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro (e | e)
    · exact absurd (hinj (e.trans e1.symm)) h1
    · exact Or.inl (hinj (e.trans e2.symm))
  · rintro (rfl | rfl)
    · exact Or.inr e2
    · exact absurd rfl h2

/-- The boundary of the half square. -/
theorem IsStrip.alternation_bump (h : IsStrip hc o P L k N) {n : ℕ} (hn : n < L) :
    alternation (bump hc o k) (pt hc o n) = unit 0 n - unit k n := by
  have := h.lt_left
  have := h.one_le
  obtain ⟨e0, e1, e2, e3⟩ := h.bump_values hn
  simp only [h.alternation_pt, e0, e1, e2, e3, unit]
  split_ifs <;> omega

theorem IsStrip.cornerSum_bump (h : IsStrip hc o P L k N) {n : ℕ} (hn : n < L) :
    cornerSum (bump hc o k) (pt hc o n) = unit 0 n + unit k n := by
  have := h.lt_left
  have := h.one_le
  obtain ⟨e0, e1, e2, e3⟩ := h.bump_values hn
  simp only [h.cornerSum_pt_corners, e0, e1, e2, e3, unit]
  split_ifs <;> omega

/-- The boundary of an interval of squares. -/
theorem IsStrip.alternation_interval (h : IsStrip hc o P L k N) {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi ≤ N) {n : ℕ} (hn : n < L) :
    alternation (interval hc o k lo hi) (pt hc o n) = endsDefect k lo hi n := by
  have hface := h.interval_faceNext (lo := lo) hhi
  rw [← h.interval_defect hlo hhi hn, h.alternation_pt, jump, jump, apply_corner_zero hface,
    apply_corner_three hface]

/-! ### The values of a flat function -/

variable {D : Fin m × ZMod 4 → ℤ}

/-- The two values in the first square and their neighbours. -/
theorem IsStrip.flat_corners (h : IsStrip hc o P L k N)
    (hD : IsFlat edge (outsideArc hc o k) P D) :
    (D (corner hc o k 0) = D (corner hc o 0 3) ∧ D (corner hc o k 3) = D (corner hc o 0 3) ∧
      D (corner hc o (k + 1) 2) = D (corner hc o 0 3)) ∧
    D (corner hc o 1 2) = D (corner hc o (k + 1) 1) ∧
      D (corner hc o 1 1) = D (corner hc o (k + 1) 1) ∧
      D (corner hc o 0 0) = D (corner hc o (k + 1) 1) := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  have hcol := endColour_corner hc o h.colour
  have e0 : D (corner hc o k 0) = D (corner hc o 0 3) := by
    have e := (h.faceNext_rung (Nat.zero_le N)).1
    rw [Nat.add_zero] at e
    rw [← hD.upper _ (show endColour (corner hc o 0 3) = true by rw [hcol]; rfl), e]
  have e1 : D (corner hc o k 3) = D (corner hc o 0 3) := by
    have hk : pt hc o k ∉ outsideArc hc o k := fun hm => hm k (by omega) le_rfl rfl
    have e := hD.flat (corner hc o k 3) (by rw [hcol]; rfl) hk
    rw [rotate_corner, show (3 : ZMod 4) + 1 = 0 from rfl] at e
    rw [← e, e0]
  have e2 : D (corner hc o (k + 1) 2) = D (corner hc o 0 3) := by
    rw [← e1, ← faceNext_corner_two hc o k,
      hD.kept _ (show endColour (corner hc o (k + 1) 2) = false by rw [hcol]; rfl)
        ((h.mem_outsideArc (show k + 1 < L by omega)).2 (Or.inr (by omega)))]
  have f0 : D (corner hc o 1 2) = D (corner hc o (k + 1) 1) := by
    rw [← hD.upper _ (show endColour (corner hc o (k + 1) 1) = true by rw [hcol]; rfl),
      (h.faceNext_rung h.one_le).2]
  have f1 : D (corner hc o 1 1) = D (corner hc o (k + 1) 1) := by
    have h1 : pt hc o 1 ∉ outsideArc hc o k := fun hm => hm 1 le_rfl (by omega) rfl
    have e := hD.flat (corner hc o 1 1) (by rw [hcol]; rfl) h1
    rw [rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl] at e
    rw [← e, f0]
  refine ⟨⟨e0, e1, e2⟩, f0, f1, ?_⟩
  rw [← f1, ← faceNext_corner_zero hc o 0,
    hD.kept _ (show endColour (corner hc o 0 0) = false by rw [hcol]; rfl)
      ((h.mem_outsideArc (show 0 < L by omega)).2 (Or.inl rfl))]

/-- Along the kept arc the values pass from a crossing to the next. -/
theorem IsStrip.flat_next (h : IsStrip hc o P L k N) (hD : IsFlat edge (outsideArc hc o k) P D)
    {n : ℕ} (hn : k < n) (hnL : n < L) :
    D (corner hc o n 0) = D (corner hc o (n + 1) 1) ∧
      D (corner hc o n 3) = D (corner hc o (n + 1) 2) := by
  have hcol := endColour_corner hc o h.colour
  constructor
  · rw [← faceNext_corner_zero hc o n,
      hD.kept _ (show endColour (corner hc o n 0) = false by rw [hcol]; rfl)
        ((h.mem_outsideArc hnL).2 (Or.inr hn))]
  · rw [← faceNext_corner_two hc o n,
      hD.kept (corner hc o (n + 1) 2) (by rw [hcol]; rfl) (show pt hc o (n + 1) ∈ _ by
        rcases (show n + 1 < L ∨ n + 1 = L by omega) with hlt | heq
        · exact (h.mem_outsideArc hlt).2 (Or.inr (by omega))
        · rw [h.pt_mod, heq, Nat.mod_self]
          exact (h.mem_outsideArc h.pos_pos).2 (Or.inl rfl))]

variable {x y : Finset (Fin m)} {a b : ℕ}

/-- The jump at the start. -/
theorem IsStrip.flat_jump_start (h : IsStrip hc o P L k N)
    (hD : IsFlat edge (outsideArc hc o k) P D)
    (heq : ∀ p, alternation D p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0))
    (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) :
    jump hc o D 0 = D (corner hc o (k + 1) 1) - D (corner hc o 0 3) +
      (if b = 0 then 1 else 0) - (if a = 0 then 1 else 0) := by
  have e := heq (pt hc o 0)
  rw [h.alternation_pt, (h.flat_corners hD).2.2.2] at e
  simp only [ha.2 0 h.pos_pos, hb.2 0 h.pos_pos, eq_comm (a := (0 : ℕ))] at e
  rw [jump]
  linarith

/-- **The jumps of a flat function along the second arc.** -/
theorem IsStrip.flat_jump (h : IsStrip hc o P L k N)
    (hD : IsFlat edge (outsideArc hc o k) P D)
    (heq : ∀ p, alternation D p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0))
    (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) {i : ℕ} (h1 : k + 1 ≤ i) (hi : i ≤ L) :
    jump hc o D i = D (corner hc o (k + 1) 1) - D (corner hc o 0 3) +
      (if k < a ∧ a < i then 1 else 0) - (if k < b ∧ b < i then 1 else 0) := by
  induction i, h1 using Nat.le_induction with
  | base =>
    rw [jump, (h.flat_corners hD).1.2.2]
    split_ifs <;> omega
  | succ i h1 ih =>
    have e := heq (pt hc o i)
    obtain ⟨e0, e3⟩ := h.flat_next hD (show k < i by omega) (show i < L by omega)
    rw [h.alternation_pt, e0, e3] at e
    simp only [ha.2 i (by omega), hb.2 i (by omega)] at e
    have := ih (by omega)
    simp only [jump] at this ⊢
    split_ifs at e this ⊢ <;> omega

end FloerAnalysis.Gadget
