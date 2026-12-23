/-
The embedded rectangle at a corner of a positive domain made of squares.
-/
import Canon.Lemmas.FloerAnalysis.NICE.DartMap
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases

/-!
# The rectangle at a corner of a positive domain of squares

Let `D` be a non-negative domain that uses only squares and all of whose marked vertices have one
quadrant with coefficient one and three with coefficient zero.  From a marked quadrant the squares
develop to a rectangle with four marked corners; it is embedded, and subtracting it from `D`
leaves a non-negative domain that vanishes at those four vertices.  This is the step of Sarkar
and Wang's case analysis that turns a domain of index one into an embedded square, done on
coefficients alone.

## Main statements

* `FloerAnalysis.DartMap.exists_rectangle`: the rectangle at a marked quadrant.
* `FloerAnalysis.DartMap.Rectangle.balanced_indicator`: a rectangle is balanced off its corners.
* `FloerAnalysis.DartMap.eq_zero_of_balanced`: a domain balanced at every vertex that vanishes at
  a vertex of every circle is zero.
-/

namespace FloerAnalysis

namespace DartMap

variable {H : Type*} {M : DartMap H}

/-- A marked vertex is a vertex with exactly one non-zero quadrant, so two positive quadrants
exclude it: the data of a positive domain of squares with marked corners. -/
structure IsSquareDomain (M : DartMap H) (C : H → Prop) (D : H → ℤ) : Prop where
  /-- The domain is constant on regions. -/
  faceConstant : M.IsFaceConstant D
  /-- The domain is non-negative. -/
  nonneg : ∀ h, 0 ≤ D h
  /-- The regions met by the domain are squares. -/
  square : ∀ h, 0 < D h → M.IsSquareAt h
  /-- The marking is a property of vertices. -/
  mark_rot : ∀ h, C (M.rot h) ↔ C h
  /-- Off the marked vertices the domain has no corner. -/
  balanced : ∀ h, ¬ C h → M.Balanced D h
  /-- At a marked vertex one quadrant has coefficient one and the others zero. -/
  tip : ∀ h, C h → M.IsTip D h ∨ M.IsTip D (M.rot h) ∨ M.IsTip D (M.rot (M.rot h)) ∨
    M.IsTip D (M.rot (M.rot (M.rot h)))

namespace IsSquareDomain

variable {C : H → Prop} {D : H → ℤ}

theorem mark_rot_rot (hS : IsSquareDomain M C D) (h : H) : C (M.rot (M.rot h)) ↔ C h :=
  (hS.mark_rot _).trans (hS.mark_rot _)

theorem mark_rot_rot_rot (hS : IsSquareDomain M C D) (h : H) :
    C (M.rot (M.rot (M.rot h))) ↔ C h :=
  (hS.mark_rot _).trans (hS.mark_rot_rot _)

/-- The four coefficients at a marked vertex add up to one. -/
theorem sum_eq_one (hS : IsSquareDomain M C D) {h : H} (hc : C h) :
    D h + D (M.rot h) + D (M.rot (M.rot h)) + D (M.rot (M.rot (M.rot h))) = 1 := by
  rcases hS.tip h hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ |
    ⟨a, b, c, d⟩ <;>
    (try simp only [M.rot_four] at b c d) <;> omega

end IsSquareDomain

variable (M) in
/-- A rectangle of squares developed from `h`: its vertices `pos h j s`, `j ≤ L`, `s ≤ n`, are
vertices of different crossings, its squares are squares and going east matches going north. -/
structure Rectangle (h : H) (L n : ℕ) : Prop where
  /-- The rectangle has a square. -/
  width_pos : 0 < L
  /-- The rectangle has a square. -/
  height_pos : 0 < n
  /-- Its squares are squares. -/
  square : ∀ j < L, ∀ s < n, M.IsSquareAt (M.pos h j s)
  /-- Going east and going north commute inside. -/
  east_pos : ∀ j < L, ∀ s ≤ n, M.east (M.pos h j s) = M.pos h (j + 1) s
  /-- Its vertices are different. -/
  injective : ∀ i j s t, i ≤ L → j ≤ L → s ≤ n → t ≤ n →
    M.pos h i s = M.pos h j t → i = j ∧ s = t
  /-- No two of its vertices agree after a half turn. -/
  pos_ne_rot_rot : ∀ i j s t, i ≤ L → j ≤ L → s ≤ n → t ≤ n →
    M.pos h i s ≠ M.rot (M.rot (M.pos h j t))

open Classical in
/-- The corners covered by a rectangle, as a function with values `0` and `1`. -/
noncomputable def indicator (M : DartMap H) (h : H) (L n : ℕ) (k : H) : ℤ :=
  if ∃ j < L, ∃ s < n, k = M.pos h j s ∨ k = M.rot (M.pos h (j + 1) s) ∨
      k = M.rot (M.rot (M.pos h (j + 1) (s + 1))) ∨
      k = M.rot (M.rot (M.rot (M.pos h j (s + 1)))) then 1 else 0

/-- The rectangle at a marked quadrant of a positive domain of squares.  It is embedded, its
corners are the marked vertices on it with their one non-zero quadrant inside, and the domain
is at least one on it. -/
theorem exists_rectangle [Finite H] {C : H → Prop} {D : H → ℤ} (hS : IsSquareDomain M C D)
    {h : H} (hc : C h) (ht : M.IsTip D h) :
    ∃ L n, Rectangle M h L n ∧
      (∀ k, M.indicator h L n k ≤ D k) ∧
      (C (M.pos h L 0) ∧ M.IsTip D (M.rot (M.pos h L 0))) ∧
      (C (M.pos h L n) ∧ M.IsTip D (M.rot (M.rot (M.pos h L n)))) ∧
      (C (M.pos h 0 n) ∧ M.IsTip D (M.rot (M.rot (M.rot (M.pos h 0 n))))) := by
  classical
  have hD := hS.faceConstant
  have hsq := hS.square
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have no_mark : ∀ v, ∀ a b : ℤ, 0 < a → 0 < b →
      a + b ≤ D v + D (M.rot v) + D (M.rot (M.rot v)) + D (M.rot (M.rot (M.rot v))) →
        ¬ C v := by
    intro v a b ha hb hle hv
    rw [hS.sum_eq_one hv] at hle
    omega
  have hL : ∃ L, 0 < L ∧ C (M.pos h L 0) := by
    refine ⟨orderOf M.east, orderOf_pos _, ?_⟩
    have : M.pos h (orderOf M.east) 0 = h := by
      show M.east^[orderOf M.east] h = h
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    rwa [this]
  have hN : ∃ n, 0 < n ∧ C (M.pos h 0 n) := by
    refine ⟨orderOf M.north, orderOf_pos _, ?_⟩
    have : M.pos h 0 (orderOf M.north) = h := by
      show M.north^[orderOf M.north] h = h
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    rwa [this]
  obtain ⟨L, ⟨hL0, hLc⟩, hLmin⟩ : ∃ L, (0 < L ∧ C (M.pos h L 0)) ∧
      ∀ j < L, ¬ (0 < j ∧ C (M.pos h j 0)) :=
    ⟨Nat.find hL, Nat.find_spec hL, fun j hj => Nat.find_min hL hj⟩
  obtain ⟨n, ⟨hn0, hnc⟩, hnmin⟩ : ∃ n, (0 < n ∧ C (M.pos h 0 n)) ∧
      ∀ s < n, ¬ (0 < s ∧ C (M.pos h 0 s)) :=
    ⟨Nat.find hN, Nat.find_spec hN, fun j hj => Nat.find_min hN hj⟩
  -- the bottom row and the left column
  have hbot : ∀ j < L, D (M.pos h j 0) = 1 + D (M.rot (M.rot (M.rot (M.pos h j 0)))) := by
    intro j
    induction j with
    | zero => intro _; rw [pos_zero, h1, h4]; rfl
    | succ j ih =>
      intro hj
      have hb : M.Balanced D (M.pos h (j + 1) 0) :=
        hS.balanced _ fun hc' => hLmin _ hj ⟨j.succ_pos, hc'⟩
      rw [Balanced, pos_succ_left, apply_rot_east hD, apply_rot_rot_east hD] at hb
      rw [pos_succ_left]
      have := ih (Nat.lt_of_succ_lt hj)
      omega
  have hleft : ∀ s < n, D (M.pos h 0 s) = 1 + D (M.rot (M.pos h 0 s)) := by
    intro s
    induction s with
    | zero => intro _; rw [pos_zero, h1, h2]; rfl
    | succ s ih =>
      intro hs
      have hb : M.Balanced D (M.pos h 0 (s + 1)) :=
        hS.balanced _ fun hc' => hnmin _ hs ⟨s.succ_pos, hc'⟩
      rw [Balanced, apply_rot_rot_rot_pos hD, pos_succ_right, apply_rot_rot_north hD] at hb
      rw [pos_succ_right]
      have := ih (Nat.lt_of_succ_lt hs)
      omega
  have hbot0 : ∀ j < L, 1 ≤ D (M.pos h j 0) := fun j hj => by
    rw [hbot j hj]; linarith [hS.nonneg (M.rot (M.rot (M.rot (M.pos h j 0))))]
  have hleft0 : ∀ s < n, 1 ≤ D (M.pos h 0 s) := fun s hs => by
    rw [hleft s hs]; linarith [hS.nonneg (M.rot (M.pos h 0 s))]
  -- the coefficients on the developed rectangle are additive
  have hform : ∀ s < n, ∀ j < L,
      D (M.pos h j s) = D (M.pos h j 0) + D (M.pos h 0 s) - 1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    intro hs
    have hp : M.PosOn D h L s := fun j hj t ht => by
      rw [ih t ht (ht.trans hs) j hj]
      linarith [hbot0 j hj, hleft0 t (ht.trans hs)]
    intro j
    induction j with
    | zero => intro _; simp [h1]
    | succ j ihj =>
      intro hj
      rcases s with - | s
      · simp [h1]
      · have hj' : j < L := Nat.lt_of_succ_lt hj
        have e1 := apply_rot_pos hD hsq hp hj' (le_refl (s + 1))
        have e2 := apply_rot_rot_pos hD hsq hp hj' (Nat.le_succ s)
        have e3 := apply_rot_rot_rot_pos hD h (j + 1) s
        have p1 : 0 < D (M.pos h (j + 1) s) := hp _ hj _ s.lt_succ_self
        have f1 := ihj hj'
        have p2 : 0 < D (M.pos h j (s + 1)) := by
          rw [f1]; linarith [hbot0 j hj', hleft0 _ hs]
        have hb : M.Balanced D (M.pos h (j + 1) (s + 1)) := by
          refine hS.balanced _ (no_mark _ _ _ p2 p1 ?_)
          rw [e1, e2, e3]
          linarith [hS.nonneg (M.pos h (j + 1) (s + 1)), hS.nonneg (M.pos h j s)]
        rw [Balanced, e1, e2, e3] at hb
        have f2 := ih s s.lt_succ_self (Nat.lt_of_succ_lt hs) (j + 1) hj
        have f3 := ih s s.lt_succ_self (Nat.lt_of_succ_lt hs) j hj'
        omega
  have hp : M.PosOn D h L n := fun j hj s hs => by
    rw [hform s hs j hj]; linarith [hbot0 j hj, hleft0 s hs]
  -- the four sides carry no further marked vertex
  have hright : ∀ s, 0 < s → s < n → ¬ C (M.pos h L s) := by
    intro s hs0 hs
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    refine no_mark _ _ _ (hp L' (by omega) (s' + 1) hs) (hp L' (by omega) s' (by omega)) ?_
    rw [apply_rot_pos hD hsq hp (by omega : L' < L' + 1) hs.le,
      apply_rot_rot_pos hD hsq hp (by omega : L' < L' + 1) (by omega : s' ≤ n)]
    linarith [hS.nonneg (M.pos h (L' + 1) (s' + 1)),
      hS.nonneg (M.rot (M.rot (M.rot (M.pos h (L' + 1) (s' + 1)))))]
  have htop : ∀ j, 0 < j → j < L → ¬ C (M.pos h j n) := by
    intro j hj0 hj
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    refine no_mark _ _ _ (hp (j' + 1) hj n' (by omega)) (hp j' (by omega) n' (by omega)) ?_
    rw [apply_rot_rot_rot_pos hD,
      apply_rot_rot_pos hD hsq hp (by omega : j' < L) (by omega : n' ≤ n' + 1)]
    linarith [hS.nonneg (M.pos h (j' + 1) (n' + 1)),
      hS.nonneg (M.rot (M.pos h (j' + 1) (n' + 1)))]
  -- the tips at the bottom right and top left corners
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsumL := hS.sum_eq_one hLc
  have hsumN := hS.sum_eq_one hnc
  have eL1 : D (M.rot (M.pos h (L' + 1) 0)) = D (M.pos h L' 0) := by
    rw [pos_succ_left, apply_rot_east hD]
  have eL2 : D (M.rot (M.rot (M.pos h (L' + 1) 0))) =
      D (M.rot (M.rot (M.rot (M.pos h L' 0)))) := by
    rw [pos_succ_left, apply_rot_rot_east hD]
  have eN1 : D (M.rot (M.rot (M.rot (M.pos h 0 (n' + 1))))) = D (M.pos h 0 n') :=
    apply_rot_rot_rot_pos hD h 0 n'
  have eN2 : D (M.rot (M.rot (M.pos h 0 (n' + 1)))) = D (M.rot (M.pos h 0 n')) := by
    rw [pos_succ_right, apply_rot_rot_north hD]
  have bL := hbot L' (by omega)
  have bN := hleft n' (by omega)
  have tipL : M.IsTip D (M.rot (M.pos h (L' + 1) 0)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;>
      linarith [hS.nonneg (M.pos h (L' + 1) 0),
        hS.nonneg (M.rot (M.rot (M.rot (M.pos h (L' + 1) 0)))),
        hS.nonneg (M.rot (M.rot (M.rot (M.pos h L' 0))))]
  have tipN : M.IsTip D (M.rot (M.rot (M.rot (M.pos h 0 (n' + 1))))) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [M.rot_four]) <;>
      linarith [hS.nonneg (M.pos h 0 (n' + 1)),
        hS.nonneg (M.rot (M.pos h 0 (n' + 1))),
        hS.nonneg (M.rot (M.pos h 0 n'))]
  -- the right side repeats the left side, so the top right corner is marked
  have hc_side : ∀ s, s ≤ n' →
      D (M.pos h (L' + 1) s) = D (M.pos h 0 s) - 1 := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [pos_zero, h1]
      have := tipL.2.2.2
      rw [M.rot_four] at this
      omega
    | succ s ih =>
      intro hs
      have hb := hS.balanced _ (hright (s + 1) s.succ_pos (by omega))
      rw [Balanced, apply_rot_pos hD hsq hp (by omega : L' < L' + 1) (by omega : s + 1 ≤ n' + 1),
        apply_rot_rot_pos hD hsq hp (by omega : L' < L' + 1) (by omega : s ≤ n' + 1),
        apply_rot_rot_rot_pos hD] at hb
      have f1 := hform (s + 1) (by omega) L' (by omega)
      have f2 := hform s (by omega) L' (by omega)
      have f3 := ih (by omega)
      omega
  have ht_side : ∀ j, j ≤ L' →
      D (M.pos h j (n' + 1)) = D (M.pos h j 0) - 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pos_zero, h1]
      have := tipN.2.1
      rw [M.rot_four] at this
      omega
    | succ j ih =>
      intro hj
      have hb := hS.balanced _ (htop (j + 1) j.succ_pos (by omega))
      rw [Balanced, apply_rot_pos hD hsq hp (by omega : j < L' + 1) (le_refl (n' + 1)),
        apply_rot_rot_pos hD hsq hp (by omega : j < L' + 1) (by omega : n' ≤ n' + 1),
        apply_rot_rot_rot_pos hD] at hb
      have f1 := hform n' (by omega) (j + 1) (by omega)
      have f2 := hform n' (by omega) j (by omega)
      have f3 := ih (by omega)
      omega
  have q1 : D (M.rot (M.pos h (L' + 1) (n' + 1))) = 0 := by
    rw [apply_rot_pos hD hsq hp (by omega : L' < L' + 1) le_rfl, ht_side L' le_rfl]
    linarith [bL, tipL.2.1, eL2]
  have q2 : D (M.rot (M.rot (M.pos h (L' + 1) (n' + 1)))) = 1 := by
    rw [apply_rot_rot_pos hD hsq hp (by omega : L' < L' + 1) (by omega : n' ≤ n' + 1),
      hform n' (by omega) L' (by omega)]
    linarith [bL, tipL.2.1, eL2, bN, eN2, tipN.1, eN1]
  have q3 : D (M.rot (M.rot (M.rot (M.pos h (L' + 1) (n' + 1))))) = 0 := by
    rw [apply_rot_rot_rot_pos hD, hc_side n' le_rfl]
    linarith [bN, tipN.1, eN1]
  have hTc : C (M.pos h (L' + 1) (n' + 1)) := by
    by_contra hTc
    have hb := hS.balanced _ hTc
    rw [Balanced, q1, q2, q3] at hb
    linarith [hS.nonneg (M.pos h (L' + 1) (n' + 1))]
  have q0 : D (M.pos h (L' + 1) (n' + 1)) = 0 := by linarith [hS.sum_eq_one hTc]
  have tipT : M.IsTip D (M.rot (M.rot (M.pos h (L' + 1) (n' + 1)))) :=
    ⟨q2, q3, by rw [M.rot_four, q0], by rw [M.rot_four, q1]⟩
  -- the rectangle is embedded
  have hinj_origin : ∀ j t, j ≤ L' + 1 → t ≤ n' + 1 → M.pos h j t = h →
      j = 0 ∧ t = 0 := by
    intro j t hj ht e
    have hct : C (M.pos h j t) := by rw [e]; exact hc
    by_contra hne
    by_cases hjL : j = L' + 1
    · subst hjL
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have := tipL.1; rw [e, h2] at this; omega
      rcases lt_or_eq_of_le ht with ht' | rfl
      · exact hright t ht0 ht' hct
      · rw [e, h3] at q2; omega
    by_cases htn : t = n' + 1
    · subst htn
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have := tipN.1; rw [e, h4] at this; omega
      · exact htop j hj0 (by omega) hct
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact hLmin j (by omega) ⟨by omega, hct⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hnmin t (by omega) ⟨by omega, hct⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have e1 := apply_rot_pos hD hsq hp (by omega : j < L' + 1) (by omega : t ≤ n' + 1)
    rw [e, h2] at e1
    linarith [hp j (by omega) t (by omega)]
  have hinj_top : ∀ j t, j ≤ L' + 1 → t ≤ n' + 1 →
      M.pos h 0 (n' + 1) = M.pos h j t → j = 0 ∧ t = n' + 1 := by
    intro j t hj ht e
    have hct : C (M.pos h j t) := by rw [← e]; exact hnc
    by_contra hne
    have hN1 : D (M.rot (M.pos h 0 (n' + 1))) = 0 := by
      have := tipN.2.2.1; rwa [M.rot_four] at this
    have hN2 : D (M.rot (M.rot (M.pos h 0 (n' + 1)))) = 0 := by
      have := tipN.2.2.2; rwa [M.rot_four] at this
    by_cases hjL : j = L' + 1
    · subst hjL
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · have := tipL.1; rw [← e, hN1] at this; omega
      rcases lt_or_eq_of_le ht with ht' | rfl
      · exact hright t ht0 ht' hct
      · rw [← e, hN2] at q2; omega
    by_cases htn : t = n' + 1
    · subst htn
      exact htop j (by omega) (by omega) hct
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have := tipN.1; rw [e, pos_zero, h4] at this; omega
      · exact hLmin j (by omega) ⟨by omega, hct⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hnmin t (by omega) ⟨by omega, hct⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have e1 := apply_rot_pos hD hsq hp (by omega : j < L' + 1) (by omega : t ≤ n' + 1)
    rw [← e, hN1] at e1
    linarith [hp j (by omega) t (by omega)]
  have shiftS : ∀ k i j s t, s + k ≤ n' + 1 → t + k ≤ n' + 1 →
      M.pos h i s = M.pos h j t → M.pos h i (s + k) = M.pos h j (t + k) := by
    intro k
    induction k with
    | zero => intros; assumption
    | succ k ih =>
      intro i j s t hs ht e
      rw [← add_assoc, ← add_assoc, pos_succ_right, pos_succ_right,
        ih i j s t (by omega) (by omega) e]
  have backS : ∀ k i j s t,
      M.pos h i (s + k) = M.pos h j (t + k) → M.pos h i s = M.pos h j t := by
    intro k
    induction k with
    | zero => intros; assumption
    | succ k ih =>
      intro i j s t e
      rw [← add_assoc, ← add_assoc, pos_succ_right, pos_succ_right] at e
      exact ih i j s t (M.north.injective e)
  have backJ : ∀ k i j s t, i + k ≤ L' + 1 → j + k ≤ L' + 1 → s ≤ n' + 1 →
      t ≤ n' + 1 →
      M.pos h (i + k) s = M.pos h (j + k) t → M.pos h i s = M.pos h j t := by
    intro k
    induction k with
    | zero => intros; assumption
    | succ k ih =>
      intro i j s t hi hj hs ht e
      rw [← add_assoc, ← add_assoc, ← east_pos hsq hp (by omega) hs,
        ← east_pos hsq hp (by omega) ht] at e
      exact ih i j s t (by omega) (by omega) hs ht (M.east.injective e)
  have hinj : ∀ i j s t, i ≤ L' + 1 → j ≤ L' + 1 → s ≤ n' + 1 → t ≤ n' + 1 →
      M.pos h i s = M.pos h j t → i = j ∧ s = t := by
    intro i j s t hi hj hs ht e
    wlog hij : i ≤ j generalizing i j s t
    · obtain ⟨a, b⟩ := this j i t s hj hi ht hs e.symm (by omega)
      exact ⟨a.symm, b.symm⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + i := ⟨j - i, by omega⟩
    have e0 : M.pos h 0 s = M.pos h k t :=
      backJ i 0 k s t (by omega) (by omega) hs ht (by simpa using e)
    rcases le_total s t with hst | hts
    · obtain ⟨l, rfl⟩ : ∃ l, t = l + s := ⟨t - s, by omega⟩
      have e1 : M.pos h 0 0 = M.pos h k l := backS s 0 k 0 l (by simpa using e0)
      obtain ⟨rfl, rfl⟩ := hinj_origin k l (by omega) (by omega) e1.symm
      simp
    · obtain ⟨l, hl⟩ : ∃ l, s + l = n' + 1 := ⟨n' + 1 - s, by omega⟩
      have e1 := shiftS l 0 k s t (by omega) (by omega) e0
      rw [hl] at e1
      obtain ⟨rfl, h'⟩ := hinj_top k (t + l) (by omega) (by omega) e1
      omega
  have hrect : Rectangle M h (L' + 1) (n' + 1) :=
    ⟨hL0, hn0, fun j hj s hs => hsq _ (hp j hj s hs), fun j hj s hs => east_pos hsq hp hj hs,
      hinj, fun i j s t hi hj hs ht => pos_ne_rot_rot_pos hsq hp hi hs hj ht⟩
  refine ⟨L' + 1, n' + 1, hrect, fun k => ?_, ⟨hLc, tipL⟩, ⟨hTc, tipT⟩, ⟨hnc, tipN⟩⟩
  rw [indicator]
  split_ifs with hk
  · obtain ⟨j, hj, s, hs, rfl | rfl | rfl | rfl⟩ := hk
    · exact hp j hj s hs
    · rw [apply_rot_pos hD hsq hp hj hs.le]; exact hp j hj s hs
    · rw [apply_rot_rot_pos hD hsq hp hj hs.le]; exact hp j hj s hs
    · rw [apply_rot_rot_rot_pos hD]; exact hp j hj s hs
  · exact hS.nonneg k

namespace Rectangle

variable {h : H} {L n : ℕ}

/-- The corners of one square of a rectangle follow each other around its region. -/
theorem next_indicator (hR : Rectangle M h L n) (k : H) :
    M.indicator h L n (M.next k) = M.indicator h L n k := by
  have hstep : ∀ j < L, ∀ s < n,
      M.next (M.pos h j s) = M.rot (M.pos h (j + 1) s) ∧
      M.next (M.rot (M.pos h (j + 1) s)) = M.rot (M.rot (M.pos h (j + 1) (s + 1))) ∧
      M.next (M.rot (M.rot (M.pos h (j + 1) (s + 1)))) =
        M.rot (M.rot (M.rot (M.pos h j (s + 1)))) ∧
      M.next (M.rot (M.rot (M.rot (M.pos h j (s + 1))))) = M.pos h j s := by
    intro j hj s hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [next_eq_rot_east, hR.east_pos j hj s hs.le]
    · simp only [pos_succ_right, next_apply, north_apply]
    · rw [← hR.east_pos j hj (s + 1) hs]
      simp only [next_apply, east_apply, M.rot_four, M.flip_flip]
    · simp only [pos_succ_right, next_apply, north_apply, M.rot_four, M.flip_flip]
  simp only [indicator]
  congr 1
  simp only [eq_iff_iff]
  refine exists_congr fun j => and_congr_right fun hj =>
    exists_congr fun s => and_congr_right fun hs => ?_
  obtain ⟨a, b, c, d⟩ := hstep j hj s hs
  constructor
  · rintro (e | e | e | e)
    · exact Or.inr (Or.inr (Or.inr (M.next.injective (e.trans d.symm))))
    · exact Or.inl (M.next.injective (e.trans a.symm))
    · exact Or.inr (Or.inl (M.next.injective (e.trans b.symm)))
    · exact Or.inr (Or.inr (Or.inl (M.next.injective (e.trans c.symm))))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl b))
    · exact Or.inr (Or.inr (Or.inr c))
    · exact Or.inl d

/-- At the vertices of a rectangle the covered quadrants are the evident ones. -/
theorem indicator_pos (hR : Rectangle M h L n) {a b : ℕ} (ha : a ≤ L) (hb : b ≤ n) :
    M.indicator h L n (M.pos h a b) = (if a < L ∧ b < n then 1 else 0) ∧
    M.indicator h L n (M.rot (M.pos h a b)) = (if 0 < a ∧ b < n then 1 else 0) ∧
    M.indicator h L n (M.rot (M.rot (M.pos h a b))) = (if 0 < a ∧ 0 < b then 1 else 0) ∧
    M.indicator h L n (M.rot (M.rot (M.rot (M.pos h a b)))) =
      (if a < L ∧ 0 < b then 1 else 0) := by
  have noOdd : ∀ i s : ℕ, M.rot (M.pos h a b) ≠ M.pos h i s := fun i s e => by
    have := congrArg M.colour e
    simp [colour_rot, colour_pos] at this
  have noOdd' : ∀ i s : ℕ, M.pos h a b ≠ M.rot (M.pos h i s) := fun i s e => by
    have := congrArg M.colour e
    simp [colour_rot, colour_pos] at this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [indicator] <;> congr 1 <;> simp only [eq_iff_iff] <;>
    constructor
  · rintro ⟨j, hj, s, hs, e | e | e | e⟩
    · obtain ⟨rfl, rfl⟩ := hR.injective a j b s ha (by omega) hb (by omega) e
      exact ⟨hj, hs⟩
    · exact absurd e (noOdd' _ _)
    · exact absurd e (hR.pos_ne_rot_rot _ _ _ _ ha (by omega) hb (by omega))
    · exact absurd (by rw [e, M.rot_four]) (noOdd j (s + 1))
  · rintro ⟨hj, hs⟩
    exact ⟨a, hj, b, hs, Or.inl rfl⟩
  · rintro ⟨j, hj, s, hs, e | e | e | e⟩
    · exact absurd e (noOdd _ _)
    · obtain ⟨rfl, rfl⟩ := hR.injective a (j + 1) b s ha (by omega) hb (by omega)
        (M.rot.injective e)
      exact ⟨j.succ_pos, hs⟩
    · exact absurd (M.rot.injective e) (noOdd' _ _)
    · exact absurd (M.rot.injective e) (hR.pos_ne_rot_rot _ _ _ _ ha (by omega) hb (by omega))
  · rintro ⟨hj, hs⟩
    exact ⟨a - 1, by omega, b, hs, Or.inr (Or.inl (by rw [Nat.sub_add_cancel hj]))⟩
  · rintro ⟨j, hj, s, hs, e | e | e | e⟩
    · exact absurd e.symm (hR.pos_ne_rot_rot _ _ _ _ (by omega) ha (by omega) hb)
    · exact absurd (M.rot.injective e) (noOdd _ _)
    · obtain ⟨rfl, rfl⟩ := hR.injective a (j + 1) b (s + 1) ha (by omega) hb (by omega)
        (M.rot.injective (M.rot.injective e))
      exact ⟨j.succ_pos, s.succ_pos⟩
    · exact absurd (M.rot.injective (M.rot.injective e)) (noOdd' _ _)
  · rintro ⟨hj, hs⟩
    exact ⟨a - 1, by omega, b - 1, by omega, Or.inr (Or.inr (Or.inl (by
      rw [Nat.sub_add_cancel hj, Nat.sub_add_cancel hs])))⟩
  · rintro ⟨j, hj, s, hs, e | e | e | e⟩
    · exact absurd (by rw [← e, M.rot_four]) (noOdd' j s)
    · exact absurd (M.rot.injective e).symm
        (hR.pos_ne_rot_rot _ _ _ _ (by omega) ha (by omega) hb)
    · exact absurd (M.rot.injective (M.rot.injective e)) (noOdd _ _)
    · obtain ⟨rfl, rfl⟩ := hR.injective a j b (s + 1) ha (by omega) hb (by omega)
        (M.rot.injective (M.rot.injective (M.rot.injective e)))
      exact ⟨hj, s.succ_pos⟩
  · rintro ⟨hj, hs⟩
    exact ⟨a, hj, b - 1, by omega, Or.inr (Or.inr (Or.inr (by rw [Nat.sub_add_cancel hs])))⟩

/-- A rectangle is balanced at every vertex except its four corners. -/
theorem balanced_indicator (hR : Rectangle M h L n) (k : H)
    (hk : ∀ a b, (a = 0 ∨ a = L) → (b = 0 ∨ b = n) →
      k ≠ M.pos h a b ∧ k ≠ M.rot (M.pos h a b) ∧ k ≠ M.rot (M.rot (M.pos h a b)) ∧
        k ≠ M.rot (M.rot (M.rot (M.pos h a b)))) :
    M.Balanced (M.indicator h L n) k := by
  by_cases hv : ∃ a ≤ L, ∃ b ≤ n, k = M.pos h a b ∨ k = M.rot (M.pos h a b) ∨
      k = M.rot (M.rot (M.pos h a b)) ∨ k = M.rot (M.rot (M.rot (M.pos h a b)))
  · obtain ⟨a, ha, b, hb, hkab⟩ := hv
    have hnc : ¬ ((a = 0 ∨ a = L) ∧ (b = 0 ∨ b = n)) := by
      rintro ⟨h1, h2⟩
      obtain ⟨n0, n1, n2, n3⟩ := hk a b h1 h2
      rcases hkab with e | e | e | e
      exacts [n0 e, n1 e, n2 e, n3 e]
    have key : M.Balanced (M.indicator h L n) (M.pos h a b) := by
      obtain ⟨i0, i1, i2, i3⟩ := hR.indicator_pos ha hb
      rw [Balanced, i0, i1, i2, i3]
      have := hR.width_pos
      have := hR.height_pos
      split_ifs <;> omega
    rcases hkab with rfl | rfl | rfl | rfl <;> simpa only [balanced_rot_iff] using key
  · have hz : ∀ k', (k' = k ∨ k' = M.rot k ∨ k' = M.rot (M.rot k) ∨
        k' = M.rot (M.rot (M.rot k))) → M.indicator h L n k' = 0 := by
      intro k' hk'
      have hrot : ∀ v, k' = v → ∀ q, (q = v ∨ q = M.rot v ∨ q = M.rot (M.rot v) ∨
          q = M.rot (M.rot (M.rot v))) → k = q ∨ k = M.rot q ∨ k = M.rot (M.rot q) ∨
          k = M.rot (M.rot (M.rot q)) := by
        rintro v rfl q (rfl | rfl | rfl | rfl) <;>
          rcases hk' with e | e | e | e <;> simp [e, M.rot_four]
      rw [indicator, if_neg]
      rintro ⟨j, hj, s, hs, e | e | e | e⟩ <;> apply hv
      · exact ⟨j, hj.le, s, hs.le, hrot _ e _ (Or.inl rfl)⟩
      · exact ⟨j + 1, hj, s, hs.le, hrot _ e _ (by simp [M.rot_four])⟩
      · exact ⟨j + 1, hj, s + 1, hs, hrot _ e _ (by simp [M.rot_four])⟩
      · exact ⟨j, hj.le, s + 1, hs, hrot _ e _ (by simp [M.rot_four])⟩
    rw [Balanced, hz k (Or.inl rfl), hz _ (Or.inr (Or.inl rfl)),
      hz _ (Or.inr (Or.inr (Or.inl rfl))), hz _ (Or.inr (Or.inr (Or.inr rfl)))]

end Rectangle

/-- A domain balanced at every vertex is zero once every circle passes through a vertex at which
all four quadrants vanish. -/
theorem eq_zero_of_balanced {D : H → ℤ} (hD : M.IsFaceConstant D) (hb : ∀ h, M.Balanced D h)
    (hz : ∀ h, ∃ m : ℕ, D (M.east^[m] h) = 0 ∧ D (M.rot (M.east^[m] h)) = 0 ∧
      D (M.rot (M.rot (M.east^[m] h))) = 0 ∧ D (M.rot (M.rot (M.rot (M.east^[m] h)))) = 0) :
    D = 0 := by
  have hjump : ∀ h, D (M.east h) - D (M.rot (M.rot (M.rot (M.east h)))) =
      D h - D (M.rot (M.rot (M.rot h))) := fun h => by
    have := hb (M.east h)
    rw [Balanced, apply_rot_east hD, apply_rot_rot_east hD] at this
    omega
  have hjump' : ∀ m h, D (M.east^[m] h) - D (M.rot (M.rot (M.rot (M.east^[m] h)))) =
      D h - D (M.rot (M.rot (M.rot h))) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro h; rw [Function.iterate_succ_apply', hjump, ih]
  have hrot : ∀ h, D (M.rot h) = D h := fun h => by
    obtain ⟨m, a, -, -, b⟩ := hz (M.rot h)
    have := hjump' m (M.rot h)
    rw [a, b, M.rot_four] at this
    omega
  have heast : ∀ m h, D (M.east^[m] h) = D h := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro h; rw [Function.iterate_succ_apply', ← hrot, apply_rot_east hD, ih]
  funext h
  obtain ⟨m, a, -⟩ := hz h
  rw [← heast m h, a]
  rfl

end DartMap

end FloerAnalysis
