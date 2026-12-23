/-
A positive domain of squares cannot have one convex and one concave corner.
-/
import Canon.Lemmas.FloerAnalysis.NICE.DartMap
import Mathlib.GroupTheory.OrderOfElement

/-!
# No domain of squares with one convex and one concave corner

This is the case that Sarkar and Wang exclude by counting branch points.  Here it is excluded on
coefficients: the strip developed from the convex corner repeats itself above the concave one,
hence never ends, although it has to come back to the convex corner.

## Main statement

* `FloerAnalysis.DartMap.not_convex_concave`.
-/

namespace FloerAnalysis

namespace DartMap

variable {H : Type*} {M : DartMap H}

/-- A non-negative domain whose regions are squares and that is balanced away from two vertices
cannot have coefficient sum one at the first, at a quadrant `h`, and coefficient sum three at
every other vertex where it is not balanced, these being one vertex `u` with defect one. -/
theorem not_convex_concave [Finite H] {D : H → ℤ} (hD : M.IsFaceConstant D)
    (hnn : ∀ k, 0 ≤ D k) (hsq : ∀ k, 0 < D k → M.IsSquareAt k) {h u : H} (ht : M.IsTip D h)
    (husum : D u + D (M.rot u) + D (M.rot (M.rot u)) + D (M.rot (M.rot (M.rot u))) = 3)
    (hudef : D u + D (M.rot (M.rot u)) - D (M.rot u) - D (M.rot (M.rot (M.rot u))) = 1 ∨
      D u + D (M.rot (M.rot u)) - D (M.rot u) - D (M.rot (M.rot (M.rot u))) = -1)
    (hbal : ∀ k, (k ≠ h ∧ k ≠ M.rot h ∧ k ≠ M.rot (M.rot h) ∧
      k ≠ M.rot (M.rot (M.rot h))) →
      (k ≠ u ∧ k ≠ M.rot u ∧ k ≠ M.rot (M.rot u) ∧ k ≠ M.rot (M.rot (M.rot u))) →
      M.Balanced D k) : False := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have hub : ¬ M.Balanced D u := by
    intro hb
    rw [Balanced] at hb
    omega
  have hhb : ¬ M.Balanced D h := by
    intro hb
    rw [Balanced, h1, h2, h3, h4] at hb
    omega
  -- a dart of the colour of `h` at an unbalanced vertex is a half turn of `h` or lies at `u`
  have split : ∀ k, ¬ M.Balanced D k → M.colour k = M.colour h →
      (k = h ∨ k = M.rot (M.rot h)) ∨
      (k = u ∨ k = M.rot u ∨ k = M.rot (M.rot u) ∨ k = M.rot (M.rot (M.rot u))) := by
    intro k hk hcol
    by_cases ha : k = h ∨ k = M.rot h ∨ k = M.rot (M.rot h) ∨ k = M.rot (M.rot (M.rot h))
    · rcases ha with e | e | e | e
      · exact Or.inl (Or.inl e)
      · rw [e] at hcol; simp [colour_rot] at hcol
      · exact Or.inl (Or.inr e)
      · rw [e] at hcol; simp [colour_rot] at hcol
    · by_cases hb : k = u ∨ k = M.rot u ∨ k = M.rot (M.rot u) ∨ k = M.rot (M.rot (M.rot u))
      · exact Or.inr hb
      · simp only [not_or] at ha hb
        exact absurd (hbal k ha hb) hk
  have hL : ∃ L, 0 < L ∧ ¬ M.Balanced D (M.pos h L 0) := by
    refine ⟨orderOf M.east, orderOf_pos _, ?_⟩
    have : M.pos h (orderOf M.east) 0 = h := by
      show M.east^[orderOf M.east] h = h
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    rwa [this]
  have hN : ∃ n, 0 < n ∧ ¬ M.Balanced D (M.pos h 0 n) := by
    refine ⟨orderOf M.north, orderOf_pos _, ?_⟩
    have : M.pos h 0 (orderOf M.north) = h := by
      show M.north^[orderOf M.north] h = h
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    rwa [this]
  obtain ⟨L, ⟨hL0, hLc⟩, hLmin⟩ : ∃ L, (0 < L ∧ ¬ M.Balanced D (M.pos h L 0)) ∧
      ∀ j < L, ¬ (0 < j ∧ ¬ M.Balanced D (M.pos h j 0)) :=
    ⟨Nat.find hL, Nat.find_spec hL, fun j hj => Nat.find_min hL hj⟩
  obtain ⟨n, ⟨hn0, hnc⟩, hnmin⟩ : ∃ n, (0 < n ∧ ¬ M.Balanced D (M.pos h 0 n)) ∧
      ∀ s < n, ¬ (0 < s ∧ ¬ M.Balanced D (M.pos h 0 s)) :=
    ⟨Nat.find hN, Nat.find_spec hN, fun j hj => Nat.find_min hN hj⟩
  have hbot : ∀ j < L, D (M.pos h j 0) = 1 + D (M.rot (M.rot (M.rot (M.pos h j 0)))) := by
    intro j
    induction j with
    | zero => intro _; rw [pos_zero, h1, h4]; rfl
    | succ j ih =>
      intro hj
      have hb : M.Balanced D (M.pos h (j + 1) 0) :=
        not_not.1 fun hc' => hLmin _ hj ⟨j.succ_pos, hc'⟩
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
        not_not.1 fun hc' => hnmin _ hs ⟨s.succ_pos, hc'⟩
      rw [Balanced, apply_rot_rot_rot_pos hD, pos_succ_right, apply_rot_rot_north hD] at hb
      rw [pos_succ_right]
      have := ih (Nat.lt_of_succ_lt hs)
      omega
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- both ends are at the concave corner, in the same position
  have eL1 : D (M.rot (M.pos h (L + 1) 0)) = D (M.pos h L 0) := by
    rw [pos_succ_left, apply_rot_east hD]
  have eL2 : D (M.rot (M.rot (M.pos h (L + 1) 0))) =
      D (M.rot (M.rot (M.rot (M.pos h L 0)))) := by
    rw [pos_succ_left, apply_rot_rot_east hD]
  have eN1 : D (M.rot (M.rot (M.rot (M.pos h 0 (n + 1))))) = D (M.pos h 0 n) :=
    apply_rot_rot_rot_pos hD h 0 n
  have eN2 : D (M.rot (M.rot (M.pos h 0 (n + 1)))) = D (M.rot (M.pos h 0 n)) := by
    rw [pos_succ_right, apply_rot_rot_north hD]
  have bL := hbot L (by omega)
  have bN := hleft n (by omega)
  generalize hv : M.pos h (L + 1) 0 = v at *
  generalize hv' : M.pos h 0 (n + 1) = v' at *
  have hcv : M.colour v = M.colour h := by rw [← hv, colour_pos]
  have hcv' : M.colour v' = M.colour h := by rw [← hv', colour_pos]
  obtain ⟨na, nb, nc⟩ : 0 ≤ D v ∧ 0 ≤ D (M.rot (M.rot (M.rot (M.pos h L 0)))) ∧
      0 ≤ D (M.rot (M.pos h 0 n)) := ⟨hnn _, hnn _, hnn _⟩
  have hvu : v = u ∨ v = M.rot u ∨ v = M.rot (M.rot u) ∨ v = M.rot (M.rot (M.rot u)) := by
    rcases split v hLc hcv with (rfl | rfl) | e
    · omega
    · rw [M.rot_four] at eL2; omega
    · exact e
  have hv'u : v' = u ∨ v' = M.rot u ∨ v' = M.rot (M.rot u) ∨
      v' = M.rot (M.rot (M.rot u)) := by
    rcases split v' hnc hcv' with (rfl | rfl) | e
    · omega
    · simp only [M.rot_four] at eN1 eN2; omega
    · exact e
  have hvsum : D v + D (M.rot v) + D (M.rot (M.rot v)) + D (M.rot (M.rot (M.rot v))) = 3 := by
    rcases hvu with rfl | rfl | rfl | rfl <;> (try simp only [M.rot_four]) <;> omega
  have hvdef : D v + D (M.rot (M.rot v)) - D (M.rot v) - D (M.rot (M.rot (M.rot v))) = 1 ∨
      D v + D (M.rot (M.rot v)) - D (M.rot v) - D (M.rot (M.rot (M.rot v))) = -1 := by
    rcases hvu with rfl | rfl | rfl | rfl <;> (try simp only [M.rot_four]) <;> omega
  have hpair : v' = v ∨ v' = M.rot (M.rot v) := by
    have key : v' = v ∨ v' = M.rot v ∨ v' = M.rot (M.rot v) ∨
        v' = M.rot (M.rot (M.rot v)) := by
      rcases hvu with rfl | rfl | rfl | rfl <;> rcases hv'u with rfl | rfl | rfl | rfl <;>
        simp [M.rot_four]
    rcases key with e | e | e | e
    · exact Or.inl e
    · rw [e] at hcv'; simp [colour_rot, hcv] at hcv'
    · exact Or.inr e
    · rw [e] at hcv'; simp [colour_rot, hcv] at hcv'
  have hvv : v' = v := by
    rcases hpair with e | e
    · exact e
    · rw [e] at eN1 eN2
      simp only [M.rot_four] at eN1 eN2
      have := hnn (M.rot (M.rot (M.rot v)))
      omega
  rw [hvv] at eN1 eN2 hv'
  have := hnn (M.rot (M.rot (M.rot v)))
  have := hnn (M.rot v)
  have q0 : D v = 1 := by omega
  have q1 : D (M.rot v) = 1 := by omega
  have q2 : D (M.rot (M.rot v)) = 0 := by omega
  have hshift : ∀ t, M.pos h 0 (t + (n + 1)) = M.pos h (L + 1) t := by
    intro t
    induction t with
    | zero => rw [zero_add, hv', hv]
    | succ t ih => rw [Nat.succ_add, pos_succ_right, ih, ← pos_succ_right]
  -- the strip never ends
  have hgrow : ∀ s, (∀ j < L + 1, D (M.pos h j s) = D (M.pos h j 0) + D (M.pos h 0 s) - 1) ∧
      1 ≤ D (M.pos h 0 s) ∧ D (M.pos h (L + 1) s) = D (M.pos h 0 s) ∧
      (0 < s → 0 < D (M.rot (M.pos h (L + 1) s))) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
    have hs1 : 1 ≤ D (M.pos h 0 s) := by
      rcases lt_or_ge s (n + 1) with hs | hs
      · rw [hleft s hs]; linarith [hnn (M.rot (M.pos h 0 s))]
      · obtain ⟨t, rfl⟩ : ∃ t, s = t + (n + 1) := ⟨s - (n + 1), by omega⟩
        rw [hshift, (ih t (by omega)).2.2.1]
        exact (ih t (by omega)).2.1
    rcases s with - | s
    · refine ⟨fun j _ => ?_, hs1, ?_, fun h0 => absurd h0 (lt_irrefl 0)⟩
      · simp [h1]
      · rw [hv, q0, pos_zero, h1]
    have hp : M.PosOn D h (L + 1) (s + 1) := fun j hj t ht => by
      rw [(ih t ht).1 j hj]
      linarith [hbot j hj, hnn (M.rot (M.rot (M.rot (M.pos h j 0)))), (ih t ht).2.1]
    have bal : ∀ j ≤ L, 0 < D (M.pos h j (s + 1)) →
        M.Balanced D (M.pos h (j + 1) (s + 1)) := by
      intro j hj hpos
      by_contra hk
      have e1 := apply_rot_pos hD hsq hp (by omega : j < L + 1) (le_refl (s + 1))
      have e2 := apply_rot_rot_pos hD hsq hp (by omega : j < L + 1) (Nat.le_succ s)
      have e2' := hp j (by omega) s (by omega)
      rcases split _ hk (colour_pos M h _ _) with (e | e) | e
      · rw [e] at e2; omega
      · rw [e] at e1; omega
      · have key : M.pos h (j + 1) (s + 1) = v ∨ M.pos h (j + 1) (s + 1) = M.rot (M.rot v) := by
          have key : M.pos h (j + 1) (s + 1) = v ∨ M.pos h (j + 1) (s + 1) = M.rot v ∨
              M.pos h (j + 1) (s + 1) = M.rot (M.rot v) ∨
              M.pos h (j + 1) (s + 1) = M.rot (M.rot (M.rot v)) := by
            rcases hvu with rfl | rfl | rfl | rfl <;> rcases e with e | e | e | e <;>
              simp [e, M.rot_four]
          rcases key with e | e | e | e
          · exact Or.inl e
          · have := congrArg M.colour e; simp [colour_rot, colour_pos, hcv] at this
          · exact Or.inr e
          · have := congrArg M.colour e; simp [colour_rot, colour_pos, hcv] at this
        rcases key with e | e
        · rw [e] at e2; omega
        · refine pos_ne_rot_rot_pos hsq hp (by omega : j + 1 ≤ L + 1) le_rfl
            (le_refl (L + 1)) (Nat.zero_le _) ?_
          rw [e, hv]
    have hform : ∀ j < L + 1,
        D (M.pos h j (s + 1)) = D (M.pos h j 0) + D (M.pos h 0 (s + 1)) - 1 := by
      intro j
      induction j with
      | zero => intro _; simp [h1]
      | succ j ihj =>
        intro hj
        have f1 := ihj (by omega)
        have hb := bal j (by omega) (by
          rw [f1]; linarith [hbot j (by omega), hnn (M.rot (M.rot (M.rot (M.pos h j 0))))])
        rw [Balanced, apply_rot_pos hD hsq hp (by omega : j < L + 1) (le_refl (s + 1)),
          apply_rot_rot_pos hD hsq hp (by omega : j < L + 1) (Nat.le_succ s),
          apply_rot_rot_rot_pos hD] at hb
        have f2 := (ih s (by omega)).1 (j + 1) hj
        have f3 := (ih s (by omega)).1 j (by omega)
        omega
    have hlast : 0 < D (M.pos h L (s + 1)) := by
      rw [hform L (by omega)]; omega
    refine ⟨hform, hs1, ?_, fun _ => ?_⟩
    · have hb := bal L le_rfl hlast
      rw [Balanced, apply_rot_pos hD hsq hp (by omega : L < L + 1) (le_refl (s + 1)),
        apply_rot_rot_pos hD hsq hp (by omega : L < L + 1) (Nat.le_succ s),
        apply_rot_rot_rot_pos hD] at hb
      have f1 := hform L (by omega)
      have f2 := (ih s (by omega)).1 L (by omega)
      have f3 := (ih s (by omega)).2.2.1
      omega
    · rwa [apply_rot_pos hD hsq hp (by omega : L < L + 1) (le_refl (s + 1))]
  -- but it comes back to the convex corner
  have hper : ∀ k, M.pos h 0 (orderOf M.north * k) = h := fun k => by
    show M.north^[orderOf M.north * k] h = h
    rw [← Equiv.Perm.coe_pow, pow_mul, pow_orderOf_eq_one, one_pow]
    rfl
  obtain ⟨t, ht⟩ : ∃ t, orderOf M.north * (n + 1) = t + (n + 1) :=
    ⟨orderOf M.north * (n + 1) - (n + 1), by
      have := Nat.le_mul_of_pos_left (n + 1) (orderOf_pos M.north); omega⟩
  have e := hper (n + 1)
  rw [ht, hshift] at e
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [hv] at e; rw [e] at q1; omega
  · have := (hgrow t).2.2.2 ht0
    rw [e] at this; omega

end DartMap

end FloerAnalysis
