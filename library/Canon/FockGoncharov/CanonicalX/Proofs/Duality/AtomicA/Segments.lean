import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Core

/-!
# Segments of leaves and crossings

Two integral points of the `X`-space cross when some path on the graph is entered by a left turn
and left by a right turn on a leaf of the first and entered by a right turn and left by a left
turn on a leaf of the second. The two segment criteria of `Duality.Core` both say that there is
no such path.

## Main results

* `segmentSum_self`: the sum of the coordinates along a segment of a leaf telescopes.
* `leftRightNonneg_iff_not_cross`, `rightLeftNonpos_iff_not_cross`: the criteria.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The piece after a piece in a negative position runs along the left turn. -/
theorem leafNext_of_neg (x : E → ℤ) {s : (E × Bool) × ℤ} (h : s.2 < 0) :
    leafNext Γ x s = (Γ.left s.1, s.2 + x (Γ.left s.1).1) := by
  simp [leafNext, XTropicalPoint.next, XTropicalPoint.ofCoord, h]

/-- The piece after a piece in a position that is not negative runs along the right turn. -/
theorem leafNext_of_nonneg (x : E → ℤ) {s : (E × Bool) × ℤ} (h : 0 ≤ s.2) :
    leafNext Γ x s = (Γ.right s.1, s.2 + x (Γ.right s.1).1) := by
  simp [leafNext, XTropicalPoint.next, XTropicalPoint.ofCoord, not_lt.mpr h]

/-- The position grows by the coordinate of the new edge. -/
theorem leafNext_snd (x : E → ℤ) (s : (E × Bool) × ℤ) :
    (leafNext Γ x s).2 = s.2 + x (leafNext Γ x s).1.1 := by
  rcases lt_or_ge s.2 0 with h | h
  · rw [leafNext_of_neg Γ x h]
  · rw [leafNext_of_nonneg Γ x h]

/-- Pieces on one oriented edge whose positions have the same sign go on along one edge. -/
theorem leafNext_fst_congr (x y : E → ℤ) {s t : (E × Bool) × ℤ} (hd : s.1 = t.1)
    (h : s.2 < 0 ↔ t.2 < 0) : (leafNext Γ x s).1 = (leafNext Γ y t).1 := by
  rcases lt_or_ge s.2 0 with hs | hs
  · rw [leafNext_of_neg Γ x hs, leafNext_of_neg Γ y (h.1 hs), hd]
  · rw [leafNext_of_nonneg Γ x hs, leafNext_of_nonneg Γ y (not_lt.1 fun e => not_lt.2 hs (h.2 e)),
      hd]

/-- The position of an iterate grows by the coordinate of its edge. -/
theorem leafNext_iterate_succ_snd (x : E → ℤ) (s : (E × Bool) × ℤ) (n : ℕ) :
    ((leafNext Γ x)^[n + 1] s).2 =
      ((leafNext Γ x)^[n] s).2 + x ((leafNext Γ x)^[n + 1] s).1.1 := by
  rw [Function.iterate_succ_apply', leafNext_snd]

/-- A segment of length zero. -/
theorem segmentSum_zero (x v : E → ℤ) (s : (E × Bool) × ℤ) :
    segmentSum Γ x v s 0 = v s.1.1 := by
  simp [segmentSum]

/-- A segment with one more piece. -/
theorem segmentSum_succ (x v : E → ℤ) (s : (E × Bool) × ℤ) (n : ℕ) :
    segmentSum Γ x v s (n + 1) =
      segmentSum Γ x v s n + v ((leafNext Γ x)^[n + 1] s).1.1 := by
  simp [segmentSum, Finset.sum_range_succ]

/-- A segment cut in two. -/
theorem segmentSum_add (x v : E → ℤ) (s : (E × Bool) × ℤ) (i n : ℕ) :
    segmentSum Γ x v s (i + 1 + n) =
      segmentSum Γ x v s i + segmentSum Γ x v ((leafNext Γ x)^[i + 1] s) n := by
  induction n with
  | zero => rw [segmentSum_zero, Nat.add_zero, segmentSum_succ]
  | succ n ih =>
    rw [← Nat.add_assoc, segmentSum_succ, segmentSum_succ, ih, add_assoc]
    rw [← Function.iterate_add_apply (leafNext Γ x) (n + 1) (i + 1) s,
      show n + 1 + (i + 1) = i + 1 + n + 1 by omega]

variable {Γ} in
/-- A segment is its first piece and the segment after it. -/
theorem segmentSum_succ_left {x : E → ℤ} (v : E → ℤ) (s : (E × Bool) × ℤ) (n : ℕ) :
    segmentSum Γ x v s (n + 1) = v s.1.1 + segmentSum Γ x v (leafNext Γ x s) n := by
  rw [show n + 1 = 0 + 1 + n by omega, segmentSum_add, segmentSum_zero]
  rfl

/-- **The segment lemma**: along a leaf the sum of the coordinates telescopes. -/
theorem segmentSum_self (x : E → ℤ) (s : (E × Bool) × ℤ) (n : ℕ) :
    segmentSum Γ x x s n = ((leafNext Γ x)^[n] s).2 - (s.2 - x s.1.1) := by
  induction n with
  | zero => rw [segmentSum_zero]; simp
  | succ n ih =>
    rw [segmentSum_succ, ih, leafNext_iterate_succ_snd]
    ring

/-- The segments of the leaf of `s` and of the leaf of `t` follow one path for `n + 1` pieces. -/
def SamePath (x y : E → ℤ) (s t : (E × Bool) × ℤ) (n : ℕ) : Prop :=
  ∀ i ≤ n, ((leafNext Γ x)^[i] s).1 = ((leafNext Γ y)^[i] t).1

/-- Segments on one path have the same sums. -/
theorem SamePath.segmentSum_eq {x y : E → ℤ} {s t : (E × Bool) × ℤ} {n : ℕ}
    (h : SamePath Γ x y s t n) (v : E → ℤ) :
    segmentSum Γ x v s n = segmentSum Γ y v t n := by
  unfold segmentSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]

/-- Two pieces on one oriented edge follow one path up to the first difference of their signs. -/
theorem exists_first_difference (x y : E → ℤ) {s t : (E × Bool) × ℤ} (hd : s.1 = t.1) (n : ℕ) :
    (SamePath Γ x y s t n ∧
      ∀ i < n, (((leafNext Γ x)^[i] s).2 < 0 ↔ ((leafNext Γ y)^[i] t).2 < 0)) ∨
    ∃ i < n, SamePath Γ x y s t i ∧
      ¬ (((leafNext Γ x)^[i] s).2 < 0 ↔ ((leafNext Γ y)^[i] t).2 < 0) := by
  induction n with
  | zero =>
    refine Or.inl ⟨fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [Nat.le_zero.1 hi]
    exact hd
  | succ n ih =>
    rcases ih with ⟨hp, hs⟩ | ⟨i, hi, hp, hne⟩
    · by_cases hn : ((leafNext Γ x)^[n] s).2 < 0 ↔ ((leafNext Γ y)^[n] t).2 < 0
      · refine Or.inl ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rcases Nat.lt_or_eq_of_le hi with hlt | rfl
          · exact hp i (Nat.lt_succ_iff.1 hlt)
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact leafNext_fst_congr Γ x y (hp n le_rfl) hn
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
          · exact hs i hlt
          · exact hn
      · exact Or.inr ⟨n, Nat.lt_succ_self n, hp, hn⟩
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hp, hne⟩

/-- The points `x` and `y` cross: a path is entered by a left turn and left by a right turn on a
leaf of `x`, and entered by a right turn and left by a left turn on a leaf of `y`. -/
def Cross (x y : E → ℤ) : Prop :=
  ∃ (s t : (E × Bool) × ℤ) (n : ℕ), SamePath Γ x y s t n ∧ s.2 < x s.1.1 ∧
    0 ≤ ((leafNext Γ x)^[n] s).2 ∧ y t.1.1 ≤ t.2 ∧ ((leafNext Γ y)^[n] t).2 < 0

/-- Without crossings the segments entered by a left turn and left by a right turn have
non-negative sums. -/
theorem leftRightNonneg_of_not_cross {x y : E → ℤ} (h : ¬ Cross Γ x y) :
    LeftRightNonneg Γ x y := by
  suffices H : ∀ n (s : (E × Bool) × ℤ), s.2 < x s.1.1 → 0 ≤ ((leafNext Γ x)^[n] s).2 →
      0 ≤ segmentSum Γ x y s n from fun s hs n hn => H n s hs hn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hn
    rcases exists_first_difference Γ x y
      (show s.1 = ((s.1, y s.1.1) : (E × Bool) × ℤ).1 from rfl) n with
      ⟨hp, -⟩ | ⟨i, hi, hp, hne⟩
    · have hend : 0 ≤ ((leafNext Γ y)^[n] (s.1, y s.1.1)).2 :=
        not_lt.1 fun hlt => h ⟨s, _, n, hp, hs, hn, le_rfl, hlt⟩
      rw [hp.segmentSum_eq, segmentSum_self]
      simpa using hend
    · have hxi : ((leafNext Γ x)^[i] s).2 < 0 := by
        by_contra hge
        have hyi : ((leafNext Γ y)^[i] (s.1, y s.1.1)).2 < 0 := by
          by_contra hge'
          exact hne (iff_of_false hge hge')
        exact h ⟨s, _, i, hp, hs, not_lt.1 hge, le_rfl, hyi⟩
      have hyi : 0 ≤ ((leafNext Γ y)^[i] (s.1, y s.1.1)).2 :=
        not_lt.1 fun hlt => hne (iff_of_true hxi hlt)
      obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
      rw [segmentSum_add, hp.segmentSum_eq, segmentSum_self]
      have hstart : ((leafNext Γ x)^[i + 1] s).2 < x ((leafNext Γ x)^[i + 1] s).1.1 := by
        rw [leafNext_iterate_succ_snd]
        omega
      have := ih m (by omega) ((leafNext Γ x)^[i + 1] s) hstart
        (by rwa [← Function.iterate_add_apply, Nat.add_comm])
      simp only at hyi ⊢
      omega

/-- Without crossings the segments of the second point that are entered by a right turn and
left by a left turn have sums that are not positive. -/
theorem rightLeftNonpos_of_not_cross {x y : E → ℤ} (h : ¬ Cross Γ x y) :
    RightLeftNonpos Γ y x := by
  suffices H : ∀ n (t : (E × Bool) × ℤ), y t.1.1 ≤ t.2 → ((leafNext Γ y)^[n] t).2 < 0 →
      segmentSum Γ y x t n ≤ 0 from fun t ht n hn => H n t ht hn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn
    rcases exists_first_difference Γ y x
      (show t.1 = ((t.1, x t.1.1 - 1) : (E × Bool) × ℤ).1 from rfl) n with
      ⟨hp, -⟩ | ⟨i, hi, hp, hne⟩
    · have hend : ((leafNext Γ x)^[n] (t.1, x t.1.1 - 1)).2 < 0 :=
        not_le.1 fun hle => h ⟨_, t, n, fun j hj => (hp j hj).symm, by simp, hle, ht, hn⟩
      rw [hp.segmentSum_eq, segmentSum_self]
      simp only
      omega
    · have hyi : 0 ≤ ((leafNext Γ y)^[i] t).2 := by
        by_contra hlt
        have hxi : 0 ≤ ((leafNext Γ x)^[i] (t.1, x t.1.1 - 1)).2 := by
          by_contra hlt'
          exact hne (iff_of_true (not_le.1 hlt) (not_le.1 hlt'))
        exact h ⟨_, t, i, fun j hj => (hp j hj).symm, by simp, hxi, ht, not_le.1 hlt⟩
      have hxi : ((leafNext Γ x)^[i] (t.1, x t.1.1 - 1)).2 < 0 :=
        not_le.1 fun hle => hne (iff_of_false (not_lt.2 hyi) (not_lt.2 hle))
      obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
      rw [segmentSum_add, hp.segmentSum_eq, segmentSum_self]
      have hstart : y ((leafNext Γ y)^[i + 1] t).1.1 ≤ ((leafNext Γ y)^[i + 1] t).2 := by
        rw [leafNext_iterate_succ_snd]
        omega
      have := ih m (by omega) ((leafNext Γ y)^[i + 1] t) hstart
        (by rwa [← Function.iterate_add_apply, Nat.add_comm])
      simp only at hxi ⊢
      omega

/-- The sum of the coordinates along a segment entered by a left turn and left by a right turn is
positive. -/
theorem segmentSum_self_pos {x : E → ℤ} {s : (E × Bool) × ℤ} {n : ℕ} (hs : s.2 < x s.1.1)
    (hn : 0 ≤ ((leafNext Γ x)^[n] s).2) : 0 < segmentSum Γ x x s n := by
  rw [segmentSum_self]
  omega

/-- The sum of the coordinates along a segment entered by a right turn and left by a left turn is
negative. -/
theorem segmentSum_self_neg {x : E → ℤ} {s : (E × Bool) × ℤ} {n : ℕ} (hs : x s.1.1 ≤ s.2)
    (hn : ((leafNext Γ x)^[n] s).2 < 0) : segmentSum Γ x x s n < 0 := by
  rw [segmentSum_self]
  omega

/-- The first criterion says that the points do not cross. -/
theorem leftRightNonneg_iff_not_cross (x y : E → ℤ) :
    LeftRightNonneg Γ x y ↔ ¬ Cross Γ x y := by
  refine ⟨?_, leftRightNonneg_of_not_cross Γ⟩
  rintro h ⟨s, t, n, hp, hs, hn, ht, htn⟩
  have h1 := h s hs n hn
  rw [hp.segmentSum_eq] at h1
  exact absurd (segmentSum_self_neg Γ ht htn) (not_lt.2 h1)

/-- The second criterion says that the points do not cross. -/
theorem rightLeftNonpos_iff_not_cross (x y : E → ℤ) :
    RightLeftNonpos Γ y x ↔ ¬ Cross Γ x y := by
  refine ⟨?_, rightLeftNonpos_of_not_cross Γ⟩
  rintro h ⟨s, t, n, hp, hs, hn, ht, htn⟩
  have h1 := h t ht n htn
  rw [← hp.segmentSum_eq] at h1
  exact absurd (segmentSum_self_pos Γ hs hn) (not_lt.2 h1)

/-- One stable chart gives both criteria. -/
theorem leftRightNonneg_iff_rightLeftNonpos (x y : E → ℤ) :
    LeftRightNonneg Γ x y ↔ RightLeftNonpos Γ y x := by
  rw [leftRightNonneg_iff_not_cross, rightLeftNonpos_iff_not_cross]

end ConjectureProofs.FGDuality
