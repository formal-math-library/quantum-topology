import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.FlipSegment

/-!
# The segment criteria under a flip without a conflict of signs

When the coordinates of two `X`-points `x` and `v` at the flipped edge do not have opposite
signs, each of the two segment criteria passes to the flipped chart (`LeftRightNonneg.flip`,
`RightLeftNonpos.flip`).
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip StableChart

namespace StableChart

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {k : E}

/-- An end comes after an end of `k`, comes two places after one, or has shift zero. -/
theorem endShift_trichotomy (y : E × Bool) :
    (∃ u : E × Bool, u.1 = k ∧ y = Γ.rot u) ∨ (∃ u : E × Bool, u.1 = k ∧ y = Γ.rot (Γ.rot u)) ∨
      ∀ w : E → ℤ, endShift Γ k w y = 0 := by
  by_cases h : IsAtFlip Γ k y
  · rcases h with h | h | h | h
    exacts [Or.inl ⟨_, rfl, h⟩, Or.inl ⟨_, rfl, h⟩, Or.inr (Or.inl ⟨_, rfl, h⟩),
      Or.inr (Or.inl ⟨_, rfl, h⟩)]
  · exact Or.inr (Or.inr fun w => endShift_away Γ k h)

variable [Fintype E] {x v : E → ℤ} (hk : ¬ Γ.IsLoop k) (hp : 0 < x k → 0 ≤ v k)
  (hn : x k < 0 → v k ≤ 0)

include hk hp hn

omit hn in
/-- A beginning of a segment in the chart of `Γ`, for a piece off `k` whose corresponding piece
begins such a segment in the flipped chart. -/
theorem exists_start_back {s : (E × Bool) × ℤ} (hs : s.2 - x s.1.1 < endShift Γ k x s.1) :
    ∃ (t : (E × Bool) × ℤ) (p : ℕ) (δ : ℤ), t.2 < x t.1.1 ∧
      (∀ n, (leafNext Γ x)^[p + n] t = (leafNext Γ x)^[n] s) ∧
      (∀ n, segmentSum Γ x v t (p + n) = δ * v k + segmentSum Γ x v s n) ∧
      δ * v k ≤ endShift Γ k v s.1 := by
  by_cases h : s.2 - x s.1.1 < 0 ∧ 0 ≤ endShift Γ k v s.1
  · exact ⟨s, 0, 0, by omega, fun n => by rw [Nat.zero_add],
      fun n => by rw [Nat.zero_add, zero_mul, zero_add], by omega⟩
  have extend : ∀ w : E × Bool, w.1 = k → s.2 - x s.1.1 < x k →
      leafNext Γ x (w, s.2 - x s.1.1) = s → v k ≤ endShift Γ k v s.1 →
      ∃ (t : (E × Bool) × ℤ) (p : ℕ) (δ : ℤ), t.2 < x t.1.1 ∧
        (∀ n, (leafNext Γ x)^[p + n] t = (leafNext Γ x)^[n] s) ∧
        (∀ n, segmentSum Γ x v t (p + n) = δ * v k + segmentSum Γ x v s n) ∧
        δ * v k ≤ endShift Γ k v s.1 := by
    intro w hw hlt hnext hle
    refine ⟨(w, s.2 - x s.1.1), 1, 1, by rw [hw]; exact hlt, fun n => ?_, fun n => ?_, by omega⟩
    · rw [Nat.add_comm, iterate_add_apply, iterate_one, hnext]
    · rw [Nat.add_comm, segmentSum_succ_left, hnext, one_mul, hw]
  rcases endShift_trichotomy (Γ := Γ) (k := k) s.1 with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ | h0
  · obtain ⟨sp, -⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨sp', -⟩ := endShift_at (x := v) Γ k hu hk
    rw [he, sp] at hs
    rw [he, sp'] at h
    have hR : Γ.right (otherEnd u) = s.1 := by
      rw [right_apply, otherEnd_otherEnd_eq, he]
    refine extend (otherEnd u) hu (by rw [he]; omega) ?_ (by rw [he, sp']; omega)
    rw [leafNext_of_nonneg Γ x (by rw [he]; omega)]
    exact Prod.ext hR (by simp only [hR]; ring)
  · obtain ⟨-, sq⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨-, sq'⟩ := endShift_at (x := v) Γ k hu hk
    rw [he, sq] at hs
    rw [he, sq'] at h
    have hv : v k < 0 := by omega
    have hx : ¬ 0 < x k := fun hx => absurd (hp hx) (by omega)
    have hL : Γ.left (otherEnd u) = s.1 := by
      apply Γ.rot.injective
      rw [rot_left, otherEnd_otherEnd_eq, he, Γ.rot_rot_rot]
    refine extend (otherEnd u) hu (by rw [he]; omega) ?_ (by rw [he, sq']; omega)
    rw [leafNext_of_neg Γ x (by rw [he]; omega)]
    exact Prod.ext hL (by simp only [hL]; ring)
  · rw [h0 x] at hs
    rw [h0 v] at h
    omega

omit hn in
/-- An end of a segment in the chart of `Γ`, for a piece off `k` after whose corresponding piece
the leaf turns right. -/
theorem exists_finish_back {s : (E × Bool) × ℤ}
    (hs : 0 ≤ s.2 + endShift Γ k x (otherEnd s.1)) :
    ∃ (q : ℕ) (η : ℤ), 0 ≤ ((leafNext Γ x)^[q] s).2 ∧
      (∀ t n, (leafNext Γ x)^[n] t = s →
        segmentSum Γ x v t (n + q) = segmentSum Γ x v t n + η * v k) ∧
      η * v k ≤ endShift Γ k v (otherEnd s.1) := by
  by_cases h : 0 ≤ s.2 ∧ 0 ≤ endShift Γ k v (otherEnd s.1)
  · exact ⟨0, 0, h.1, fun t n _ => by simp, by omega⟩
  have extend : ∀ w : E × Bool, w.1 = k → 0 ≤ s.2 + x k →
      leafNext Γ x s = (w, s.2 + x k) → v k ≤ endShift Γ k v (otherEnd s.1) →
      ∃ (q : ℕ) (η : ℤ), 0 ≤ ((leafNext Γ x)^[q] s).2 ∧
        (∀ t n, (leafNext Γ x)^[n] t = s →
          segmentSum Γ x v t (n + q) = segmentSum Γ x v t n + η * v k) ∧
        η * v k ≤ endShift Γ k v (otherEnd s.1) := by
    intro w hw hlt hnext hle
    refine ⟨1, 1, by rw [iterate_one, hnext]; exact hlt, fun t n ht => ?_, by omega⟩
    rw [segmentSum_succ, iterate_succ_apply', ht, hnext, one_mul]
    exact congrArg (fun e => _ + v e) hw
  rcases endShift_trichotomy (Γ := Γ) (k := k) (otherEnd s.1) with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ | h0
  · obtain ⟨sp, -⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨sp', -⟩ := endShift_at (x := v) Γ k hu hk
    rw [he, sp] at hs
    rw [he, sp'] at h
    have hL : Γ.left s.1 = u := by
      apply Γ.rot.injective
      rw [rot_left, he]
    refine extend u hu (by omega) ?_ (by rw [he, sp']; omega)
    rw [leafNext_of_neg Γ x (by omega), hL, hu]
  · obtain ⟨-, sq⟩ := endShift_at (x := x) Γ k hu hk
    obtain ⟨-, sq'⟩ := endShift_at (x := v) Γ k hu hk
    rw [he, sq] at hs
    rw [he, sq'] at h
    have hv : v k < 0 := by omega
    have hx : ¬ 0 < x k := fun hx => absurd (hp hx) (by omega)
    have hR : Γ.right s.1 = u := by rw [right_apply, he, Γ.rot_rot_rot]
    refine extend u hu (by omega) ?_ (by rw [he, sq']; omega)
    rw [leafNext_of_nonneg Γ x (by omega), hR, hu]
  · rw [h0 x] at hs
    rw [h0 v] at h
    omega

/-- **A segment back from the flipped chart.** A segment of the flipped chart entered by a left
turn and left by a right turn, other than a single piece along `k`, comes from such a segment
with at most the same sum. -/
theorem exists_segment_flip_back {t : (E × Bool) × ℤ} {n : ℕ}
    (ht : t.2 < tropXFlip Γ k x t.1.1)
    (htn : 0 ≤ ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[n] t).2) (h0 : n ≠ 0 ∨ t.1.1 ≠ k) :
    ∃ (s : (E × Bool) × ℤ) (m : ℕ), s.2 < x s.1.1 ∧ 0 ≤ ((leafNext Γ x)^[m] s).2 ∧
      segmentSum Γ x v s m ≤
        segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) t n := by
  set l : XTropicalPoint Γ := .ofCoord x with hl
  have hself : ∀ (w : E → ℤ) (d : E × Bool), d.1 = k → tropXFlip Γ k w d.1 = -w k :=
    fun w d hd => tropXFlip_self (x := w) Γ k hk d hd
  -- after a possible first piece along `k`
  obtain ⟨s1, n1, hs1, htn1, s, p, δ, hs, hiter, hsum, hδ⟩ :
      ∃ (s1 : (E × Bool) × ℤ) (n1 : ℕ), s1.1.1 ≠ k ∧
        (leafNext (Γ.flip k) (tropXFlip Γ k x))^[n1] (shiftPiece k l s1) =
          (leafNext (Γ.flip k) (tropXFlip Γ k x))^[n] t ∧
        ∃ (s : (E × Bool) × ℤ) (p : ℕ) (δ : ℤ), s.2 < x s.1.1 ∧
          (∀ i, (leafNext Γ x)^[p + i] s = (leafNext Γ x)^[i] s1) ∧
          (∀ i, segmentSum Γ x v s (p + i) = δ * v k + segmentSum Γ x v s1 i) ∧
          δ * v k - endShift Γ k v s1.1 +
              segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) (shiftPiece k l s1) n1 ≤
            segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) t n := by
    by_cases htk : t.1.1 = k
    · obtain ⟨n1, rfl⟩ : ∃ n1, n = n1 + 1 :=
        Nat.exists_eq_succ_of_ne_zero (h0.resolve_right fun h => h htk)
      have hoff : (leafNext (Γ.flip k) (tropXFlip Γ k x) t).1.1 ≠ k :=
        fst_next_ne (l := flipPoint k l) (not_isLoop_flip Γ k hk) htk
      obtain ⟨s1, hs1⟩ := shiftPiece_surjective (k := k) (l := l)
        (leafNext (Γ.flip k) (tropXFlip Γ k x) t)
      have hfst := congrArg Prod.fst hs1
      change s1.1 = _ at hfst
      have hsnd := congrArg Prod.snd hs1
      change s1.2 + endShift Γ k x (otherEnd s1.1) = _ at hsnd
      have hk1 : s1.1.1 ≠ k := by rw [hfst]; exact hoff
      rw [leafNext_snd, ← hfst, tropXFlip_fst Γ k hk s1.1 hk1] at hsnd
      rw [hself x t.1 htk] at ht
      obtain ⟨-, f4, -, f6⟩ := flip_vertices Γ k htk hk
      have hkey : s1.2 - x s1.1.1 < 0 ∧ v k ≤ endShift Γ k v s1.1 := by
        by_cases hneg : t.2 < 0
        · rw [leafNext_of_neg _ _ hneg] at hfst
          have he : s1.1 = Γ.rot t.1 := by
            apply (Γ.flip k).rot.injective
            rw [hfst, f6]
            exact rot_left _ _
          rw [he, (endShift_at (x := x) Γ k htk hk).1] at hsnd
          rw [he, (endShift_at (x := v) Γ k htk hk).1]
          omega
        · rw [leafNext_of_nonneg _ _ (not_lt.1 hneg)] at hfst
          have he : s1.1 = Γ.rot (Γ.rot (otherEnd t.1)) := by
            rw [hfst, right_apply, f4]
          have hx : x k < 0 := by omega
          have := hn hx
          rw [he, (endShift_at (x := x) Γ k (u := otherEnd t.1) htk hk).2] at hsnd
          rw [he, (endShift_at (x := v) Γ k (u := otherEnd t.1) htk hk).2]
          omega
      refine ⟨s1, n1, hk1, by rw [hs1, iterate_succ_apply], s1, 0, 0, by omega,
        fun i => by rw [Nat.zero_add], fun i => by rw [Nat.zero_add, zero_mul, zero_add], ?_⟩
      rw [segmentSum_succ_left, ← hs1, hself v t.1 htk]
      omega
    · obtain ⟨s1, rfl⟩ := shiftPiece_surjective (k := k) (l := l) t
      have hk1 : s1.1.1 ≠ k := htk
      have hlt : s1.2 - x s1.1.1 < endShift Γ k x s1.1 := by
        have h := ht
        rw [show tropXFlip Γ k x (shiftPiece k l s1).1.1 = _ from
          tropXFlip_fst Γ k hk s1.1 hk1] at h
        change s1.2 + endShift Γ k x (otherEnd s1.1) < _ at h
        omega
      obtain ⟨s, p, δ, hs, hiter, hsum, hδ⟩ := exists_start_back hk hp hlt
      exact ⟨s1, n, hk1, rfl, s, p, δ, hs, hiter, hsum, by omega⟩
  -- before a possible last piece along `k`
  obtain ⟨n2, e, he, hek, q, η, hq, hqsum, hη⟩ :
      ∃ (n2 : ℕ) (e : (E × Bool) × ℤ),
        (leafNext (Γ.flip k) (tropXFlip Γ k x))^[n2] (shiftPiece k l s1) = shiftPiece k l e ∧
        e.1.1 ≠ k ∧
        ∃ (q : ℕ) (η : ℤ), 0 ≤ ((leafNext Γ x)^[q] e).2 ∧
          (∀ u i, (leafNext Γ x)^[i] u = e →
            segmentSum Γ x v u (i + q) = segmentSum Γ x v u i + η * v k) ∧
          η * v k - endShift Γ k v (otherEnd e.1) +
              segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) (shiftPiece k l s1) n2 ≤
            segmentSum (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) (shiftPiece k l s1) n1 := by
    rw [← htn1] at htn
    by_cases he : ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[n1] (shiftPiece k l s1)).1.1 = k
    · obtain ⟨n2, rfl⟩ : ∃ n2, n1 = n2 + 1 :=
        Nat.exists_eq_succ_of_ne_zero fun h => hs1 (by subst h; exact he)
      rw [iterate_succ_apply'] at he htn
      obtain ⟨e, hee⟩ := shiftPiece_surjective (k := k) (l := l)
        ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[n2] (shiftPiece k l s1))
      rw [← hee] at he htn
      have hek : e.1.1 ≠ k := fun h =>
        fst_next_ne (l := flipPoint k l) (not_isLoop_flip Γ k hk) (s := shiftPiece k l e) h he
      have hsnd := leafNext_snd (Γ.flip k) (tropXFlip Γ k x) (shiftPiece k l e)
      rw [hself x _ he] at hsnd
      change _ = e.2 + endShift Γ k x (otherEnd e.1) + -x k at hsnd
      have hkey : 0 ≤ e.2 ∧ v k ≤ endShift Γ k v (otherEnd e.1) := by
        by_cases hneg : (shiftPiece k l e).2 < 0
        · rw [leafNext_of_neg _ _ hneg] at he
          obtain ⟨⟨f1, -⟩, -⟩ := flip_vertices Γ k he hk
          have hoe : otherEnd e.1 = Γ.rot (Γ.rot ((Γ.flip k).left (shiftPiece k l e).1)) := by
            rw [← f1, rot_left]
            rfl
          change e.2 + endShift Γ k x (otherEnd e.1) < 0 at hneg
          rw [hoe, (endShift_at (x := x) Γ k he hk).2] at hsnd hneg
          rw [hoe, (endShift_at (x := v) Γ k he hk).2]
          have hx : x k < 0 := by omega
          have := hn hx
          omega
        · rw [leafNext_of_nonneg _ _ (not_lt.1 hneg)] at he
          obtain ⟨-, -, -, f6⟩ := flip_vertices Γ k
            (u := otherEnd ((Γ.flip k).right (shiftPiece k l e).1)) he hk
          have hoe : otherEnd e.1 =
              Γ.rot (otherEnd ((Γ.flip k).right (shiftPiece k l e).1)) := by
            apply (Γ.flip k).rot.injective
            rw [f6, otherEnd_otherEnd_eq]
            rfl
          change ¬ e.2 + endShift Γ k x (otherEnd e.1) < 0 at hneg
          rw [hoe, (endShift_at (x := x) Γ k (u := otherEnd _) he hk).1] at hsnd hneg
          rw [hoe, (endShift_at (x := v) Γ k (u := otherEnd _) he hk).1]
          omega
      refine ⟨n2, e, hee.symm, hek, 0, 0, hkey.1, fun u i _ => by simp, ?_⟩
      rw [segmentSum_succ, iterate_succ_apply', ← hee, hself v _ he]
      omega
    · obtain ⟨e, hee⟩ := shiftPiece_surjective (k := k) (l := l)
        ((leafNext (Γ.flip k) (tropXFlip Γ k x))^[n1] (shiftPiece k l s1))
      rw [← hee] at htn he
      obtain ⟨q, η, hq, hqsum, hη⟩ := exists_finish_back (s := e) hk hp htn
      exact ⟨n1, e, hee.symm, he, q, η, hq, hqsum, by omega⟩
  obtain ⟨j, hj⟩ := exists_offTime_eq (l := flipPoint k l) (k := k) (s := shiftPiece k l s1)
    (n := n2) (fun h => hek ((congrArg (fun z : (E × Bool) × ℤ => z.1.1) he).symm.trans h))
  have hje : (nextOff k l)^[j] s1 = e := by
    apply shiftPiece_injective (k := k) (l := l)
    rw [← nextOff_iterate_shiftPiece hk hs1, ← iterate_offTime, hj]
    exact he
  have hend : (leafNext Γ x)^[p + offTime l k s1 j] s = e := by
    rw [hiter, ← hje]
    exact iterate_offTime (l := l) s1 j
  obtain ⟨hsum2, -⟩ := segmentSum_offTime hk hp hn hs1 j
  rw [← hl, hj, hje] at hsum2
  refine ⟨s, p + offTime l k s1 j + q, hs, ?_, ?_⟩
  · rw [Nat.add_comm, iterate_add_apply, hend]
    exact hq
  · rw [hqsum _ _ hend, hsum]
    omega

end StableChart

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E} {k : E}
  {x v : E → ℤ}

/-- **The first criterion under a flip**: it passes to the flipped chart when the coordinates of
the two points at the flipped edge do not have opposite signs. -/
theorem LeftRightNonneg.flip (hk : ¬ Γ.IsLoop k) (hsign : 0 ≤ x k * v k)
    (h : LeftRightNonneg Γ x v) :
    LeftRightNonneg (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) := by
  have hp : 0 < x k → 0 ≤ v k := fun hx => nonneg_of_mul_nonneg_right hsign hx
  have hn : x k < 0 → v k ≤ 0 := fun hx => by
    by_contra hv
    exact absurd hsign (not_le.2 (mul_neg_of_neg_of_pos hx (not_le.1 hv)))
  intro t ht n htn
  by_cases h0 : n ≠ 0 ∨ t.1.1 ≠ k
  · obtain ⟨s, m, hs, hm, hle⟩ := StableChart.exists_segment_flip_back hk hp hn ht htn h0
    exact (h s hs m hm).trans hle
  · simp only [not_or, not_not] at h0
    obtain ⟨rfl, htk⟩ := h0
    rw [segmentSum_zero]
    rw [iterate_zero, id] at htn
    rw [tropXFlip_self (x := x) Γ k hk t.1 htk] at ht
    rw [tropXFlip_self (x := v) Γ k hk t.1 htk]
    have := hn (by omega)
    omega

/-- **The second criterion under a flip**: it passes to the flipped chart when the coordinates
of the two points at the flipped edge do not have opposite signs. -/
theorem RightLeftNonpos.flip (hk : ¬ Γ.IsLoop k) (hsign : 0 ≤ x k * v k)
    (h : RightLeftNonpos Γ x v) :
    RightLeftNonpos (Γ.flip k) (tropXFlip Γ k x) (tropXFlip Γ k v) := by
  rw [← leftRightNonneg_iff_rightLeftNonpos] at h ⊢
  exact h.flip hk (by rwa [mul_comm])

end ConjectureProofs.FGDuality
