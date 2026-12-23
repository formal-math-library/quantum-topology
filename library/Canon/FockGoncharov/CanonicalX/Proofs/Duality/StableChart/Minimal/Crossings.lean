import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Band
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Return

/-!
# Crossings with a sum of points that do not cross

When two `X`-points do not cross either way, every piece of a leaf of the first follows a piece of
a leaf of their sum with the same signs of the positions (`exists_piece_add`). So a point crosses
a term of such a sum only if it crosses the sum: compatibility with a sum of compatible points is
compatibility with every term.

## Main results

* `exists_piece_add`, `cross_add_left`, `cross_add_right`.
* `Compatible.of_leftRightNonneg`: the pairing of points that do not cross either way vanishes.
* `Compatible.add_right`, `Compatible.of_add_right`, `Compatible.list_sum`,
  `Compatible.of_list_sum`, `Compatible.smul_right`.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- **A leaf of a term is followed by a leaf of the sum.** If `x` and `y` do not cross either way,
for a piece of a leaf of `x` some piece of a leaf of `x + y` has the same side of the entering
turn and, as far as wanted, the same path and the same signs of the positions. -/
theorem exists_piece_add {x y : E → ℤ} (h : LeftRightNonneg Γ x y) (h' : RightLeftNonpos Γ x y)
    (s : (E × Bool) × ℤ) (n : ℕ) :
    ∃ t : (E × Bool) × ℤ, (t.2 < (x + y) t.1.1 ↔ s.2 < x s.1.1) ∧
      SamePath Γ x (x + y) s t n ∧
      ∀ i ≤ n, (((leafNext Γ (x + y))^[i] t).2 < 0 ↔ ((leafNext Γ x)^[i] s).2 < 0) := by
  set d : ℕ → E := fun i => ((leafNext Γ x)^[i] s).1.1
  -- the position before the piece `i` and the sums of `x + y` up to it
  set p : ℕ → ℤ := fun i => s.2 - x s.1.1 + ∑ j ∈ Finset.range i, x (d j)
  set S : ℕ → ℤ := fun i => ∑ j ∈ Finset.range i, (x + y) (d j)
  have hp : ∀ i, p (i + 1) = ((leafNext Γ x)^[i] s).2 := fun i => by
    have := segmentSum_self Γ x s i
    simp only [segmentSum] at this
    simp only [p, d, this]
    ring
  -- the sign changes of `p` are those of a translate of `S`
  have hseg : ∀ a b, a < b → b ≤ n + 1 →
      (p a < 0 → 0 ≤ p b → S a < S b) ∧ (0 ≤ p a → p b < 0 → S b < S a) := by
    intro a b hab hb
    obtain ⟨m, rfl⟩ : ∃ m, b = a + (m + 1) := ⟨b - a - 1, by omega⟩
    have hit : ∀ j, (leafNext Γ x)^[j] ((leafNext Γ x)^[a] s) = (leafNext Γ x)^[a + j] s :=
      fun j => by rw [← iterate_add_apply, Nat.add_comm]
    have hsum : ∀ w : E → ℤ, segmentSum Γ x w ((leafNext Γ x)^[a] s) m =
        (∑ j ∈ Finset.range (a + (m + 1)), w (d j)) - ∑ j ∈ Finset.range a, w (d j) := by
      intro w
      rw [Finset.sum_range_add]
      simp only [segmentSum, hit, d, add_sub_cancel_left]
    have hprev : ((leafNext Γ x)^[a] s).2 - x ((leafNext Γ x)^[a] s).1.1 = p a := by
      cases a with
      | zero => simp [p]
      | succ a =>
        rw [hp a, leafNext_iterate_succ_snd]
        ring
    have hend : ((leafNext Γ x)^[m] ((leafNext Γ x)^[a] s)).2 = p (a + (m + 1)) := by
      rw [hit, ← hp (a + m)]
      rfl
    have hx := hsum x
    have hy := hsum y
    rw [segmentSum_self, hend, hprev] at hx
    simp only [S, Pi.add_apply, Finset.sum_add_distrib]
    constructor <;> intro ha hb'
    · have := h ((leafNext Γ x)^[a] s) (by omega) m (by omega)
      omega
    · have := h' ((leafNext Γ x)^[a] s) (by omega) m (by omega)
      omega
  have hlt : ∀ a b, a ≤ n + 1 → b ≤ n + 1 → p a < 0 → 0 ≤ p b → S a < S b := by
    intro a b ha hb h1 h2
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (hseg a b hab hb).1 h1 h2
    · omega
    · exact (hseg b a hab ha).2 h2 h1
  set B : ℤ := 1 + ∑ i ∈ Finset.range (n + 2), |S i|
  set f : ℕ → ℤ := fun i => if 0 ≤ p i then -S i else -B
  set c : ℤ := (Finset.range (n + 2)).sup' ⟨0, by simp⟩ f
  have hc : ∀ i ≤ n + 1, (c + S i < 0 ↔ p i < 0) := by
    intro i hi
    rcases lt_or_ge (p i) 0 with hneg | hpos
    · refine iff_of_true ?_ hneg
      have hb : |S i| ≤ ∑ j ∈ Finset.range (n + 2), |S j| :=
        Finset.single_le_sum (f := fun j => |S j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      suffices c < -S i by omega
      refine (Finset.sup'_lt_iff _).2 fun j hj => ?_
      have hj : j ≤ n + 1 := by
        have := Finset.mem_range.1 hj
        omega
      simp only [f]
      split_ifs with h0
      · have := hlt i j hi hj hneg h0
        omega
      · have := le_abs_self (S i)
        omega
    · refine iff_of_false (not_lt.2 ?_) (not_lt.2 hpos)
      have : f i ≤ c := Finset.le_sup' f (Finset.mem_range.2 (by omega))
      simp only [f, if_pos hpos] at this
      omega
  refine ⟨(s.1, c + (x + y) s.1.1), ?_, ?_⟩
  · have := hc 0 (by omega)
    simp only [S, p, Finset.sum_range_zero, add_zero] at this
    show c + (x + y) s.1.1 < (x + y) s.1.1 ↔ _
    constructor <;> intro <;> omega
  · have key : ∀ i ≤ n, ((leafNext Γ (x + y))^[i] (s.1, c + (x + y) s.1.1)).1 =
          ((leafNext Γ x)^[i] s).1 ∧
        ((leafNext Γ (x + y))^[i] (s.1, c + (x + y) s.1.1)).2 = c + S (i + 1) ∧
        (((leafNext Γ (x + y))^[i] (s.1, c + (x + y) s.1.1)).2 < 0 ↔
          ((leafNext Γ x)^[i] s).2 < 0) := by
      intro i
      induction i with
      | zero =>
        intro _
        have h1 := hc 1 (by omega)
        rw [hp 0] at h1
        have hS : S 1 = (x + y) s.1.1 := by simp [S, d]
        refine ⟨rfl, by rw [hS]; rfl, ?_⟩
        rwa [hS] at h1
      | succ i ih =>
        intro hi
        obtain ⟨h1, h2, h3⟩ := ih (by omega)
        have hfst : ((leafNext Γ (x + y))^[i + 1] (s.1, c + (x + y) s.1.1)).1 =
            ((leafNext Γ x)^[i + 1] s).1 := by
          rw [iterate_succ_apply', iterate_succ_apply']
          exact leafNext_fst_congr Γ _ _ h1 h3
        have hsnd : ((leafNext Γ (x + y))^[i + 1] (s.1, c + (x + y) s.1.1)).2 =
            c + S (i + 1 + 1) := by
          rw [leafNext_iterate_succ_snd, h2, hfst]
          simp only [S, d, Finset.sum_range_succ]
          ring
        refine ⟨hfst, hsnd, ?_⟩
        rw [hsnd, hc _ (by omega), hp]
    exact ⟨fun i hi => (key i hi).1.symm, fun i hi => (key i hi).2.2⟩

/-- A point crossed by a term crosses the sum. -/
theorem cross_add_left {x y v : E → ℤ} (h : LeftRightNonneg Γ x y) (h' : RightLeftNonpos Γ x y)
    (hc : Cross Γ x v) : Cross Γ (x + y) v := by
  obtain ⟨s, t, n, hp, hs, hn, ht, htn⟩ := hc
  obtain ⟨u, hu, hpath, hsign⟩ := exists_piece_add h h' s n
  exact ⟨u, t, n, fun i hi => (hpath i hi).symm.trans (hp i hi), hu.2 hs,
    not_lt.1 fun hlt => not_lt.2 hn ((hsign n le_rfl).1 hlt), ht, htn⟩

/-- A point that crosses a term crosses the sum. -/
theorem cross_add_right {x y v : E → ℤ} (h : LeftRightNonneg Γ x y) (h' : RightLeftNonpos Γ x y)
    (hc : Cross Γ v x) : Cross Γ v (x + y) := by
  obtain ⟨s, t, n, hp, hs, hn, ht, htn⟩ := hc
  obtain ⟨u, hu, hpath, hsign⟩ := exists_piece_add h h' t n
  exact ⟨s, u, n, fun i hi => (hp i hi).trans (hpath i hi), hs, hn,
    not_lt.1 fun hlt => not_lt.2 ht (hu.1 hlt), (hsign n le_rfl).2 htn⟩

/-- The first criterion is linear in the second point. -/
theorem leftRightNonneg_add_right {x v v' : E → ℤ} (h : LeftRightNonneg Γ x v)
    (h' : LeftRightNonneg Γ x v') : LeftRightNonneg Γ x (v + v') := fun s hs n hn => by
  rw [show segmentSum Γ x (v + v') s n = segmentSum Γ x v s n + segmentSum Γ x v' s n by
    simp only [segmentSum, Pi.add_apply, Finset.sum_add_distrib]]
  exact add_nonneg (h s hs n hn) (h' s hs n hn)

/-- The first criterion is linear in the first point. -/
theorem leftRightNonneg_add_left {x x' v : E → ℤ} (h : LeftRightNonneg Γ x v)
    (h' : LeftRightNonneg Γ x' v) : LeftRightNonneg Γ (x + x') v := by
  rw [leftRightNonneg_iff_rightLeftNonpos] at h h' ⊢
  intro s hs n hn
  rw [show segmentSum Γ v (x + x') s n = segmentSum Γ v x s n + segmentSum Γ v x' s n by
    simp only [segmentSum, Pi.add_apply, Finset.sum_add_distrib]]
  exact add_nonpos (h s hs n hn) (h' s hs n hn)

variable {a b c : E → ℤ}

/-- Every point is compatible with zero. -/
theorem Compatible.zero_right (a : E → ℤ) : Compatible Γ a 0 := by
  have h : LeftRightNonneg Γ (shear Γ a) (shear Γ (0 : E → ℤ)) := fun s _ n _ => by
    simp [shear_zero, segmentSum]
  refine ⟨h, ?_, by simp [shear_zero, pairing]⟩
  rw [leftRightNonneg_iff_rightLeftNonpos]
  intro s _ n _
  simp [shear_zero, segmentSum]

/-- A point compatible with two points is compatible with their sum. -/
theorem Compatible.add_right (hb : Compatible Γ a b) (hc : Compatible Γ a c) :
    Compatible Γ a (b + c) :=
  ⟨by rw [shear_add]; exact leftRightNonneg_add_right hb.left hc.left,
    by rw [shear_add]; exact leftRightNonneg_add_left hb.right hc.right,
    by rw [shear_add, pairing_add_right, hb.pairing_eq, hc.pairing_eq, add_zero]⟩

/-- **Points of the `A`-space without crossings either way have pairing zero.** -/
theorem Compatible.of_leftRightNonneg (h : LeftRightNonneg Γ (shear Γ a) (shear Γ b))
    (h' : LeftRightNonneg Γ (shear Γ b) (shear Γ a)) : Compatible Γ a b := by
  refine ⟨h, h', ?_⟩
  have h1 : 0 ≤ pairing a (shear Γ b) :=
    pairing_nonneg_of_leftRightNonneg (ATropicalPoint.ofCoord a : ATropicalPoint Γ) h
  have h2 : 0 ≤ pairing b (shear Γ a) :=
    pairing_nonneg_of_leftRightNonneg (ATropicalPoint.ofCoord b : ATropicalPoint Γ) h'
  have := pairing_shear_comm Γ a b
  omega

/-- A point compatible with the sum of two compatible points is compatible with each of them. -/
theorem Compatible.of_add_right (h : Compatible Γ a (b + c)) (hbc : Compatible Γ b c) :
    Compatible Γ a b := by
  have h' := (leftRightNonneg_iff_rightLeftNonpos Γ _ _).1 hbc.right
  refine .of_leftRightNonneg ?_ ?_ <;> rw [leftRightNonneg_iff_not_cross] <;> intro hx
  · exact (leftRightNonneg_iff_not_cross Γ _ _).1 h.left
      (shear_add Γ b c ▸ cross_add_right hbc.left h' hx)
  · exact (leftRightNonneg_iff_not_cross Γ _ _).1 h.right
      (shear_add Γ b c ▸ cross_add_left hbc.left h' hx)

/-- A point compatible with another one is compatible with its multiples. -/
theorem Compatible.smul_right (h : Compatible Γ a b) (n : ℕ) : Compatible Γ a ((n : ℤ) • b) := by
  induction n with
  | zero => simpa using Compatible.zero_right a
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact ih.add_right h

/-- A point compatible with the terms of a sum is compatible with the sum. -/
theorem Compatible.list_sum {L : List (E → ℤ)} (h : ∀ g ∈ L, Compatible Γ a g) :
    Compatible Γ a L.sum := by
  induction L with
  | nil => exact .zero_right a
  | cons g L ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons]
    exact h.1.add_right (ih h.2)

/-- A point compatible with a sum of compatible points is compatible with every term. -/
theorem Compatible.of_list_sum {L : List (E → ℤ)} (hL : ∀ g ∈ L, ∀ g' ∈ L, Compatible Γ g g')
    (h : Compatible Γ a L.sum) : ∀ g ∈ L, Compatible Γ a g := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hg : Compatible Γ g L.sum :=
      .list_sum fun g' hg' => hL g List.mem_cons_self g' (List.mem_cons_of_mem g hg')
    rw [List.sum_cons] at h
    refine List.forall_mem_cons.2 ⟨h.of_add_right hg, ?_⟩
    refine ih (fun x hx y hy => hL x (List.mem_cons_of_mem g hx) y (List.mem_cons_of_mem g hy)) ?_
    rw [add_comm] at h
    exact h.of_add_right hg.symm

end ConjectureProofs.FGDuality.StableChart
