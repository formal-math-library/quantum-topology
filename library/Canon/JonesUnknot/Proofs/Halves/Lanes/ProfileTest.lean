/-
Gains that tell discs of two sides apart.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.OpposedGains

/-!
# The test of profiles

Many discs are put together with many others.  For each disc on the left side a hint names a gain
that it has; then all discs on the right side with the opposed gain are excluded at once.

* `RefinedNotions.JonesUnknot.Profiles.hint`: the digits of the hints, without those that are wrong.
* `RefinedNotions.JonesUnknot.Profiles.excluded`: the discs on the right side that a hint excludes.
* `RefinedNotions.JonesUnknot.Draws.testBit_excluded`: they are not drawn together with the disc.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open Lanes Disc

namespace Profiles

/-- The lanes in which the number `u` has its `w` digits in the columns `h`. -/
def lanesOf (N : ℕ) (h : ℕ → ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => full N 1
  | w + 1 => (fun y => if u.testBit w then h w &&& y else y ^^^ (y &&& h w)) (lanesOf N h u w)

/-- The digit number `k` of the hints in the columns `h`, where the list `l` has all of them and `x`
has the gains of the discs with `m` arcs on their rims; it is `0` if the disc in the lane, seen from
the picture `s` of the other one, does not have the gain. -/
def hint (N m s x : ℕ) (l : List ℕ) (h : ℕ → ℕ) (k : ℕ) : ℕ :=
  h k &&& l.foldr (fun u y =>
    lanesOf N h u 9 &&& x >>> (turnedBlock m (facing m s) u * N) ||| y) 0

/-- The lanes of the discs that are excluded by the hint `u`, where `x` has their gains. -/
def excluded (N m x u : ℕ) : ℕ :=
  if 0 < u ∧ u < 64 * m ∧ u % 8 < m then low N (x >>> (opposed m u * N)) else 0

variable {N j u x : ℕ} {h : ℕ → ℕ}

/-- These are the lanes with the number. -/
theorem testBit_lanesOf : ∀ {w : ℕ}, (lanesOf N h u w).testBit j →
    ∀ k < w, (h k).testBit j = u.testBit k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w + 1, hj, k, hk => by
    rw [lanesOf] at hj
    have key : (h w).testBit j = u.testBit w ∧ (lanesOf N h u w).testBit j := by
      split_ifs at hj with hu
      · rw [Nat.testBit_and, Bool.and_eq_true] at hj
        exact ⟨hj.1.trans hu.symm, hj.2⟩
      · rw [Nat.testBit_xor, Nat.testBit_and] at hj
        cases h1 : (lanesOf N h u w).testBit j <;> cases h2 : (h w).testBit j <;> simp_all
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    exacts [testBit_lanesOf key.2 k hk, key.1]

/-- If the digits of a number are those of a lane, then the disc has the gain. -/
theorem mem_of_testBit_hint {m s : ℕ} {l : List ℕ} (hl : ∀ v ∈ l, v < 512) (h0 : 0 < u)
    (h9 : u < 512) (hu : ∀ k < 9, u.testBit k = (hint N m s x l h k).testBit j) :
    turnedBlock m (facing m s) u ∈ blocks N j x := by
  have key : ∀ l : List ℕ, (l.foldr (fun u y => lanesOf N h u 9 &&&
      x >>> (turnedBlock m (facing m s) u * N) ||| y) 0).testBit j → ∃ v ∈ l,
        (∀ k < 9, (h k).testBit j = v.testBit k) ∧
          turnedBlock m (facing m s) v ∈ blocks N j x := fun l => by
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
      rintro (⟨h1, h2⟩ | h1)
      · rw [Nat.testBit_shiftRight] at h2
        exact ⟨v, List.mem_cons_self, testBit_lanesOf h1, h2⟩
      · obtain ⟨w, hw, h1⟩ := ih h1
        exact ⟨w, List.mem_cons_of_mem _ hw, h1⟩
  have hlt : ∀ {v k}, v < 512 → ¬ k < 9 → v.testBit k = false := fun hv hk =>
    Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk)))
  simp only [hint, Nat.testBit_and] at hu
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h0.ne'
  have hk9 : k < 9 := by
    by_contra h
    rw [hlt h9 h] at hk
    exact Bool.false_ne_true hk
  have h1 := (hu k hk9).symm.trans hk
  rw [Bool.and_eq_true] at h1
  obtain ⟨v, hv, h2, h3⟩ := key l h1.2
  obtain rfl : u = v := Nat.eq_of_testBit_eq fun k => by
    by_cases hk : k < 9
    · rw [hu k hk, h1.2, Bool.and_true, h2 k hk]
    · rw [hlt h9 hk, hlt (hl v hv) hk]
  exact h3

/-- The numbers of blocks. -/
theorem block_lt {m : ℕ} (h0 : 0 < m) (h8 : m ≤ 8) (s u : ℕ) :
    turnedBlock m s u < 512 ∧ opposed m u < 512 := by
  have h1 := fun k => (Nat.mod_lt k h0).trans_le h8
  have h2 := h1 ((u % 8 + s / 4) % m)
  have h3 := h1 (m - (u % 8 + s / 4) % m)
  have h4 := h1 (m - u % 8)
  rw [Nat.mod_mod] at h2
  have h5 := h1 (u / 64 + s / 4)
  refine ⟨?_, by unfold opposed; omega⟩
  unfold turnedBlock
  simp only
  split_ifs <;> omega

end Profiles

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A B : Disc}
  {M M' N N' i j m s u x y : ℕ}

/-- **Discs that a hint excludes** are not drawn together with the disc of the hint. -/
theorem Draws.testBit_excluded (h : Draws K A (B.turn s)) (hA : A.IsGrown M) (hB : B.IsGrown M')
    (hm : A.rim.length = m) (h8 : m ≤ 8) (hx : ∀ v < 512, v ∈ blocks N i x → A.HasGain v)
    (hy : ∀ v < 512, v ∈ blocks N' j y → B.HasGain v) {l : List ℕ} (hl : ∀ v ∈ l, v < 512)
    {c : ℕ → ℕ} (hu : ∀ k < 9, u.testBit k = (Profiles.hint N m s x l c k).testBit i) :
    (Profiles.excluded N' m y u).testBit j = false := by
  rw [Profiles.excluded]
  split_ifs with h1
  · obtain ⟨h0, h1, h2⟩ := h1
    rw [Bool.eq_false_iff, testBit_low]
    intro h3
    rw [Bool.and_eq_true, Nat.testBit_shiftRight] at h3
    have h9 := Profiles.block_lt (by omega) h8
    have h4 := hx _ (h9 _ _).1 (Profiles.mem_of_testBit_hint hl h0 (by omega) hu)
    subst hm
    exact h.not_hasGain hA hB h8 h1 h2 h4 (hy _ (h9 0 u).2 h3.2)
  · exact Nat.zero_testBit j

end RefinedNotions.JonesUnknot
