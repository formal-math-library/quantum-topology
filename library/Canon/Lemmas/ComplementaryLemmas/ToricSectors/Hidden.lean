import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Chains

/-!
# Places hidden by a ball or by the outside of a ball

A charge on the torus is seen by the balls of `k` steps that contain its pattern. A region hides the
place of a charge when it meets all these balls. A ball hides a square of places, and the outside of
a ball hides the places whose patterns it meets.

## Main definitions

* `ComplementaryLemmas.ToricSectors.hidden`: the places that a region hides.

## Main results

* `ComplementaryLemmas.ToricSectors.hidden_ball`: the places hidden by a ball.
* `ComplementaryLemmas.ToricSectors.hidden_outside`: the places hidden by the outside of a ball.
-/

open ToricCode

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ} [NeZero L] {t : Bool}

/-- The absolute value of an integer does not grow modulo `L`. -/
theorem natAbs_valMinAbs_intCast_le (i : ℤ) : (i : ZMod L).valMinAbs.natAbs ≤ i.natAbs :=
  ZMod.natAbs_min_of_le_div_two L _ i (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

/-- Between two residues at distance at most `m + n` there is one at distance at most `m` from the
first and at most `n` from the second. -/
theorem exists_between {a b : ZMod L} {m n : ℕ} (h : (a - b).valMinAbs.natAbs ≤ m + n) :
    ∃ c : ZMod L, (c - b).valMinAbs.natAbs ≤ m ∧ (a - c).valMinAbs.natAbs ≤ n := by
  set i := (a - b).valMinAbs with hi
  have hi' : (i : ZMod L) = a - b := ZMod.coe_valMinAbs _
  obtain ⟨j, hj, hj'⟩ : ∃ j : ℤ, j.natAbs ≤ m ∧ (i - j).natAbs ≤ n :=
    ⟨max (-m) (min i m), by omega, by omega⟩
  refine ⟨b + j, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (natAbs_valMinAbs_intCast_le _).trans hj
  · rw [← sub_sub, ← hi', ← Int.cast_sub]
    exact (natAbs_valMinAbs_intCast_le _).trans hj'

/-- Between two vertices at most `m + n` steps apart there is one at most `m` steps from the first
and at most `n` from the second. -/
theorem exists_steps_between {v w : ZMod L × ZMod L} {m n : ℕ} (h : steps v w ≤ m + n) :
    ∃ u, steps u w ≤ m ∧ steps v u ≤ n := by
  rw [steps_le_iff] at h
  obtain ⟨a, ha, ha'⟩ := exists_between h.1
  obtain ⟨b, hb, hb'⟩ := exists_between h.2
  exact ⟨(a, b), steps_le_iff.mpr ⟨ha, hb⟩, steps_le_iff.mpr ⟨ha', hb'⟩⟩

omit [NeZero L] in
/-- The patterns of a place have edges that leave the place and its neighbours on one side: to the
left and below for a star, to the right and above for the boundary of a face. -/
theorem inBall_pattern_iff (hL : 2 ≤ L) {k : ℕ} {v c : ZMod L × ZMod L} :
    InBall c k (pattern L t v) ↔
      ((v.1 - c.1).valMinAbs.natAbs ≤ k ∧
        (v.1 + (bif t then 1 else -1) - c.1).valMinAbs.natAbs ≤ k) ∧
      (v.2 - c.2).valMinAbs.natAbs ≤ k ∧
        (v.2 + (bif t then 1 else -1) - c.2).valMinAbs.natAbs ≤ k := by
  constructor
  · intro h
    have h0 : pattern L t v (v.1, v.2, 0) ≠ 0 := by
      cases t
      · exact (starVec_apply_zero_eq_zero_iff L hL v _ _).not.mpr (by simp)
      · exact (faceVec_apply_zero_eq_zero_iff L hL v _ _).not.mpr (by simp)
    have h1 : ∃ d, pattern L t v (v.1 + (bif t then 1 else -1), v.2, d) ≠ 0 := by
      cases t
      · exact ⟨0, (starVec_apply_zero_eq_zero_iff L hL v _ _).not.mpr (by simp [Prod.ext_iff])⟩
      · exact ⟨1, (faceVec_apply_one_eq_zero_iff L hL v _ _).not.mpr (by simp [Prod.ext_iff])⟩
    have h2 : ∃ d, pattern L t v (v.1, v.2 + (bif t then 1 else -1), d) ≠ 0 := by
      cases t
      · exact ⟨1, (starVec_apply_one_eq_zero_iff L hL v _ _).not.mpr (by simp [Prod.ext_iff])⟩
      · exact ⟨0, (faceVec_apply_zero_eq_zero_iff L hL v _ _).not.mpr (by simp [Prod.ext_iff])⟩
    obtain ⟨d, h1⟩ := h1
    obtain ⟨d', h2⟩ := h2
    have h0 := steps_le_iff.mp (h _ h0)
    exact ⟨⟨h0.1, (steps_le_iff.mp (h _ h1)).1⟩, h0.2, (steps_le_iff.mp (h _ h2)).2⟩
  · rintro ⟨⟨h1, h1'⟩, h2, h2'⟩ e he
    obtain ⟨i, j, hij, h⟩ := eq_or_of_pattern he
    rw [h]
    rcases hij with hij | hij | hij <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij <;> cases t <;>
      simp only [cond_true, cond_false, add_zero, sub_zero, ← sub_eq_add_neg] at h1' h2' ⊢ <;>
        exact steps_le_iff.mpr ⟨by assumption, by assumption⟩

omit [NeZero L] in
/-- Integers closer than `L` are equal when they are so modulo `L`. -/
theorem eq_of_intCast_eq {i j : ℤ} (h : (i : ZMod L) = j) (hij : (i - j).natAbs < L) : i = j := by
  have h1 : (L : ℤ) ∣ i - j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).mp (by
    rw [Int.cast_sub, h, sub_self])
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h1 (by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hij))

/-- Two neighbouring residues within `m` of `x` lie within `k` of a residue that is within `m - k`
of `x`. -/
theorem exists_centre {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hL : 2 * m + 2 ≤ L) (t : Bool)
    {a x : ZMod L} (h : (a - x).valMinAbs.natAbs ≤ m)
    (h' : (a + (bif t then 1 else -1) - x).valMinAbs.natAbs ≤ m) :
    ∃ c : ZMod L, (a - c).valMinAbs.natAbs ≤ k ∧
      (a + (bif t then 1 else -1) - c).valMinAbs.natAbs ≤ k ∧ (c - x).valMinAbs.natAbs ≤ m - k := by
  set i := (a - x).valMinAbs with hi
  set j := (a + (bif t then 1 else -1) - x).valMinAbs with hj
  have hi' : (i : ZMod L) = a - x := ZMod.coe_valMinAbs _
  have hj' : (j : ZMod L) = a + (bif t then 1 else -1) - x := ZMod.coe_valMinAbs _
  have hij : j = i + (bif t then 1 else -1) := by
    refine eq_of_intCast_eq (L := L) ?_ (by cases t <;> simp only [cond_true, cond_false] <;> omega)
    rw [hj', Int.cast_add, hi']
    cases t <;> simp <;> ring
  obtain ⟨c, h1, h2, h3⟩ : ∃ c : ℤ, (i - c).natAbs ≤ k ∧ (j - c).natAbs ≤ k ∧ c.natAbs ≤ m - k :=
    ⟨max (max i j - k) (k - m), by cases t <;> simp only [cond_true, cond_false] at hij <;> omega,
      by cases t <;> simp only [cond_true, cond_false] at hij <;> omega,
      by cases t <;> simp only [cond_true, cond_false] at hij <;> omega⟩
  refine ⟨x + c, ?_, ?_, ?_⟩
  · rw [← sub_sub, ← hi', ← Int.cast_sub]
    exact (natAbs_valMinAbs_intCast_le _).trans h1
  · rw [← sub_sub, ← hj', ← Int.cast_sub]
    exact (natAbs_valMinAbs_intCast_le _).trans h2
  · rw [add_sub_cancel_left]
    exact (natAbs_valMinAbs_intCast_le _).trans h3

/-! ### Places hidden by a region -/

/-- A region of vertices hides a place when it meets every ball of `k` steps that contains the
pattern of the place. -/
def hidden (k : ℕ) (D : Set (ZMod L × ZMod L)) (t : Bool) : Set (ZMod L × ZMod L) :=
  {v | ∀ c, InBall c k (pattern L t v) → ∃ d ∈ D, steps c d ≤ k}

/-- The outside of a ball smaller than the torus hides the places whose patterns it meets, and no
others. -/
theorem hidden_outside {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hL : 2 * m + 2 ≤ L)
    (x : ZMod L × ZMod L) : hidden k {u | m < steps u x} t = meeting t {u | m < steps u x} := by
  ext v
  refine ⟨fun h => ?_, fun ⟨e, he, hu⟩ c hc => ⟨_, hu, by rw [steps_comm]; exact hc e he⟩⟩
  by_contra hv
  have hx : InBall x m (pattern L t v) := fun e he => not_lt.mp fun h' => hv ⟨e, he, h'⟩
  obtain ⟨⟨h1, h1'⟩, h2, h2'⟩ := (inBall_pattern_iff (by omega)).mp hx
  obtain ⟨a, ha, ha', hax⟩ := exists_centre hk hkm hL t h1 h1'
  obtain ⟨b, hb, hb', hbx⟩ := exists_centre hk hkm hL t h2 h2'
  obtain ⟨d, hd, hd'⟩ := h (a, b) ((inBall_pattern_iff (by omega)).mpr ⟨⟨ha, ha'⟩, hb, hb'⟩)
  have h3 := steps_triangle d (a, b) x
  have h4 : steps (a, b) x ≤ m - k := steps_le_iff.mpr ⟨hax, hbx⟩
  rw [steps_comm] at hd'
  have h5 : m < steps d x := hd
  omega

/-- All residues within `k` of the two neighbours `a` and `a + 1`, or `a` and `a - 1`, are within
`r + k` of `x` when `a` is within `r` of `x`, or one step more on one side. -/
theorem forall_centre_iff {k r : ℕ} (hk : 1 ≤ k) (hL : 2 * r + 4 * k + 2 ≤ L) (t : Bool)
    {a x : ZMod L} : (∀ c : ZMod L, (a - c).valMinAbs.natAbs ≤ k →
        (a + (bif t then 1 else -1) - c).valMinAbs.natAbs ≤ k → (c - x).valMinAbs.natAbs ≤ r + k) ↔
      ∃ i : ℤ, ((bif t then -(r : ℤ) - 1 else -r) ≤ i ∧ i ≤ bif t then (r : ℤ) else r + 1) ∧
        a = x + i := by
  constructor
  · intro h
    set i := (a - x).valMinAbs with hi
    have hi' : (i : ZMod L) = a - x := ZMod.coe_valMinAbs _
    have hiL : i.natAbs ≤ L / 2 := ZMod.natAbs_valMinAbs_le _
    refine ⟨i, ?_, by rw [hi']; ring⟩
    have key (p : ℤ) (hp : p.natAbs ≤ k) (hp' : ((bif t then 1 else -1) - p).natAbs ≤ k) :
        (i + p).natAbs ≤ r + k := by
      have h1 := h (a + p) (by
          rw [sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
          exact (natAbs_valMinAbs_intCast_le p).trans hp)
        (by
          have : a + (bif t then 1 else -1) - (a + p) =
              (((bif t then 1 else -1) - p : ℤ) : ZMod L) := by
            cases t <;> simp
          rw [this]
          exact (natAbs_valMinAbs_intCast_le _).trans hp')
      have h2 : ((a + p - x).valMinAbs : ZMod L) = (i + p : ℤ) := by
        rw [ZMod.coe_valMinAbs, Int.cast_add, hi']
        ring
      rw [← eq_of_intCast_eq h2 (by omega)]
      exact h1
    cases t
    · have h1 := key (k - 1) (by omega) (by simp only [cond_false]; omega)
      have h2 := key (-k) (by omega) (by simp only [cond_false]; omega)
      simp only [cond_false]
      omega
    · have h1 := key k (by omega) (by simp only [cond_true]; omega)
      have h2 := key (1 - k) (by omega) (by simp only [cond_true]; omega)
      simp only [cond_true]
      omega
  · rintro ⟨i, hi, rfl⟩ c hc hc'
    set p := (x + i - c).valMinAbs with hp
    set q := (x + i + (bif t then 1 else -1) - c).valMinAbs with hq
    have hp' : (p : ZMod L) = x + i - c := ZMod.coe_valMinAbs _
    have hq' : (q : ZMod L) = x + i + (bif t then 1 else -1) - c := ZMod.coe_valMinAbs _
    have hpq : q = p + (bif t then 1 else -1) := by
      refine eq_of_intCast_eq (L := L) ?_
        (by cases t <;> simp only [cond_true, cond_false] <;> omega)
      rw [hq', Int.cast_add, hp']
      cases t <;> simp <;> ring
    have h1 : c - x = (i - p : ℤ) := by
      rw [Int.cast_sub, hp']
      ring
    rw [h1]
    refine (natAbs_valMinAbs_intCast_le _).trans ?_
    cases t <;> simp only [cond_true, cond_false] at hpq hi <;> omega

/-- A ball hides a square of places. -/
theorem hidden_ball {k r : ℕ} (hk : 1 ≤ k) (hL : 2 * r + 4 * k + 2 ≤ L) (x : ZMod L × ZMod L) :
    hidden k {u | steps u x ≤ r} t =
      box x (bif t then -(r : ℤ) - 1 else -r) (bif t then (r : ℤ) else r + 1) := by
  have hself (a : ZMod L) : (a - a).valMinAbs.natAbs ≤ k ∧
      (a + (bif t then 1 else -1) - a).valMinAbs.natAbs ≤ k := by
    have h1 := natAbs_valMinAbs_one_le (L := L)
    cases t <;> simp <;> omega
  have hmeet (c : ZMod L × ZMod L) : (∃ d ∈ {u | steps u x ≤ r}, steps c d ≤ k) ↔
      steps c x ≤ r + k :=
    ⟨fun ⟨d, hd, hcd⟩ => (steps_triangle c d x).trans (by
      have : steps d x ≤ r := hd
      omega), exists_steps_between⟩
  ext v
  have h1 := forall_centre_iff hk hL t (a := v.1) (x := x.1)
  have h2 := forall_centre_iff hk hL t (a := v.2) (x := x.2)
  constructor
  · intro h
    obtain ⟨i, hi, hi'⟩ := h1.mp fun c hc hc' => (steps_le_iff.mp ((hmeet (c, v.2)).mp
      (h (c, v.2) ((inBall_pattern_iff (by omega)).mpr ⟨⟨hc, hc'⟩, hself v.2⟩)))).1
    obtain ⟨j, hj, hj'⟩ := h2.mp fun c hc hc' => (steps_le_iff.mp ((hmeet (v.1, c)).mp
      (h (v.1, c) ((inBall_pattern_iff (by omega)).mpr ⟨hself v.1, hc, hc'⟩)))).2
    exact ⟨i, j, hi, hj, Prod.ext hi' hj'⟩
  · rintro ⟨i, j, hi, hj, rfl⟩ c hc
    obtain ⟨⟨h3, h3'⟩, h4, h4'⟩ := (inBall_pattern_iff (by omega)).mp hc
    exact (hmeet c).mpr (steps_le_iff.mpr ⟨h1.mpr ⟨i, hi, rfl⟩ c.1 h3 h3',
      h2.mpr ⟨j, hj, rfl⟩ c.2 h4 h4'⟩)

/-- The places that a ball hides are joined to its centre. -/
theorem joined_hidden_ball {k r : ℕ} (hk : 1 ≤ k) (hL : 2 * r + 4 * k + 2 ≤ L)
    (x : ZMod L × ZMod L) {v : ZMod L × ZMod L} (hv : v ∈ hidden k {u | steps u x ≤ r} t) :
    Joined t (hidden k {u | steps u x ≤ r} t) v x := by
  rw [hidden_ball hk hL] at hv ⊢
  exact joined_box x (by cases t <;> simp only [cond_true, cond_false] <;> omega)
    (by cases t <;> simp only [cond_true, cond_false] <;> omega) hv

end ComplementaryLemmas.ToricSectors
