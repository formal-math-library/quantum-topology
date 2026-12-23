/-
Sides of chords and the order of crossings.
-/
import Canon.Lemmas.FareySet.Unicorn.Basic

/-!
# Sides and the order of crossings

When two chords that do not cross each other cross a third one, the one which is crossed first
has the other on its far side. Hence the order is the same along any chord which starts on the
near side of the first.

* `FareySet.Placement.opp_of_pos_lt`, `pos_lt_transfer`, `pos_swap_lt_iff`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- Crossing ignores the order of the ends of the first chord. -/
theorem cr_swap_left {s t : C × C} : Cr s.swap t ↔ Cr s t := by
  show Crosses s(s.2, s.1) _ ↔ _
  rw [Sym2.eq_swap (a := s.2)]

/-- Crossing ignores the order of the ends of the second chord. -/
theorem cr_swap_right {s t : C × C} : Cr s t.swap ↔ Cr s t := by
  show Crosses _ s(t.2, t.1) ↔ _
  rw [Sym2.eq_swap (a := t.2)]

namespace Placement

variable (P : Placement G C)

/-- The two points `x` and `y` are strictly on one side of the chord. -/
theorem det_mul_pos_iff {J : C × C} {x y : C} :
    0 < P.det J.1 J.2 x * P.det J.1 J.2 y ↔
      (sbtw J.1 x J.2 ∧ sbtw J.1 y J.2) ∨ (sbtw J.2 x J.1 ∧ sbtw J.2 y J.1) := by
  rw [mul_pos_iff, P.det_pos_iff, P.det_pos_iff, P.det_neg_iff, P.det_neg_iff]
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw J.1
  simp only [hL]
  grind

/-- Reversing a chord reverses the order along it. -/
theorem pos_swap (s t : C × C) : P.pos s.swap t = (P.pos s t)⁻¹ := by
  simp [pos]

/-- Reversing a chord reverses the order of crossings along it. -/
theorem pos_swap_lt_iff {s t u : C × C} (ht : Cr s t) (hu : Cr s u) :
    P.pos s.swap t < P.pos s.swap u ↔ P.pos s u < P.pos s t := by
  rw [pos_swap, pos_swap, inv_lt_inv₀ (P.pos_pos ht) (P.pos_pos hu)]

/-- Of two chords crossing `A` which do not cross each other, the second lies on the far side of
the first. -/
theorem opp_of_pos_lt {A H J : C × C} (hH : Cr A H) (hJ : Cr A J) (hn : ¬ Cr H J)
    (hlt : P.pos A H < P.pos A J) :
    P.det H.1 H.2 A.1 * P.det H.1 H.2 J.1 ≤ 0 ∧ P.det H.1 H.2 A.1 * P.det H.1 H.2 J.2 ≤ 0 := by
  have hX : P.side H (P.meet J A) * P.det H.1 H.2 A.1 < 0 := by
    rw [← P.meet_comm hJ]
    exact not_le.1 fun h => ((P.side_meet_nonneg_iff hJ hH).1 h).not_gt hlt
  rw [side_meet] at hX
  have hA := abs_pos.2 (P.det_right_ne_zero hJ)
  have hB := abs_pos.2 (P.det_left_ne_zero hJ)
  have hn' : 0 ≤ P.det H.1 H.2 J.1 * P.det H.1 H.2 J.2 := not_lt.1 fun h => hn (P.cr_iff.2 h)
  set d := P.det H.1 H.2 A.1
  set x := P.det H.1 H.2 J.1
  set y := P.det H.1 H.2 J.2
  have hsum : |P.det A.1 A.2 J.2| * (d * x) + |P.det A.1 A.2 J.1| * (d * y) < 0 := by linarith
  have hxy : 0 ≤ (d * x) * (d * y) := by
    have := mul_nonneg (mul_self_nonneg d) hn'
    linarith
  refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · have := mul_pos hA h
    have := mul_nonneg hB.le (nonneg_of_mul_nonneg_right hxy h)
    linarith
  · have := mul_pos hB h
    have := mul_nonneg hA.le (nonneg_of_mul_nonneg_left hxy h)
    linarith

/-- The order of two crossings is the same along a chord starting on the near side. -/
theorem pos_lt_transfer {A A' H J : C × C} (hH : Cr A H) (hJ : Cr A J) (hJ' : Cr A' J)
    (hn : ¬ Cr H J) (hlt : P.pos A H < P.pos A J)
    (hside : 0 < P.det H.1 H.2 A.1 * P.det H.1 H.2 A'.1) :
    Cr A' H ∧ P.pos A' H < P.pos A' J := by
  obtain ⟨h1, h2⟩ := P.opp_of_pos_lt hH hJ hn hlt
  have hH0 : H.1 ≠ H.2 := by simpa using hH.not_isDiag_right
  have hJ0 : J.1 ≠ J.2 := by simpa using hJ.not_isDiag_right
  have hd := P.det_left_ne_zero hH.symm
  -- the far chord is strictly on the far side somewhere
  have hne : P.det H.1 H.2 J.1 ≠ 0 ∨ P.det H.1 H.2 J.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨k1, k2⟩ := hc
    have e1 := P.det_eq_zero_iff.1 k1
    have e2 := P.det_eq_zero_iff.1 k2
    have e : P.pos A H = P.pos A J := by
      rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
        first
          | exact absurd e1 hH0
          | exact absurd e2 hH0
          | exact absurd (e1.symm.trans e2) hJ0
          | (simp only [pos, ← e1, ← e2]
             try rw [P.det_swap H.2 H.1 A.1, P.det_swap H.2 H.1 A.2, abs_neg, abs_neg])
    exact hlt.ne e
  have hA := abs_pos.2 (P.det_right_ne_zero hJ')
  have hB := abs_pos.2 (P.det_left_ne_zero hJ')
  set d := P.det H.1 H.2 A.1
  set d' := P.det H.1 H.2 A'.1
  set x := P.det H.1 H.2 J.1
  set y := P.det H.1 H.2 J.2
  have hX : P.side H (P.meet A' J) * d < 0 := by
    rw [P.meet_comm hJ', side_meet]
    have k1 := mul_nonpos_of_nonneg_of_nonpos hA.le h1
    have k2 := mul_nonpos_of_nonneg_of_nonpos hB.le h2
    rcases hne with hne | hne
    · have := mul_neg_of_pos_of_neg hA (lt_of_le_of_ne h1 (mul_ne_zero hd hne))
      linarith
    · have := mul_neg_of_pos_of_neg hB (lt_of_le_of_ne h2 (mul_ne_zero hd hne))
      linarith
  have hX' : P.side H (P.meet A' J) * d' < 0 := by
    have h3 : (P.side H (P.meet A' J) * d') * (d * d) < 0 := by
      have := mul_neg_of_neg_of_pos hX hside
      linarith
    exact neg_of_mul_neg_left h3 (mul_self_nonneg d)
  have hd' : d' ≠ 0 := right_ne_zero_of_mul hside.ne'
  have hH' : Cr A' H := by
    refine (P.cr_iff.2 ?_).symm
    rw [side_meet] at hX'
    have hB' := abs_pos.2 (P.det_left_ne_zero hJ'.symm)
    have := mul_pos (abs_pos.2 (P.det_right_ne_zero hJ'.symm)) (mul_self_pos.2 hd')
    refine neg_of_mul_neg_right (a := |P.det J.1 J.2 A'.1|) ?_ hB'.le
    linarith
  exact ⟨hH', not_le.1 fun h => ((P.side_meet_nonneg_iff hJ' hH').2 h).not_gt hX'⟩

/-- The special case of a common first end. -/
theorem pos_lt_transfer_of_eq {A A' H J : C × C} (hH : Cr A H) (hJ : Cr A J) (hJ' : Cr A' J)
    (hn : ¬ Cr H J) (hlt : P.pos A H < P.pos A J) (he : A'.1 = A.1) :
    Cr A' H ∧ P.pos A' H < P.pos A' J :=
  P.pos_lt_transfer hH hJ hJ' hn hlt
    (by rw [he]; exact mul_self_pos.2 (P.det_left_ne_zero hH.symm))

end Placement

end FareySet
