/-
Lengths of pairs of tagged cusps are positive Laurent expressions.
-/
import Canon.Lemmas.Cluster.Farey.NotchSign

/-!
# Lengths are positive Laurent expressions

The length of two tagged cusps at different places is a positive Laurent expression in the
variables and coefficients of the chart.  Turning around a notched cusp brings the other cusp
either to the far end of the dart or strictly between the two neighbours of the notched cusp
on the sides of the dart, and there its vector is a combination of their vectors.

## Main results

* `Cluster.Farey.Chart.isLaurentPos_length`: lengths are positive Laurent expressions.
-/

namespace Cluster.Farey

/-- The inverse turns around a cusp on integer vectors. -/
theorem actInt_wordPow_turn_back (n : ℕ) (v : ℤ × ℤ) :
    actInt (wordPow [.glue, .rot, .rot] n) v =
      ((-1) ^ n * v.1, (-1) ^ n * ((n : ℤ) * v.1 + v.2)) := by
  induction n with
  | zero => simp [wordPow, actInt]
  | succ n ih =>
    rw [wordPow, actInt_append, ih]
    ext <;> simp [actInt, pow_succ]
    ring

/-- For every integer there is a word of turns around a cusp which shifts by it. -/
theorem exists_actInt_shift (j : ℤ) : ∃ (w : List Move) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
    ∀ v, actInt w v = (ε * v.1, ε * (v.2 - j * v.1)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · exact ⟨wordPow (turn false) n, (-1) ^ n, neg_one_pow_eq_or ℤ n, fun v => by
      rw [Chart.actInt_wordPow_turn]; ext <;> simp; ring⟩
  · exact ⟨wordPow [.glue, .rot, .rot] n, (-1) ^ n, neg_one_pow_eq_or ℤ n, fun v => by
      rw [actInt_wordPow_turn_back]; ext <;> simp; ring⟩

/-- An integer vector off the axis is shifted onto the other axis or strictly between the two
neighbours. -/
theorem exists_shift_sector (a b : ℤ) (ha : a ≠ 0) :
    ∃ j : ℤ, b + j * a = 0 ∨ 0 < -(b + j * a) * (a + (b + j * a)) := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · refine ⟨b / -a, ?_⟩
    have h1 := Int.emod_nonneg b (show -a ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos b (show 0 < -a by omega)
    have h3 : b + b / -a * a = b % -a := by rw [Int.emod_def]; ring
    rw [h3]
    rcases h1.eq_or_lt with h | h
    · exact .inl h.symm
    · exact .inr (mul_pos_of_neg_of_neg (by omega) (by omega))
  · refine ⟨-b / a, ?_⟩
    have h1 := Int.emod_nonneg (-b) (show a ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos (-b) ha
    have h3 : b + -b / a * a = -(-b % a) := by rw [Int.emod_def]; ring
    rw [h3]
    rcases h1.eq_or_lt with h | h
    · exact .inl (by omega)
    · exact .inr (mul_pos (by omega) (by omega))

namespace Chart

variable {D L : Type*} [Field L] (C : Chart D L)

/-- The determinant of two tagged cusps has the sign of that of their integer vectors. -/
def PairSign (d : D) (p q : Tagged) : Prop :=
  C.LaurentSign (det₂ (C.vec d p) (C.vec d q)) (C.intLength d p q)

variable {C}

/-- The two cusps may be exchanged. -/
theorem PairSign.swap {d : D} {p q : Tagged} (h : C.PairSign d p q) : C.PairSign d q p := by
  rw [PairSign, intLength, det₂_swap (C.vec d p), det₂_swap (C.intVec d p)]
  exact LaurentSign.neg h

/-- A cusp may be renamed. -/
theorem PairSign.congr [Finite D] {d : D} {p p' q : Tagged} (h : C.PairSign d p q)
    (hp : SameTagged p p') : C.PairSign d p' q := by
  obtain ⟨ε, hε, m, hm, hv, hi⟩ := hp.exists_vec_eq (C := C) d
  rw [PairSign, intLength, hv, hi]
  convert (h.mul_left (.mono hm)).unit_mul hε using 1 <;> simp only [intLength, det₂] <;> ring

/-- Two cusps may be moved by a common word. -/
theorem PairSign.append {d : D} {w z v : List Move} {b c : Bool}
    (h : C.PairSign (C.dest d w) ⟨z, b⟩ ⟨v, c⟩) :
    C.PairSign d ⟨w ++ z, b⟩ ⟨w ++ v, c⟩ := by
  simp only [PairSign, intLength, vec, intVec, mult, act_append, dest_append, actInt_append]
  exact (C.laurentSign_det₂_act_iff d w).2 h

variable (C)

/-- Two plain cusps. -/
theorem pairSign_plain (d : D) (w w' : List Move) :
    C.PairSign d ⟨w, false⟩ ⟨w', false⟩ := by
  simpa [PairSign, intLength, vec, intVec, mult] using C.laurentSign_det₂_plain d w w'

include C in
/-- A word followed by its inverse may be left out. -/
theorem exists_actInt_cancel (d : D) (w v : List Move) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ x, actInt w (actInt (wordInv w ++ v) x) = (ε * (actInt v x).1, ε * (actInt v x).2) := by
  obtain ⟨-, ε, hε, m, hm, -, hi⟩ := (C.sim_append_wordInv d w).append_right v
  exact ⟨ε, hε, fun x => by simpa [actInt_append] using hi x⟩

include C in
/-- Two cusps at different places seen from a frame which ends at the second and has the first
at its other end or strictly between the two neighbours. -/
theorem exists_sector_frame (d : D) {p q : Tagged} (h : Apart p q) : ∃ u z : List Move,
    SameTagged ⟨u ++ z, p.notched⟩ p ∧ SameTagged ⟨u, q.notched⟩ q ∧
      (actInt z (0, 1)).1 ≠ 0 ∧ ((actInt z (0, 1)).2 = 0 ∨
        0 < -(actInt z (0, 1)).2 * ((actInt z (0, 1)).1 + (actInt z (0, 1)).2)) := by
  obtain ⟨η, hη, hn⟩ := C.exists_actInt_cancel d q.word p.word
  set n := actInt (wordInv q.word ++ p.word) (0, 1) with hndef
  specialize hn (0, 1)
  have hn1 : n.1 ≠ 0 := by
    intro h0
    apply h
    have := det₂_actInt q.word n (0, 1)
    rw [hn] at this
    simp only [det₂, h0] at this ⊢
    rcases hη with rfl | rfl <;> linarith
  obtain ⟨j, hj⟩ := exists_shift_sector n.1 n.2 hn1
  obtain ⟨w, ε, hε, hw⟩ := exists_actInt_shift j
  obtain ⟨ν, hν, hc⟩ := C.exists_actInt_cancel d w (wordInv q.word ++ p.word)
  specialize hc (0, 1)
  set z := actInt (wordInv w ++ (wordInv q.word ++ p.word)) (0, 1) with hz
  rw [hw, ← hndef, Prod.mk.injEq] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hz1 : z.1 = ε * ν * n.1 := by
    rcases hε with rfl | rfl <;> linarith
  have hz2 : z.2 = ε * ν * (n.2 + j * n.1) := by
    rw [hz1] at hc2
    rcases hε with rfl | rfl <;> rcases hν with rfl | rfl <;> linarith
  refine ⟨q.word ++ w, wordInv w ++ (wordInv q.word ++ p.word), ⟨?_, rfl⟩, ⟨?_, rfl⟩, ?_, ?_⟩
  · have hwz : actInt w z = (ν * n.1, ν * n.2) := by
      rw [hw]; exact Prod.ext hc1 hc2
    rw [List.append_assoc, actInt_append, actInt_append, ← hz, hwz]
    have hp : actInt p.word (0, 1) = (η * (actInt q.word n).1, η * (actInt q.word n).2) := by
      rw [hn]; rcases hη with rfl | rfl <;> simp
    have hl := actInt_linear q.word ν 0 n n
    simp only [zero_mul, add_zero] at hl
    rw [hp, hl]
    simp only [det₂]
    ring
  · rw [actInt_append, hw]
    have hl := actInt_linear q.word ε 0 (0, 1) (0, 1)
    simp only [zero_mul, add_zero, mul_zero, mul_one] at hl
    simp only [mul_zero, sub_zero, mul_one]
    rw [hl]
    simp only [det₂]
    ring
  · rw [hz1]
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> rcases hν with rfl | rfl <;> simp) hn1
  · rw [hz1, hz2]
    refine hj.imp (fun h => by rw [h, mul_zero]) fun h => ?_
    rcases hε with rfl | rfl <;> rcases hν with rfl | rfl <;> nlinarith

/-- A cusp of one kind with a notched cusp, if it is known with every plain cusp. -/
theorem pairSign_notched [Finite D] (hrot : ∀ e, C.rot e ≠ e) {b : Bool}
    (hb : ∀ (e : D) (r : Tagged) (v : List Move), r.notched = b → Apart r ⟨v, false⟩ →
      C.PairSign e r ⟨v, false⟩)
    (d : D) {p q : Tagged} (hp : p.notched = b) (hq : q.notched = true) (h : Apart p q) :
    C.PairSign d p q := by
  obtain ⟨u, z, hp', hq', hz1, hz2⟩ := C.exists_sector_frame d h
  rw [hp] at hp'
  rw [hq] at hq'
  suffices key : C.PairSign (C.dest d u) ⟨z, b⟩ ⟨[], true⟩ by
    have h1 := key.append (d := d) (w := u)
    rw [List.append_nil] at h1
    exact ((h1.congr hp').swap.congr hq').swap
  set e := C.dest d u
  by_cases h2 : (actInt z (0, 1)).2 = 0
  · refine PairSign.congr (p := ⟨[.glue], b⟩) ?_ ⟨by simp [actInt, det₂, h2], rfl⟩
    cases b with
    | false =>
      simpa [PairSign, intLength, vec, intVec, mult, act, actInt, dest, det₂] using
        (C.laurentSign_det₂_notch_neighbour e).neg
    | true =>
      simpa [PairSign, intLength, vec, intVec, mult, act, actInt, dest] using
        C.laurentSign_det₂_notch_edge hrot e
  · have hs := hz2.resolve_left h2
    have h₀ : C.PairSign e ⟨z, b⟩ ⟨[.glue], false⟩ :=
      hb e _ _ rfl (by simpa [Apart, actInt, det₂] using h2)
    have h₁ : C.PairSign e ⟨z, b⟩ ⟨[.rot], false⟩ := hb e _ _ rfl fun h0 => by
      simp [actInt, det₂] at h0
      rw [h0, mul_zero] at hs
      exact hs.false
    have hμ := C.mult_pos e ⟨z, b⟩
    refine C.laurentSign_det₂_notch_of_sector e _ _ h₀ h₁ ?_
    rw [C.intVec_eq]
    nlinarith [mul_pos (mul_pos hμ hμ) hs]

/-- The determinant of two tagged cusps at different places has the sign of that of their
integer vectors. -/
theorem pairSign [Finite D] (hrot : ∀ e, C.rot e ≠ e) (d : D) {p q : Tagged} (h : Apart p q) :
    C.PairSign d p q := by
  have h1 : ∀ (e : D) (r s : Tagged), r.notched = false → Apart r s → C.PairSign e r s := by
    rintro e ⟨w, b⟩ ⟨v, c⟩ (rfl : b = false) hrs
    cases c with
    | false => exact C.pairSign_plain e w v
    | true =>
      refine C.pairSign_notched hrot ?_ e rfl rfl hrs
      rintro e' ⟨w', b'⟩ v' (rfl : b' = false) -
      exact C.pairSign_plain e' w' v'
  cases hp : p.notched with
  | false => exact h1 d p q hp h
  | true =>
    cases hq : q.notched with
    | false => exact (h1 d q p hq h.symm).swap
    | true =>
      exact C.pairSign_notched hrot (fun e r v _ hrv => (h1 e _ r rfl hrv.symm).swap) d hp hq h

/-- The length of two tagged cusps at different places is a positive Laurent expression. -/
theorem isLaurentPos_length [Finite D] (hrot : ∀ e, C.rot e ≠ e) (d : D) {p q : Tagged}
    (h : Apart p q) : C.IsLaurentPos (C.length d p q) :=
  ((C.pairSign hrot d h).mul_left (.x d)).sign_mul (C.intLength_ne_zero h)

end Chart

end Cluster.Farey
