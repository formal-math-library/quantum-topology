/-
The letters for the crossings on the rim of a disc, and the pictures of a disc.
-/
import Canon.JonesUnknot.Proofs.Halves.TurnedGrowth

/-!
# Words of crossings and pictures of discs

A disc of a diagram grows when crossings are added on its rim, and each of them is a letter: the
place on the rim, the number of arcs that it meets, and its label.  A disc has several pictures: its
crossings may be changed, it may be seen from the other side, and its rim may be read from any
place.  A letter on a picture of a disc is a letter on the disc itself, and leads to a picture of
the disc that arises.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.act`: the disc with the crossing that a letter stands for.
* `RefinedNotions.JonesUnknot.Disc.turn`: the pictures of a disc.

## Main results

* `RefinedNotions.JonesUnknot.Disc.turn_turn`: the pictures of a picture.
* `RefinedNotions.JonesUnknot.Disc.turn_act`: the letters on a picture.
-/

namespace RefinedNotions.JonesUnknot.Disc

/-- The disc with one more crossing.  The letter `6 * p + 2 * (r - 1) + b` stands for a crossing
that meets the disc in the `r` arcs from the place `p` of its rim on; `b` is the label of the new
crossing. -/
def act (A : Disc) (i : ℕ) : Disc := (A.rotate (i / 6)).attach (i % 6 / 2 + 1) (i % 2 == 1)

/-- The disc with changed crossings if `e` holds, then seen from the other side if `f` holds. -/
def picture (A : Disc) (f e : Bool) : Disc :=
  let B := bif e then A.mirror else A
  bif f then B.turnOver else B

/-- One of the pictures of a disc.  If `s = 4 * o + 2 * f + e`, all crossings are changed if
`e = 1`, then the disc is turned over if `f = 1`, then its rim is read from the place `o`. -/
def turn (A : Disc) (s : ℕ) : Disc := (A.picture (s / 2 % 2 == 1) (s % 2 == 1)).rotate (s / 4)

/-- The picture `s'` of the picture `s` of a disc with `m` arcs on its rim. -/
def turnMul (m s s' : ℕ) : ℕ :=
  4 * (((bif s' / 2 % 2 == 1 then m - s / 4 % m else s / 4) + s' / 4) % m) +
    ((s % 4) ^^^ (s' % 4))

/-- The letter that a letter on the picture `s` stands for on the disc itself. -/
def turnedLetter (m s i : ℕ) : ℕ :=
  bif s / 2 % 2 == 1 then
    6 * ((2 * m - (s / 4 + i / 6) % m - (i % 6 / 2 + 1)) % m) +
      ((i % 6) ^^^ ((s % 2) ^^^ ((i % 6 / 2 + 1) % 2)))
  else 6 * ((s / 4 + i / 6) % m) + ((i % 6) ^^^ (s % 2))

/-- The picture that is left when the letter `i` has been read on the picture `s`. -/
def turnAfter (m s i : ℕ) : ℕ :=
  bif s / 2 % 2 == 1 then 4 * (m - (i % 6 / 2 + 1)) + s % 4 else s % 4

variable {A B : Disc}

/-- The crossings may be changed before or after the disc is turned over. -/
theorem mirror_turnOver (A : Disc) : A.turnOver.mirror = A.mirror.turnOver := rfl

theorem picture_picture (A : Disc) (f e f' e' : Bool) :
    (A.picture f e).picture f' e' = A.picture (f ^^ f') (e ^^ e') := by
  cases f <;> cases e <;> cases f' <;> cases e' <;>
    simp [picture, mirror_turnOver, mirror_mirror, turnOver_turnOver]

theorem length_rim_picture (A : Disc) (f e : Bool) :
    (A.picture f e).rim.length = A.rim.length := by
  cases f <;> cases e <;> simp [picture, length_rim_mirror, length_rim_turnOver]

theorem picture_rotate (A : Disc) (f e : Bool) (p : ℕ) : (A.rotate p).picture f e =
    (A.picture f e).rotate (bif f then A.rim.length - p % A.rim.length else p) := by
  cases f <;> cases e <;> simp [picture, mirror_rotate, turnOver_rotate, length_rim_mirror]

theorem rotate_mod (A : Disc) (p : ℕ) : A.rotate (p % A.rim.length) = A.rotate p := by
  rw [rotate, List.rotate_mod, rotate]

/-- The pictures of a picture of a disc are pictures of the disc. -/
theorem turn_turn (A : Disc) (s s' : ℕ) :
    (A.turn s).turn s' = A.turn (turnMul A.rim.length s s') := by
  have key : ∀ a < 4, ∀ b < 4, (a ^^^ b) < 4 ∧
      ((a ^^^ b) / 2 % 2 == 1) = ((a / 2 % 2 == 1) ^^ (b / 2 % 2 == 1)) ∧
      ((a ^^^ b) % 2 == 1) = ((a % 2 == 1) ^^ (b % 2 == 1)) := by decide
  obtain ⟨h1, h2, h3⟩ := key (s % 4) (Nat.mod_lt _ four_pos) (s' % 4) (Nat.mod_lt _ four_pos)
  have e1 : ∀ s : ℕ, s % 4 / 2 % 2 = s / 2 % 2 := fun s => by omega
  have e2 : ∀ s : ℕ, s % 4 % 2 = s % 2 := fun s => by lia
  rw [e1, e1] at h2
  rw [e2, e2] at h3
  rw [turn, turn, turn, picture_rotate, picture_picture, rotate_rotate, turnMul]
  generalize s % 4 ^^^ s' % 4 = x at *
  have e3 : ∀ q, (4 * q + x) / 2 % 2 = x / 2 % 2 ∧ (4 * q + x) % 2 = x % 2 ∧ (4 * q + x) / 4 = q :=
    fun q => by omega
  rw [(e3 _).1, (e3 _).2.1, (e3 _).2.2, h2, h3, length_rim_picture]
  conv_rhs => rw [← A.length_rim_picture _ _, rotate_mod]
  rw [length_rim_picture]

/-- **A letter on a picture of a disc is a letter on the disc.**  It leads to a picture of the disc
that arises. -/
theorem turn_act (hA : A.IsWellFormed) (h3 : 3 ≤ A.rim.length) (s i : ℕ) :
    (A.turn s).act i ≈
      (A.act (turnedLetter A.rim.length s i)).turn (turnAfter A.rim.length s i) := by
  obtain ⟨r, hr⟩ : ∃ r, i % 6 / 2 + 1 = r := ⟨_, rfl⟩
  have hr0 : 0 < r := by lia
  have hr4 : r < 4 := by lia
  have hm : 0 < A.rim.length := by omega
  -- the label of a letter, with changed crossings
  have hlet : ∀ p x : ℕ, x < 2 → (6 * p + (i % 6 ^^^ x)) / 6 = p ∧
      (6 * p + (i % 6 ^^^ x)) % 6 / 2 + 1 = r ∧
      ((6 * p + (i % 6 ^^^ x)) % 2 == 1) = ((i % 2 == 1) ^^ (x == 1)) := by
    intro p x hx
    have key : ∀ a < 6, ∀ x < 2, (a ^^^ x) < 6 ∧ (a ^^^ x) / 2 = a / 2 ∧
        ((a ^^^ x) % 2 == 1) = ((a % 2 == 1) ^^ (x == 1)) := by decide
    obtain ⟨h1, h2, h4⟩ := key (i % 6) (Nat.mod_lt _ (by norm_num)) x hx
    have e : i % 6 % 2 = i % 2 := by lia
    rw [e] at h4
    generalize i % 6 ^^^ x = y at *
    refine ⟨by lia, by lia, ?_⟩
    rw [← h4]
    congr 1
    lia
  have hmir : ∀ (p : ℕ) (e b : Bool), ((A.rotate p).attach r (b ^^ e)).picture false e =
      ((A.picture false e).rotate p).attach r b := by
    intro p e b
    cases e
    · simp [picture]
    · simp [picture, mirror_attach, mirror_rotate]
  have hmod : ∀ e p, (A.picture false e).rotate (p % A.rim.length) =
      (A.picture false e).rotate p := fun e p => by
    conv_lhs => rw [← A.length_rim_picture false e, rotate_mod]
  have hturn : ∀ (X : Disc) (q : ℕ),
      X.turn (4 * q + s % 4) = (X.picture (s / 2 % 2 == 1) (s % 2 == 1)).rotate q := by
    intro X q
    rw [turn, show (4 * q + s % 4) / 2 % 2 = s / 2 % 2 by lia,
      show (4 * q + s % 4) % 2 = s % 2 by lia, show (4 * q + s % 4) / 4 = q by lia]
  have hx : s % 2 < 2 := Nat.mod_lt _ two_pos
  rw [turn, act, turnedLetter, turnAfter, hr, rotate_rotate]
  cases hf : s / 2 % 2 == 1
  · obtain ⟨h1, h2, h5⟩ := hlet ((s / 4 + i / 6) % A.rim.length) (s % 2) hx
    have h6 := hturn ((A.rotate ((s / 4 + i / 6) % A.rim.length)).attach r
      ((i % 2 == 1) ^^ (s % 2 == 1))) 0
    rw [hf, mul_zero, zero_add] at h6
    rw [cond_false, cond_false, act, h1, h2, h5, h6, hmir, hmod, rotate_eq_self _ (dvd_zero _)]
  · have hx' : ((s % 2) ^^^ (r % 2)) < 2 ∧ ((s % 2) ^^^ (r % 2) == 1) =
        ((s % 2 == 1) ^^ decide (r % 2 = 1)) := by
      have key : ∀ a < 2, ∀ b < 2, (a ^^^ b) < 2 ∧
          ((a ^^^ b) == 1) = ((a == 1) ^^ decide (b = 1)) := by decide
      exact key _ hx _ (Nat.mod_lt _ two_pos)
    obtain ⟨N, hN⟩ : ∃ N, (s / 4 + i / 6) % A.rim.length = N := ⟨_, rfl⟩
    have hN' : N < A.rim.length := hN ▸ Nat.mod_lt _ hm
    obtain ⟨P, hP⟩ : ∃ P, (2 * A.rim.length - N - r) % A.rim.length = P := ⟨_, rfl⟩
    have hP' : P < A.rim.length := hP ▸ Nat.mod_lt _ hm
    obtain ⟨h1, h2, h5⟩ := hlet P _ hx'.1
    have hY : (A.picture false (s % 2 == 1)).IsWellFormed := by
      cases s % 2 == 1
      · exact hA
      · exact hA.mirror
    have hl := A.length_rim_picture false (s % 2 == 1)
    have h6 := turnOver_attach (r := r) (hY.rotate P) hr0 hr4 (by rw [length_rim_rotate, hl]; lia)
      ((i % 2 == 1) ^^ decide (r % 2 = 1))
    rw [← hmir, length_rim_rotate, turnOver_rotate, rotate_rotate, hl, Bool.xor_assoc,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.xor_comm (decide _)] at h6
    have h7 := rotate_equiv h6 (A.rim.length - r)
    rw [rotate_rotate, rotate_eq_self (p := 4 - r + (A.rim.length - r)) _ (by
      rw [length_rim_attach, length_rim_rotate, length_rim_turnOver, hl])] at h7
    rw [cond_true, cond_true, hN, hP, act, h1, h2, h5, hx'.2, hturn, hf]
    refine Setoid.symm (Setoid.trans h7 ?_)
    have h8 : (A.rim.length - P % A.rim.length + (A.rim.length - r)) % A.rim.length =
        (s / 4 + i / 6) % A.rim.length := by
      rw [Nat.mod_eq_of_lt hP', hN]
      rcases lt_or_ge (2 * A.rim.length - N - r) A.rim.length with h9 | h9
      · rw [Nat.mod_eq_of_lt h9] at hP
        rw [show A.rim.length - P + (A.rim.length - r) = N by lia, Nat.mod_eq_of_lt hN']
      · rw [Nat.mod_eq_sub_mod h9, Nat.mod_eq_of_lt (by lia)] at hP
        rw [show A.rim.length - P + (A.rim.length - r) = N + A.rim.length by lia,
          Nat.add_mod_right, Nat.mod_eq_of_lt hN']
    have h9 : ∀ p q : ℕ, p % A.rim.length = q % A.rim.length →
        (A.picture false (s % 2 == 1)).turnOver.rotate p =
          (A.picture false (s % 2 == 1)).turnOver.rotate q := fun p q h => by
      rw [← rotate_mod, length_rim_turnOver, hl, h]
      conv_rhs => rw [← rotate_mod, length_rim_turnOver, hl]
    rw [h9 _ _ h8]
    exact Setoid.refl _

/-- Discs can take each other's place exactly when their pictures can. -/
theorem turn_equiv_turn_iff (s : ℕ) : A.turn s ≈ B.turn s ↔ A ≈ B := by
  have hrot : ∀ {A B : Disc} {p : ℕ}, A.rotate p ≈ B.rotate p → A ≈ B := fun {A B p} h => by
    have hl : A.rim.length = B.rim.length := by simpa only [length_rim_rotate] using h.1
    have h1 := rotate_equiv h (A.rim.length - p % A.rim.length)
    rw [rotate_rotate, rotate_rotate, rotate_add_sub_mod, hl, rotate_add_sub_mod] at h1
    exact h1
  have hpic : ∀ {A B : Disc} (f e : Bool), A ≈ B → A.picture f e ≈ B.picture f e := by
    intro A B f e h
    cases f <;> cases e
    · exact h
    · exact mirror_equiv h
    · exact turnOver_equiv h
    · exact turnOver_equiv (mirror_equiv h)
  refine ⟨fun h => ?_, fun h => rotate_equiv (hpic _ _ h) _⟩
  have h1 := hpic (s / 2 % 2 == 1) (s % 2 == 1) (hrot (A := A.picture _ _) (B := B.picture _ _) h)
  rw [picture_picture, picture_picture, Bool.xor_self, Bool.xor_self] at h1
  exact h1

/-- A disc shrinks exactly when its pictures do. -/
theorem shrinks_turn_iff (s : ℕ) : (A.turn s).Shrinks ↔ A.Shrinks := by
  have hpic : ∀ {A : Disc} (f e : Bool), A.Shrinks → (A.picture f e).Shrinks := by
    intro A f e h
    cases f <;> cases e
    · exact h
    · exact h.mirror
    · exact h.turnOver
    · exact h.mirror.turnOver
  refine ⟨fun h => ?_, fun h => (hpic _ _ h).rotate _⟩
  have h1 := h.rotate ((A.turn s).rim.length - s / 4 % (A.turn s).rim.length)
  rw [turn, length_rim_rotate, rotate_rotate, rotate_add_sub_mod] at h1
  have h2 := hpic (s / 2 % 2 == 1) (s % 2 == 1) h1
  rw [picture_picture, Bool.xor_self, Bool.xor_self] at h2
  exact h2

end RefinedNotions.JonesUnknot.Disc
