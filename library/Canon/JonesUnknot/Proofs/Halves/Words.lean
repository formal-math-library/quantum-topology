/-
Words of letters that add crossings to a disc, and relations between them.
-/
import Canon.JonesUnknot.Proofs.Halves.Letters

/-!
# Words of letters on a disc

A word of letters adds crossings on the rim of a disc, one after the other.  Different words may
make the same disc of every disc: two crossings may be added in either order, or a strand may pass
over the disc.

## Main definitions

* `RefinedNotions.JonesUnknot.Relates`: two words that make equivalent discs of a disc, up to a picture
  of one of them.
* `RefinedNotions.JonesUnknot.IsRelation`: two words that do so on every disc with a given number of
  arcs on its rim.

## Main results

* `RefinedNotions.JonesUnknot.Draws.size_eq`: discs that replace each other have equally many
  crossings.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.exists_equiv_turn`: the pictures of a grown disc are
  equivalent to grown discs.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- In diagrams with the least number of crossings only discs with equally many crossings replace
each other. -/
theorem Draws.size_eq {K} {A A' B : Disc} (h : Draws K A B) (h' : Draws K A' B) :
    A.size = A'.size := by
  obtain ⟨P, o, φ, ψ, hP, hA, hmin⟩ := h
  obtain ⟨P', o', φ', ψ', hP', hA', hmin'⟩ := h'
  have h1 := (hmin _ _ hP').1
  have h2 := (hmin' _ _ hP).1
  rw [hA.card, hA'.card] at h1 h2
  omega

namespace Disc

variable {A B : Disc}

/-- All pictures of a disc have the same number of crossings. -/
theorem size_turn (A : Disc) (s : ℕ) : (A.turn s).size = A.size := by
  unfold turn picture
  cases s % 2 == 1 <;> cases s / 2 % 2 == 1 <;> rfl

/-- All pictures of a disc have the same number of arcs on their rims. -/
theorem length_rim_turn (A : Disc) (s : ℕ) : (A.turn s).rim.length = A.rim.length := by
  rw [turn, length_rim_rotate, length_rim_picture]

/-- A picture with its rim turned. -/
theorem turn_four_mul (A : Disc) (p : ℕ) : A.turn (4 * p) = A.rotate p := by
  simp [turn, picture, show 4 * p % 2 = 0 by lia, show 4 * p / 2 % 2 = 0 by lia]

/-- Each picture of a disc has the disc as one of its pictures. -/
theorem exists_turn_turn {m : ℕ} (hm : 0 < m) (s : ℕ) :
    ∃ s', ∀ A : Disc, A.rim.length = m → (A.turn s).turn s' = A := by
  have key : ∀ o, (o + (m - o % m)) % m = 0 := fun o => by
    have h1 := Nat.mod_lt o hm
    have h2 : o + (m - o % m) = m * (o / m) + m := by
      have := Nat.div_add_mod o m
      omega
    rw [h2, Nat.add_mod_right, Nat.mul_mod_right]
  obtain ⟨s', h⟩ : ∃ s', turnMul m s s' = 4 * 0 := by
    rcases Nat.mod_two_eq_zero_or_one (s / 2) with h | h
    · refine ⟨4 * (m - s / 4 % m) + s % 4, ?_⟩
      have h2 : (4 * (m - s / 4 % m) + s % 4) / 2 % 2 = 0 := by omega
      have h3 : (4 * (m - s / 4 % m) + s % 4) / 4 = m - s / 4 % m := by omega
      simp [turnMul, h2, h3, key]
    · refine ⟨s, ?_⟩
      simp [turnMul, h, add_comm (m - s / 4 % m), key]
  refine ⟨s', fun A hA => ?_⟩
  rw [turn_turn, hA, h, turn_four_mul, rotate, List.rotate_zero]

/-- The pictures of a well-formed code are well-formed. -/
theorem IsWellFormed.turn (h : A.IsWellFormed) (s : ℕ) : (A.turn s).IsWellFormed := by
  unfold Disc.turn picture
  cases s % 2 == 1 <;> cases s / 2 % 2 == 1
  exacts [h.rotate _, h.turnOver.rotate _, h.mirror.rotate _, h.mirror.turnOver.rotate _]

/-- The bound for the arcs on the rim of a grown disc may be raised. -/
theorem IsGrown.mono {m m' : ℕ} (h : A.IsGrown m) (hm : m ≤ m') : A.IsGrown m' := by
  induction h with
  | single b => exact .single b
  | rotate _ p ih => exact ih.rotate p
  | attach _ h0 h4 hr b hl ih => exact ih.attach h0 h4 hr b (hl.trans hm)

/-- A grown disc is still one when its crossings are changed. -/
theorem IsGrown.mirror {m : ℕ} (h : A.IsGrown m) : A.mirror.IsGrown m := by
  induction h with
  | single b => exact IsGrown.single (!b)
  | rotate _ p ih => exact ih.rotate p
  | attach _ h0 h4 hr b hm ih =>
    rw [mirror_attach]
    exact ih.attach h0 h4 hr _ (by
      rw [length_rim_attach] at hm ⊢
      exact hm)

/-- A grown disc that is turned over is equivalent to a grown disc. -/
theorem IsGrown.exists_equiv_turnOver {m : ℕ} (h : A.IsGrown m) :
    ∃ B : Disc, B.IsGrown m ∧ A.turnOver ≈ B := by
  induction h with
  | single b => exact ⟨_, (IsGrown.single (!b)).rotate 1, Setoid.refl _⟩
  | @rotate A _ p ih =>
    obtain ⟨B, hB, h⟩ := ih
    exact ⟨_, hB.rotate _, by rw [turnOver_rotate]; exact rotate_equiv h _⟩
  | @attach A h r h0 h4 hr b hm ih =>
    obtain ⟨B, hB, h'⟩ := ih
    have hl : B.rim.length = A.rim.length := by rw [← h'.1, length_rim_turnOver]
    have h1 := attach_equiv (h.isWellFormed.turnOver.rotate _) (hB.isWellFormed.rotate _)
      (rotate_equiv h' (A.rim.length - r)) h0 h4
      (by rw [length_rim_rotate, length_rim_turnOver]; exact hr.le) (b ^^ decide (r % 2 = 1))
    refine ⟨_, ((hB.rotate (A.rim.length - r)).attach h0 h4 (by rwa [length_rim_rotate, hl])
      (b ^^ decide (r % 2 = 1)) ?_).rotate (4 - r),
        Setoid.trans (turnOver_attach h.isWellFormed h0 h4 hr.le b) (rotate_equiv h1 _)⟩
    rw [length_rim_attach] at hm ⊢
    rwa [length_rim_rotate, hl]

/-- A picture of a grown disc is equivalent to a grown disc. -/
theorem IsGrown.exists_equiv_turn {m : ℕ} (h : A.IsGrown m) (s : ℕ) :
    ∃ B : Disc, B.IsGrown m ∧ A.turn s ≈ B := by
  obtain ⟨B, hB, h'⟩ : ∃ B : Disc, B.IsGrown m ∧ A.picture (s / 2 % 2 == 1) (s % 2 == 1) ≈ B := by
    unfold picture
    cases s / 2 % 2 == 1 <;> cases s % 2 == 1
    exacts [⟨A, h, Setoid.refl _⟩, ⟨_, h.mirror, Setoid.refl _⟩, h.exists_equiv_turnOver,
      h.mirror.exists_equiv_turnOver]
  exact ⟨_, hB.rotate _, rotate_equiv h' _⟩

/-- A well-formed code with one more crossing is well-formed. -/
theorem IsWellFormed.act (h : A.IsWellFormed) (i : ℕ) : (A.act i).IsWellFormed :=
  (h.rotate _).attach (by omega) _

/-- A well-formed code with more crossings is well-formed. -/
theorem IsWellFormed.foldl : ∀ (w : List ℕ) {A : Disc}, A.IsWellFormed →
    (w.foldl Disc.act A).IsWellFormed
  | [], _, h => h
  | i :: w, _, h => IsWellFormed.foldl w (h.act i)

/-- The number of arcs on the rim after a letter. -/
theorem length_rim_act (h3 : 3 ≤ A.rim.length) (i : ℕ) :
    (A.act i).rim.length = A.rim.length + 2 - 2 * (i % 6 / 2) := by
  rw [act, length_rim_attach, length_rim_rotate]
  lia

/-- Equivalent discs stay so when the same letter is read on them. -/
theorem act_equiv (hA : A.IsWellFormed) (hB : B.IsWellFormed) (h : A ≈ B) (h3 : 3 ≤ A.rim.length)
    (i : ℕ) : A.act i ≈ B.act i :=
  attach_equiv (hA.rotate _) (hB.rotate _) (rotate_equiv h _) (by lia) (by lia)
    (by rw [length_rim_rotate]; lia) _

/-- A disc that is no part of a least diagram stays so when a letter is read on it. -/
theorem Shrinks.act (h : A.Shrinks) (hA : A.IsWellFormed) (h3 : 3 ≤ A.rim.length) (i : ℕ) :
    (A.act i).Shrinks :=
  (h.rotate _).attach (hA.rotate _) (by lia) (by rw [length_rim_rotate]; lia) _

/-- Each crossing on the rim is added by a letter. -/
theorem exists_attach_eq_act (A : Disc) {r : ℕ} (h0 : 0 < r) (h4 : r < 4) (b : Bool) :
    ∃ i < 6, A.attach r b = A.act i := by
  refine ⟨2 * (r - 1) + b.toNat, ?_⟩
  interval_cases r <;> cases b <;> simp [act, rotate]

/-- The number of arcs that a letter joins is the same on every picture. -/
theorem turnedLetter_mod_div (m s i : ℕ) : turnedLetter m s i % 6 / 2 = i % 6 / 2 := by
  have key : ∀ a < 6, ∀ e < 2, ∀ o, (6 * o + (a ^^^ e)) % 6 / 2 = a / 2 := fun a ha e he o => by
    have : ∀ a < 6, ∀ e < 2, (a ^^^ e) < 6 ∧ (a ^^^ e) / 2 = a / 2 := by decide
    have := this a ha e he
    omega
  have h2 : ∀ a < 2, ∀ b < 2, (a ^^^ b) < 2 := by decide
  unfold turnedLetter
  cases s / 2 % 2 == 1
  · exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ two_pos) _
  · exact key _ (Nat.mod_lt _ (by norm_num)) _
      (h2 _ (Nat.mod_lt _ two_pos) _ (Nat.mod_lt _ two_pos)) _

/-- Letters on a picture stand for letters on the disc. -/
theorem turnedLetter_lt {m : ℕ} (hm : 0 < m) (s i : ℕ) : turnedLetter m s i < 6 * m := by
  have key : ∀ a < 6, ∀ e < 2, ∀ o, 6 * (o % m) + (a ^^^ e) < 6 * m := fun a ha e he o => by
    have : ∀ a < 6, ∀ e < 2, (a ^^^ e) < 6 := by decide
    have := this a ha e he
    have := Nat.mod_lt o hm
    lia
  have h2 : ∀ a < 2, ∀ b < 2, (a ^^^ b) < 2 := by decide
  unfold turnedLetter
  cases s / 2 % 2 == 1
  · exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ two_pos) _
  · exact key _ (Nat.mod_lt _ (by norm_num)) _
      (h2 _ (Nat.mod_lt _ two_pos) _ (Nat.mod_lt _ two_pos)) _

/-- There are less than `32` pictures. -/
theorem turnMul_lt {m : ℕ} (h0 : 0 < m) (h8 : m ≤ 8) (s s' : ℕ) : turnMul m s s' < 32 := by
  have h1 : ((s % 4) ^^^ (s' % 4)) < 2 ^ 2 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ four_pos) (Nat.mod_lt _ four_pos)
  have := Nat.mod_lt ((bif s' / 2 % 2 == 1 then m - s / 4 % m else s / 4) + s' / 4) h0
  unfold turnMul
  lia

end Disc

/-- The letters of the word can be read on a disc with `m` arcs on its rim. -/
def Fits : ℕ → List ℕ → Prop
  | _, [] => True
  | m, i :: w => 3 ≤ m ∧ Fits (m + 2 - 2 * (i % 6 / 2)) w

/-- If a word can be read, so can its beginning. -/
theorem Fits.of_append {v : List ℕ} : ∀ {u : List ℕ} {m : ℕ}, Fits m (u ++ v) → Fits m u
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, h.2.of_append⟩

/-- The last letter of a word is read on a disc with at least three arcs on its rim. -/
theorem Fits.three_le {k : ℕ} : ∀ {v : List ℕ} {A : Disc}, Fits A.rim.length (v ++ [k]) →
    3 ≤ (v.foldl act A).rim.length
  | [], _, h => h.1
  | i :: v, A, h => Fits.three_le (v := v) (A := A.act i) (by
      rw [length_rim_act h.1]
      exact h.2)

/-- Equivalent discs stay so when the same word is read on them. -/
theorem foldl_act_equiv : ∀ (w : List ℕ) {A B : Disc}, A.IsWellFormed → B.IsWellFormed → A ≈ B →
    Fits A.rim.length w → w.foldl act A ≈ w.foldl act B
  | [], _, _, _, _, h, _ => h
  | i :: w, _, _, hA, hB, h, hw => foldl_act_equiv w (hA.act i) (hB.act i)
      (act_equiv hA hB h hw.1 i) (by rw [length_rim_act hw.1]; exact hw.2)

/-- The word `u` and the letter `g` make of the disc `A` the picture `s` of what the word `v` makes
of it; if `32 ≤ s`, they make a disc that is no part of a diagram with the least number of
crossings. -/
structure Relates (A : Disc) (u : List ℕ) (g : ℕ) (v : List ℕ) (s : ℕ) : Prop where
  /-- The first word can be read on the disc. -/
  fits_left : Fits A.rim.length (u ++ [g])
  /-- The second word can be read on the disc. -/
  fits_right : Fits A.rim.length v
  /-- Both words make the same disc, up to its picture. -/
  equiv : s < 32 → (u.foldl act A).act g ≈ (v.foldl act A).turn s
  /-- The first word makes a disc that is no part of a least diagram. -/
  shrinks : 32 ≤ s → ((u.foldl act A).act g).Shrinks

/-- Relations hold for equivalent discs at the same time. -/
theorem Relates.congr {A B : Disc} {u v : List ℕ} {g s : ℕ} (h : Relates B u g v s)
    (hA : A.IsWellFormed) (hB : B.IsWellFormed) (hAB : A ≈ B) : Relates A u g v s := by
  have hl : Fits A.rim.length (u ++ [g]) := by rw [hAB.1]; exact h.fits_left
  have hr : Fits A.rim.length v := by rw [hAB.1]; exact h.fits_right
  have h1 := foldl_act_equiv _ hA hB hAB hl
  rw [List.foldl_append, List.foldl_append] at h1
  exact ⟨hl, hr, fun hs => Setoid.trans h1 (Setoid.trans (h.equiv hs)
    (Setoid.symm ((turn_equiv_turn_iff s).2 (foldl_act_equiv _ hA hB hAB hr)))),
    fun hs => (h.shrinks hs).congr (Setoid.symm h1)⟩

/-- A relation between words that holds on every disc with `m` arcs on its rim. -/
def IsRelation (m : ℕ) (u : List ℕ) (g : ℕ) (v : List ℕ) (s : ℕ) : Prop :=
  ∀ (A : Disc) (k : ℕ), A.IsGrown k → A.rim.length = m → Relates A u g v s

end RefinedNotions.JonesUnknot
