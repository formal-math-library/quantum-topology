/-
Tables of discs, and how they are checked.
-/
import Canon.JonesUnknot.Proofs.Halves.Clasp
import Canon.JonesUnknot.Proofs.Halves.ShrinkingLetters

/-!
# Tables of discs

The discs of knot diagrams with few crossings fall into classes: two discs belong to the same class
if they can take each other's place, or if one of them can do so with a picture of the other one.
A table lists the classes, and tells for each class and each crossing that can be added on its rim
which class arises.  Its entries are justified by relations that hold on the rim of every disc: two
crossings may be added in either order, or a strand may pass over the disc.

All discs of a table arise from one of them, which is a single crossing, or any disc: then the table
tells the ways to add crossings round it.

## Main definitions

* `RefinedNotions.JonesUnknot.Disc.GrowsTo`: the discs that arise from a given one.
* `RefinedNotions.JonesUnknot.DiscTable`: a table, given by numbers.
* `RefinedNotions.JonesUnknot.DiscTable.IsRooted`: the classes arise from each other by letters.
* `RefinedNotions.JonesUnknot.DiscTable.IsBirth`, `RefinedNotions.JonesUnknot.DiscTable.IsCertified`: an
  entry of the table defines a new class, or follows from a relation and other entries.

## Main results

* `RefinedNotions.JonesUnknot.DiscTable.leads_entry`: the entries of a checked table are true.
* `RefinedNotions.JonesUnknot.DiscTable.exists_leads`: every disc that is part of a diagram with the
  least number of crossings has a class.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The discs that arise from the pictures of the disc `S` when crossings are added on the rim, one
after the other, so that a disc with `n` crossings never has more than `m n` arcs on its rim.  If
there are `8` arcs, two crossings may be added at the same time: each of them meets one arc of the
rim, and they meet each other in two arcs. -/
inductive Disc.GrowsTo (S : Disc) (m : ℕ → ℕ) : Disc → Prop
  | turn (s : ℕ) : GrowsTo S m (S.turn s)
  | rotate {A : Disc} (h : GrowsTo S m A) (p : ℕ) : GrowsTo S m (A.rotate p)
  | attach {A : Disc} (h : GrowsTo S m A) {r : ℕ} (h0 : 0 < r) (h4 : r < 4) (hr : r < A.rim.length)
      (b : Bool) (hm : (A.attach r b).rim.length ≤ m (A.size + 1)) : GrowsTo S m (A.attach r b)
  | clasp {A : Disc} (h : GrowsTo S m A) (h8 : A.rim.length = 8) (hm : 8 ≤ m (A.size + 2))
      (b b' : Bool) : GrowsTo S m (((A.attach 1 b).rotate 1).attach 3 b')

section GrowsTo

variable {A C : Disc} {k : ℕ} {m : ℕ → ℕ}

/-- All discs made crossing by crossing arise from one crossing. -/
theorem Disc.IsGrown.growsTo (h : A.IsGrown k) : (Disc.single true).GrowsTo (fun _ => k) A := by
  induction h with
  | single b => cases b; exacts [.turn 1, .turn 0]
  | rotate _ p ih => exact ih.rotate p
  | attach _ h0 h4 hr b hm ih => exact ih.attach h0 h4 hr b hm

/-- Discs that arise from a disc made crossing by crossing are equivalent to such discs. -/
theorem Disc.GrowsTo.exists_isGrown (hC : C.IsGrown k) (h : C.GrowsTo m A) :
    A.IsWellFormed ∧ ∃ (B : Disc) (k' : ℕ), B.IsGrown k' ∧ A ≈ B := by
  have key : ∀ {A B : Disc} {k'}, A.IsWellFormed → B.IsGrown k' → A ≈ B → ∀ {r}, 0 < r → r < 4 →
      r < A.rim.length → ∀ b, ∃ k', (B.attach r b).IsGrown k' ∧ A.attach r b ≈ B.attach r b :=
    fun hA hB h _ h0 h4 hr b => ⟨_, (hB.mono (le_max_left _ _)).attach h0 h4 (h.1 ▸ hr) b
      (le_max_right _ _), attach_equiv hA hB.isWellFormed h h0 h4 hr.le b⟩
  induction h with
  | turn s =>
    obtain ⟨B, hB, h⟩ := hC.exists_equiv_turn s
    exact ⟨hC.isWellFormed.turn s, B, k, hB, h⟩
  | rotate _ p ih =>
    obtain ⟨h1, B, k', hB, h⟩ := ih
    exact ⟨h1.rotate p, _, k', hB.rotate p, rotate_equiv h p⟩
  | attach _ h0 h4 hr b _ ih =>
    obtain ⟨h1, B, k', hB, h⟩ := ih
    obtain ⟨k', h2, h3⟩ := key h1 hB h h0 h4 hr b
    exact ⟨h1.attach h4.le b, _, k', h2, h3⟩
  | @clasp A _ h8 _ b b' ih =>
    obtain ⟨h1, B, k', hB, h⟩ := ih
    obtain ⟨k', h2, h3⟩ := key h1 hB h one_pos (by norm_num) (by omega) b
    have h4 := h1.attach (r := 1) (by norm_num) b
    obtain ⟨k', h5, h6⟩ := key (h4.rotate 1) (h2.rotate 1) (rotate_equiv h3 1) (r := 3)
      (by norm_num) (by norm_num) (by rw [length_rim_rotate, length_rim_attach]; lia) b'
    exact ⟨(h4.rotate 1).attach (by norm_num) b', _, k', h5, h6⟩

/-- The number of arcs on the rim is bounded as while the disc grows. -/
theorem Disc.GrowsTo.length_rim_le (h : C.GrowsTo m A) (hC : C.rim.length ≤ m C.size) :
    A.rim.length ≤ m A.size := by
  induction h with
  | turn s => rwa [length_rim_turn, size_turn]
  | rotate _ p ih => rwa [length_rim_rotate]
  | attach _ _ _ _ _ hm _ => exact hm
  | clasp _ h8 hm _ _ _ => rwa [length_rim_attach, length_rim_rotate, length_rim_attach, h8]

/-- A disc that arises from another one and is part of a least diagram arises by a last letter. -/
theorem Disc.GrowsTo.exists_step (hC : C.IsGrown k) (h : C.GrowsTo m A) (hA : ¬ A.Shrinks) :
    (∃ s, A = C.turn s) ∨ ∃ (A' : Disc) (i p : ℕ), C.GrowsTo m A' ∧ A'.IsWellFormed ∧
      ¬ A'.Shrinks ∧ CanRead A'.rim.length i ∧ A = (A'.step i).rotate p := by
  have hrot : ∀ A : Disc, A = A.rotate 0 := fun A => by rw [Disc.rotate, List.rotate_zero]
  have h3 : ∀ {B : Disc}, C.GrowsTo m B → ¬ B.Shrinks → 2 ≤ B.rim.length → 3 ≤ B.rim.length := by
    intro B hB hB' h2
    obtain ⟨-, D, _, hD, h'⟩ := hB.exists_isGrown hC
    by_contra hlt
    exact hB' ((hD.shrinks (by rw [← h'.1]; lia)).congr (Setoid.symm h'))
  induction h with
  | turn s => exact Or.inl ⟨s, rfl⟩
  | rotate _ p ih =>
    rcases ih fun h => hA (h.rotate p) with ⟨s, rfl⟩ | ⟨A', i, q, h1, h2, h3, h4, rfl⟩
    · exact Or.inl ⟨turnMul C.rim.length s (4 * p), by rw [← turn_turn, turn_four_mul]⟩
    · exact Or.inr ⟨A', i, q + p, h1, h2, h3, h4, by rw [rotate_rotate]⟩
  | @attach B h r h0 h4 hr b hm ih =>
    have hB := (h.exists_isGrown hC).1
    have hB' : ¬ B.Shrinks := fun h => hA (h.attach hB h4.le hr.le b)
    obtain ⟨i, hi6, hi⟩ := B.exists_attach_eq_act h0 h4 b
    exact Or.inr ⟨B, i, 0, h, hB, hB', Or.inl ⟨by omega, h3 h hB' (by lia)⟩, by
      rw [← hrot, step_of_lt _ (by omega), hi]⟩
  | @clasp B h h8 hm b b' ih =>
    obtain ⟨hB, D, k', hD, h'⟩ := h.exists_isGrown hC
    have e1 : B.attach 1 b = B.act b.toNat := by cases b <;> simp [act, Disc.rotate]
    have e2 : ∀ X : Disc, (X.rotate 1).attach 3 b' = X.act (10 + b'.toNat) := fun X => by
      cases b' <;> rfl
    rw [e1, e2] at hA ⊢
    have hB' : ¬ B.Shrinks := fun h => hA (by
      refine (h.act hB (by lia) _).act (hB.act _) ?_ _
      rw [length_rim_act] <;> omega)
    have hb : b' ≠ b := by
      rintro rfl
      have h9 : AreShrinking 8 b'.toNat (10 + b'.toNat) := by cases b' <;> decide
      exact hA (((isRelation_of_areShrinking h9 D _ hD (h'.1 ▸ h8)).congr hB hD.isWellFormed
        h').shrinks le_rfl)
    refine Or.inr ⟨B, 48 + b.toNat, 0, h, hB, hB', Or.inr ⟨by lia, by cases b <;> simp, h8⟩, ?_⟩
    rw [← hrot, step_of_le B (by omega)]
    cases b <;> cases b' <;> first | rfl | exact absurd rfl hb

/-- Discs that can take the place of a picture of another disc have as many crossings. -/
theorem size_eq_of_equiv_turn {s : ℕ} (h : A ≈ C.turn s) (hA : ¬ A.Shrinks) : A.size = C.size := by
  obtain ⟨K, B, hK⟩ : ∃ K B, Draws K A B := by
    by_contra! h
    exact hA h
  rw [hK.size_eq ((h.2 K B).1 hK), size_turn]

end GrowsTo

/-- A table of discs, given by numbers.  Its classes are the numbers `c` with `root c ≠ 0`; the
remainder of a class modulo `4` tells the number of arcs that leave its disc.

A state is a number: `32 * c + s` stands for the picture `s` of the disc of the class `c`, the
numbers between `0` and `32` stand for discs that are no part of a diagram with the least number of
crossings, and `0` says nothing. -/
structure DiscTable where
  /-- The disc of the first class. -/
  base : Disc := single true
  /-- A class `c` arises from the class `root c / 64` by the letter `root c % 64`, if
  `root c / 64 < c`; otherwise it is the first one. -/
  root : ℕ → ℕ
  /-- The entry `entry c i` tells the state `entry c i % 2 ^ 25` that the letter `i` makes of the
  class `c`; the rest, `entry c i / 2 ^ 25`, is the height of the entry. -/
  entry : ℕ → ℕ → ℕ

namespace DiscTable

/-- The disc of a class. -/
def disc (T : DiscTable) (c : ℕ) : Disc :=
  if h : T.root c / 64 < c then (disc T (T.root c / 64)).step (T.root c % 64) else T.base
termination_by c

/-- The number of arcs that leave the disc of a class. -/
def ends (c : ℕ) : ℕ := 2 * (c % 4) + 2

/-- The picture `s` of a state. -/
def turnState (x s : ℕ) : ℕ :=
  if x < 32 then x else 32 * (x / 32) + turnMul (ends (x / 32)) (x % 32) s

/-- The pictures of a state that names a class are such states. -/
theorem le_turnState_iff {x s : ℕ} : 32 ≤ turnState x s ↔ 32 ≤ x := by
  unfold turnState
  split_ifs <;> lia

variable (T : DiscTable)

/-- The state after a letter, found with the entries of height less than `h`. -/
def next (h x i : ℕ) : ℕ :=
  if x < 32 then x else
    let v := T.entry (x / 32) (turnedStep (ends (x / 32)) (x % 32) i)
    if v / 2 ^ 25 < h then turnState (v % 2 ^ 25) (afterStep (ends (x / 32)) (x % 32) i) else 0

/-- The disc `A` is in the state `x`. -/
def Leads (A : Disc) (x : ℕ) : Prop :=
  (0 < x → x < 32 → A.Shrinks) ∧
    (32 ≤ x → T.root (x / 32) ≠ 0 ∧ A ≈ (T.disc (x / 32)).turn (x % 32))

/-- The discs of the classes have as many arcs on their rims as the numbers of the classes tell, and
never more than `10` while they grow. -/
def IsSized : Prop :=
  ∀ c, T.root c ≠ 0 → (T.disc c).rim.length = ends c ∧ 0 < c % 4 ∧ (T.disc c).IsGrown 10

/-- The roots of the classes fit together: each class has as many arcs on its rim as its number
tells, and `level` tells how many crossings it has more than the first one. -/
def IsRooted (level : ℕ → ℕ) : Prop :=
  ∀ c, T.root c ≠ 0 → 0 < c % 4 ∧
    if T.root c / 64 < c then T.root (T.root c / 64) ≠ 0 ∧
      CanRead (ends (T.root c / 64)) (T.root c % 64) ∧
      ends c = endsAfter (ends (T.root c / 64)) (T.root c % 64) ∧
      level c = level (T.root c / 64) + if T.root c % 64 < 48 then 1 else 2
    else ends c = T.base.rim.length ∧ level c = 0

variable {T} {A B : Disc} {x h : ℕ}

/-- The numbers of the arcs are right if they are so for each new class. -/
theorem IsRooted.isSized {level : ℕ → ℕ} (h : T.IsRooted level) (hT : T.base.IsGrown 10) :
    T.IsSized := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    obtain ⟨h0, h1⟩ := h c hc
    rw [disc]
    by_cases h2 : T.root c / 64 < c
    · rw [if_pos h2] at h1
      rw [dif_pos h2]
      obtain ⟨h3, h4, h5⟩ := ih _ h2 h1.1
      have h6 : 4 ≤ ends (T.root c / 64) ∧ ends (T.root c / 64) ≤ 8 := by unfold ends; lia
      rw [← h3] at h1 h6
      exact ⟨(length_rim_step h1.2.1).trans h1.2.2.1.symm, h0, h5.step h6.1 h6.2 h1.2.1⟩
    · rw [if_neg h2] at h1
      rw [dif_neg h2]
      exact ⟨h1.1.symm, h0, hT⟩

/-- The number of crossings in the disc of a class. -/
theorem IsRooted.size_disc {level : ℕ → ℕ} (h : T.IsRooted level) {c : ℕ} (hc : T.root c ≠ 0) :
    (T.disc c).size = T.base.size + level c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    have h1 := (h c hc).2
    rw [disc]
    by_cases h2 : T.root c / 64 < c
    · rw [if_pos h2] at h1
      rw [dif_pos h2, size_step, h1.2.2.2, ← add_assoc, ← ih _ h2 h1.1]
    · rw [if_neg h2] at h1
      rw [dif_neg h2, h1.2, add_zero]

/-- The discs of the classes have well-formed codes. -/
theorem IsSized.isWellFormed (hT : T.IsSized) {c : ℕ} (hc : T.root c ≠ 0) :
    (T.disc c).IsWellFormed :=
  (hT c hc).2.2.isWellFormed

/-- Equivalent discs are in the same state. -/
theorem Leads.congr (hx : T.Leads A x) (h : B ≈ A) : T.Leads B x :=
  ⟨fun h0 h1 => (hx.1 h0 h1).congr (Setoid.symm h),
    fun h1 => ⟨(hx.2 h1).1, Setoid.trans h (hx.2 h1).2⟩⟩

/-- Relations that hold on all discs hold on the discs of the table. -/
theorem IsSized.relates (hT : T.IsSized) (hc : T.root (x / 32) ≠ 0) {u v : List ℕ} {g s : ℕ}
    (h : IsRelation (ends (x / 32)) u g v s) :
    Relates ((T.disc (x / 32)).turn (x % 32)) u g v s := by
  obtain ⟨h1, -, h2⟩ := hT _ hc
  obtain ⟨B, hB, h'⟩ := h2.exists_equiv_turn (x % 32)
  exact (h B 10 hB (by rw [← h'.1, length_rim_turn, h1])).congr ((hT.isWellFormed hc).turn _)
    hB.isWellFormed h'

/-- The disc of a class has `4`, `6` or `8` arcs on its rim. -/
theorem IsSized.ends_bounds (hT : T.IsSized) {c : ℕ} (hc : T.root c ≠ 0) :
    4 ≤ ends c ∧ ends c ≤ 8 := by
  have := (hT c hc).2.1
  unfold ends
  omega

/-- What is known about a disc is known about its pictures, and the other way round. -/
theorem leads_turn_iff (hT : T.IsSized) {s : ℕ} :
    T.Leads (A.turn s) (turnState x s) ↔ T.Leads A x := by
  unfold turnState
  split_ifs with h
  · exact and_congr (by rw [shrinks_turn_iff]) (iff_of_true (fun h' => by lia) fun h' => by omega)
  · have hl := turnMul_lt (m := ends (x / 32)) (by unfold ends; lia) (by unfold ends; lia)
      (x % 32) s
    refine and_congr (iff_of_true (fun _ h' => by omega) fun _ h' => by omega) ?_
    rw [show (32 * (x / 32) + turnMul (ends (x / 32)) (x % 32) s) / 32 = x / 32 by lia,
      show (32 * (x / 32) + turnMul (ends (x / 32)) (x % 32) s) % 32 =
        turnMul (ends (x / 32)) (x % 32) s by omega]
    refine imp_congr (by omega) (and_congr_right fun hc => ?_)
    rw [← (hT _ hc).1, ← turn_turn, turn_equiv_turn_iff]

/-- The number of arcs on the rim of a disc whose class is known. -/
theorem Leads.length_rim (hT : T.IsSized) (hx : T.Leads A x) (h : 32 ≤ x) :
    A.rim.length = ends (x / 32) := by
  rw [(hx.2 h).2.1, length_rim_turn, (hT _ (hx.2 h).1).1]

/-- What a letter makes of a disc whose class is known. -/
theorem Leads.step_equiv (hT : T.IsSized) (hA : A.IsWellFormed) (hx : T.Leads A x) (h : 32 ≤ x)
    {i : ℕ} (hi : CanRead A.rim.length i) :
    A.step i ≈ ((T.disc (x / 32)).step (turnedStep (ends (x / 32)) (x % 32) i)).turn
      (afterStep (ends (x / 32)) (x % 32) i) := by
  have hl := hx.length_rim hT h
  obtain ⟨hc, h2⟩ := hx.2 h
  have h6 := turn_step (hT _ hc).2.2 ((hT _ hc).1.trans_le (hT.ends_bounds hc).2)
    ((hT _ hc).1 ▸ hl ▸ hi) (Nat.mod_lt x (by norm_num : 0 < 32))
  rw [(hT _ hc).1] at h6
  exact Setoid.trans (Disc.step_equiv hA ((hT.isWellFormed hc).turn _) h2 hi) h6

/-- A letter leads from state to state. -/
theorem Leads.next (hT : T.IsSized)
    (he : ∀ c i, T.entry c i / 2 ^ 25 < h → T.Leads ((T.disc c).step i) (T.entry c i % 2 ^ 25))
    (hA : A.IsWellFormed) (hx : T.Leads A x) {i : ℕ} (hi : CanRead A.rim.length i) :
    T.Leads (A.step i) (T.next h x i) := by
  unfold DiscTable.next
  split_ifs with h1
  · exact ⟨fun h0 h' => (hx.1 h0 h').step hA hi, fun h' => by lia⟩
  · simp only
    split_ifs with h4
    · exact ((leads_turn_iff hT).2 (he _ _ h4)).congr (hx.step_equiv hT hA (not_lt.1 h1) hi)
    · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h' => absurd h' (by norm_num)⟩

/-- A word leads from state to state. -/
theorem Leads.foldl (hT : T.IsSized)
    (he : ∀ c i, T.entry c i / 2 ^ 25 < h → T.Leads ((T.disc c).step i) (T.entry c i % 2 ^ 25)) :
    ∀ (w : List ℕ) {A : Disc} {x : ℕ}, A.IsWellFormed → CanReadAll A.rim.length w → T.Leads A x →
      (w.foldl step A).IsWellFormed ∧ T.Leads (w.foldl step A) (w.foldl (T.next h) x)
  | [], _, _, hA, _, hx => ⟨hA, hx⟩
  | _ :: w, _, _, hA, hw, hx => Leads.foldl hT he w (hA.step _)
      (by rw [length_rim_step hw.1]; exact hw.2) (hx.next hT he hA hw.1)

variable (T)

/-- The entry for the class `c` and the letter `i` defines a new class. -/
def IsBirth (c i : ℕ) : Prop :=
  ∃ c', 0 < c ∧ c < c' ∧ i < 64 ∧ T.root c' = 64 * c + i ∧ T.entry c i % 2 ^ 25 = 32 * c'

/-- The entry for the class `c` and the letter `i` follows from a relation and from entries of less
height. -/
def IsCertified (c i : ℕ) : Prop :=
  ∃ (x : ℕ) (u : List ℕ) (g : ℕ) (v : List ℕ) (s : ℕ),
    32 ≤ x ∧ T.root (x / 32) ≠ 0 ∧
      Equates ((T.disc (x / 32)).turn (x % 32)) u g v s ∧
      let h := T.entry c i / 2 ^ 25
      let y := u.foldl (T.next h) x
      let z := if s < 32 then turnState (v.foldl (T.next h) x) s else 1
      0 < c ∧ y / 32 = c ∧ turnedStep (ends c) (y % 32) g = i ∧
        turnState (T.entry c i % 2 ^ 25) (afterStep (ends c) (y % 32) g) = z

variable {T}

/-- **The entries of a table are true** if each of them defines a class or has a certificate. -/
theorem leads_entry (hT : T.IsSized)
    (hE : ∀ c i, T.entry c i % 2 ^ 25 = 0 ∨ T.IsBirth c i ∨ T.IsCertified c i) (c i : ℕ) :
    T.Leads ((T.disc c).step i) (T.entry c i % 2 ^ 25) := by
  obtain ⟨h, hh⟩ : ∃ h, T.entry c i / 2 ^ 25 = h := ⟨_, rfl⟩
  induction h using Nat.strong_induction_on generalizing c i with
  | _ h ih =>
    rcases hE c i with h0 | ⟨c', h1, h2, h3, h4, h5⟩ | ⟨x, u, g, v, s, h1, h2, hr, h3⟩
    · rw [h0]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (by norm_num)⟩
    · have hd : T.disc c' = (T.disc c).step i := by
        rw [disc, dif_pos (by lia), h4, show (64 * c + i) / 64 = c by lia,
          show (64 * c + i) % 64 = i by lia]
      refine ⟨fun _ h' => by lia, fun _ => ?_⟩
      rw [h5, show 32 * c' / 32 = c' by lia, show 32 * c' % 32 = 4 * 0 by omega, hd,
        turn_four_mul, Disc.rotate, List.rotate_zero]
      exact ⟨by lia, Setoid.refl _⟩
    · have he : ∀ c i, T.entry c i / 2 ^ 25 < h →
          T.Leads ((T.disc c).step i) (T.entry c i % 2 ^ 25) := fun c i h' => ih _ h' c i rfl
      rw [hh] at h3
      simp only at h3
      obtain ⟨h4, h5, h6, h7⟩ := h3
      set D := (T.disc (x / 32)).turn (x % 32) with hD
      have hDw : D.IsWellFormed := (hT.isWellFormed h2).turn _
      have hx : T.Leads D x := ⟨fun _ h' => by omega, fun _ => ⟨h2, Setoid.refl _⟩⟩
      obtain ⟨hu, hx'⟩ := hx.foldl hT he u hDw hr.reads_left.of_append
      have hg := hx'.step_equiv hT hu (by lia) hr.reads_left.canRead
      rw [h5, h6] at hg
      refine (leads_turn_iff hT (s := afterStep (ends c) (u.foldl (T.next h) x % 32) g)).1 ?_
      rw [h7]
      split_ifs with hs
      · exact ((leads_turn_iff hT).2 (hx.foldl hT he v hDw hr.reads_right).2).congr
          (Setoid.trans (Setoid.symm hg) (hr.equiv hs))
      · exact ⟨fun _ _ => (hr.shrinks (not_lt.1 hs)).congr hg, fun h' => by lia⟩

/-- An even number of arcs is left on the rim after a letter. -/
theorem four_le_endsAfter {c i : ℕ} (hc : 4 ≤ ends c) (h : endsAfter (ends c) i ≠ 2) :
    4 ≤ endsAfter (ends c) i := by
  have h6 : i % 6 / 2 ≤ 2 := by lia
  unfold endsAfter ends at *
  generalize i % 6 / 2 = a at *
  generalize c % 4 = b at *
  split_ifs at h ⊢ <;> lia

variable (T)

/-- For each class and each letter after which the disc has at most `n` crossings, and as many arcs
on the rim as `m` allows, the table has an entry. -/
def IsComplete (n : ℕ) (m : ℕ → ℕ) : Prop :=
  ∀ c, T.root c ≠ 0 → ∀ i, IsLetter (ends c) i → ((T.disc c).step i).size ≤ n →
    4 ≤ endsAfter (ends c) i → endsAfter (ends c) i ≤ m ((T.disc c).step i).size →
      T.entry c i % 2 ^ 25 ≠ 0

variable {T}

/-- **Every disc has a class**, if it arises from the first one and is part of a diagram with the
least number of crossings. -/
theorem exists_leads (hT : T.IsSized) (h1 : 64 ≤ T.root 1)
    (he : ∀ c i, T.Leads ((T.disc c).step i) (T.entry c i % 2 ^ 25)) {n : ℕ} {m : ℕ → ℕ}
    (hn : T.IsComplete n m) (hm : T.base.rim.length ≤ m T.base.size) (hA : T.base.GrowsTo m A)
    (hs : A.size ≤ n) (hA' : ¬ A.Shrinks) : ∃ x, 32 ≤ x ∧ T.Leads A x := by
  have hd : T.disc 1 = T.base := by rw [disc, dif_neg (by lia)]
  have hT1 : T.root 1 ≠ 0 := by lia
  have hbase : T.base.IsGrown 10 := hd ▸ (hT 1 hT1).2.2
  obtain ⟨N, hN⟩ : ∃ N, A.size = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    have hlen := hA.length_rim_le hm
    rcases hA.exists_step hbase hA' with ⟨s, rfl⟩ | ⟨A, i, p, h2, h3, h4, hi, rfl⟩
    · refine ⟨_, le_turnState_iff.2 le_rfl, (leads_turn_iff hT).2 ⟨fun _ h => by lia,
        fun _ => ⟨hT1, ?_⟩⟩⟩
      rw [show 32 / 32 = 1 from rfl, show 32 % 32 = 4 * 0 from rfl, turn_four_mul, hd, Disc.rotate,
        List.rotate_zero]
    have hsize := size_step A i
    change (A.step i).size ≤ n at hs
    change (A.step i).size = N at hN
    have hlt : A.size < (A.step i).size := by
      rw [hsize]
      split_ifs <;> lia
    obtain ⟨x, hx, hx'⟩ := ih _ (hN ▸ hlt) h2 (hlt.le.trans hs) h4 rfl
    have hl := hx'.length_rim hT hx
    have hc := (hx'.2 hx).1
    have hb := hT.ends_bounds hc
    have hx2 := (leads_turn_iff hT (s := afterStep (ends (x / 32)) (x % 32) i)).2
      (he (x / 32) (turnedStep (ends (x / 32)) (x % 32) i)) |>.congr (hx'.step_equiv hT h3 hx hi)
    rw [← turn_four_mul]
    refine ⟨_, le_turnState_iff.2 ?_, (leads_turn_iff hT).2 hx2⟩
    rw [length_rim_rotate, length_rim_step hi, hl] at hlen
    obtain ⟨h5, h6, h7⟩ := turnedStep_spec hb.2 (hl ▸ hi) (x % 32)
    have hsize' : ((T.disc (x / 32)).step (turnedStep (ends (x / 32)) (x % 32) i)).size =
        (A.step i).size := by
      rw [size_step, size_step, size_eq_of_equiv_turn (hx'.2 hx).2 h4]
      simp only [h5]
    have h8 : endsAfter (ends (x / 32)) i ≠ 2 := fun h8 => by
      obtain ⟨-, D, _, hD, h'⟩ := hA.exists_isGrown hbase
      refine hA' ((hD.shrinks ?_).congr (Setoid.symm h'))
      rw [← h'.1, length_rim_rotate, length_rim_step hi, hl, h8]
    have hne := hn _ hc _ h6 (hsize' ▸ hs) (h7 ▸ four_le_endsAfter hb.1 h8)
      (by rw [h7, hsize']; exact hlen)
    by_contra hlt
    rw [le_turnState_iff, not_le] at hlt
    refine hA' (Shrinks.rotate (hx2.1 ?_ ?_) p)
    · unfold turnState
      rw [if_pos hlt]
      lia
    · unfold turnState
      rwa [if_pos hlt]

end DiscTable

end RefinedNotions.JonesUnknot
