/-
One crossing that is added to many discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Vectors

/-!
# One letter for all discs

If many discs of knot diagrams have equally many arcs on their rims, the same crossing can be added
to all of them.  Then their coefficients, which are long numbers with one lane for each disc, are
changed by a fixed linear map.

* `RefinedNotions.JonesUnknot.Row`: the coefficients of the discs.
* `RefinedNotions.JonesUnknot.Row.act`: the coefficients after the same letter is read on all discs.
* `RefinedNotions.JonesUnknot.Row.holds_act`: they are right.
-/

namespace RefinedNotions.JonesUnknot

open Disc Lanewise
open Lanes (item)

/-- The coefficients of many discs with four, six or eight arcs on their rims at the matchings
without crossings of these places. -/
inductive Row (E : Type)
  | four (a b : E)
  | six (a b c d e : E)
  | eight (a b c d e f g h i j k l m n : E)

namespace Row

variable {E : Type}

/-- The number of the places. -/
def ends : Row E → ℕ
  | four .. => 4
  | six .. => 6
  | eight .. => 8

/-- The coefficient with a number, if the matchings of four, six and eight places are numbered one
after the other. -/
def coeff (z : E) : Row E → ℕ → E
  | four a b => item z [a, b]
  | six a b c d e => item z [z, z, a, b, c, d, e]
  | eight a b c d e f g h i j k l m n =>
    item z [z, z, z, z, z, z, z, a, b, c, d, e, f, g, h, i, j, k, l, m, n]

/-- The rims are read from the next place. -/
def turn : Row E → Row E
  | four a b => four b a
  | six a b c d e => six d c e a b
  | eight a b c d e f g h i j k l m n => eight j h k f g l i m n a b c d e

/-- The coefficients after a crossing is added that meets `r` arcs of each disc.  They are
multiplied by `p` or `q` in the two smoothings of the crossing, and by `u` or `v` if the two
smoothings give the same matching, where one of them closes a circle. -/
def attach (z : E) (add : E → E → E) (p q u v : E → E) : ℕ → Row E → Row E
  | 1, four a b => six (p a) (p b) (q a) (q b) z
  | 2, four a b => four (add (v a) (q b)) (p b)
  | 1, six a b c d e => eight (p a) (p b) (p c) (p d) (p e) (q a) (q b) (q c) z (q d) (q e) z z z
  | 2, six a b c d e => six (add (v a) (add (q c) (q e))) (add (v b) (q d)) (p c) (p d) (p e)
  | 3, six a b c d e => four (add (u a) (add (v c) (p e))) (add (u b) (add (v d) (q e)))
  | 2, eight a b c d e f g h i j k l m n => eight (add (v a) (add (q f) (add (q i) (q m))))
      (add (v b) (add (q g) (q l))) (add (v c) (add (q h) (q n))) (add (v d) (q j))
      (add (v e) (q k)) (p f) (p g) (p h) (p i) (p j) (p k) (p l) (p m) (p n)
  | 3, eight a b c d e f g h i j k l m n => six (add (u a) (add (v f) (add (p i) (p m))))
      (add (u b) (add (v g) (p l))) (add (u c) (add (v h) (add (q i) (p n))))
      (add (u d) (add (v j) (add (q l) (q n)))) (add (u e) (add (v k) (q m)))
  | _, s => s

theorem ends_turn (s : Row E) : s.turn.ends = s.ends := by cases s <;> rfl

theorem coeff_turn (z : E) (s : Row E) {k : ℕ} (hk : k < 21) :
    s.turn.coeff z k = s.coeff z (item 0 turnTable k) := by
  cases s <;> interval_cases k <;> rfl

variable {z : E} {add : E → E → E} {p q u v : E → E} {r : ℕ}

theorem ends_attach (s : Row E) (h1 : 0 < r) (h3 : r < 4) (h4 : 4 ≤ s.ends + 4 - 2 * r)
    (h8 : s.ends + 4 - 2 * r ≤ 8) : (s.attach z add p q u v r).ends = s.ends + 4 - 2 * r := by
  cases s <;> interval_cases r <;> first | rfl | (simp [ends] at h4 h8)

variable {S : Type} [CommRing S] {x : Sˣ} {val : E → ℕ → S} {j : ℕ}

/-- The coefficients after a new crossing with the label `b`. -/
theorem val_coeff_attach (h0 : val z j = 0) (ha : ∀ a b, val (add a b) j = val a j + val b j)
    (b : Bool) (hp : ∀ a, val (p a) j = x ^ (bif b then 2 else 1) * val a j)
    (hq : ∀ a, val (q a) j = x ^ (bif b then 1 else 2) * val a j)
    (hu : ∀ a, val (u a) j = -x ^ (bif b then 3 else 0) * val a j)
    (hv : ∀ a, val (v a) j = -x ^ (bif b then 0 else 3) * val a j) (s : Row E) (h1 : 0 < r)
    (h3 : r < 4) (h4 : 4 ≤ s.ends + 4 - 2 * r) (h8 : s.ends + 4 - 2 * r ≤ 8) {κ : List ℕ}
    (hκ : κ ∈ matchings (s.ends + 4 - 2 * r)) :
    val ((attach z add p q u v r s).coeff z (keys.idxOf κ)) j =
      x * attachVector x s.ends r b (fun κ => val (s.coeff z (keys.idxOf κ)) j) κ := by
  -- the ring itself has one lane
  let L : Lanes S := ⟨1, 0, (· + ·), Neg.neg, (x * ·), fun m a b => if m.testBit 0 then a else b⟩
  have hL : L.Reads (x : S) fun a _ => a := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun m a b j hj => by rw [Nat.lt_one_iff.1 hj]⟩
  have hm : s.ends ∈ [4, 6, 8] := by cases s <;> simp [ends]
  have hr : 3 - (2 * (3 - r) + b.toNat) / 2 = r ∧ ((2 * (3 - r) + b.toNat) % 2 == 1) = b := by
    have : (2 * (3 - r) + b.toNat) / 2 = 3 - r ∧ (2 * (3 - r) + b.toNat) % 2 = b.toNat := by
      have := b.toNat_lt
      omega
    rw [this.1, this.2]
    exact ⟨by omega, by cases b <;> rfl⟩
  have key := val_attachSum (m := s.ends) (q := 2 * (3 - r) + b.toNat) (κ' := κ) hL
    (by have := b.toNat_lt; omega) hm (by rwa [hr.1]) (by rwa [hr.1])
    (fun k => val (s.coeff z k) j) (by rwa [hr.1]) (j := 0) one_pos
  rw [hr.1, hr.2] at key
  rw [← key]
  have hk : ∀ m ∈ [4, 6, 8], ∀ κ ∈ matchings m, [0, 2, 7].getD (m / 2 - 2) 0 ≤ keys.idxOf κ ∧
      keys.idxOf κ < [2, 7, 21].getD (m / 2 - 2) 0 := by decide +kernel
  obtain ⟨h5, h6⟩ := hk (s.ends + 4 - 2 * r) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
    omega) κ hκ
  rw [show (s.ends + 4 - 2 * r) / 2 - 2 = s.ends / 2 - r by omega] at h5 h6
  generalize keys.idxOf κ = k at h5 h6
  have s0 : ∀ a, scaled L a 0 = x * a := fun _ => rfl
  have s1 : ∀ a, scaled L a 1 = x * (x * a) := fun _ => rfl
  have s2 : ∀ a, scaled L a 2 = -(x * (x * a) + a) := fun _ => rfl
  have s3 : ∀ a, scaled L a 3 = x * -(x * (x * a) + a) := fun _ => rfl
  rw [attachSum, Lanes.val_total hL one_pos]
  cases s <;> interval_cases r <;> simp [ends] at h4 h8 h5 h6 <;> cases b <;>
    interval_cases k <;> simp only [Lanes.item_eq, termTable, List.getD_cons_succ,
      List.getD_cons_zero, attach, coeff, Lanes.call_eq, s0, s1, s2, s3, ha, hp, hq, hu, hv, h0,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, Bool.toNat_false, Bool.toNat_true,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceDiv, Nat.reduceMod,
      cond_false, cond_true] <;> ring

variable {L : Lanes E} {A : Disc} {s : Row E}

/-- The rim of the disc in a lane is read from the next place. -/
theorem holds_turn (h : Holds x val A (s.coeff z) j) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (h4 : 4 ≤ A.rim.length) : Holds x val (A.rotate 1) (s.turn.coeff z) j :=
  (h.rotate hA hnd h4).congr (by rwa [length_rim_rotate]) fun k hk => by rw [coeff_turn z s hk]

/-- The coefficients after a letter. -/
def act (L : Lanes E) (i : ℕ) (s : Row E) : Row E :=
  let p := L.times
  let q := fun a => L.times (L.times a)
  let v := fun a => L.neg (L.times (L.times (L.times a)))
  let t : Row E := (i / 6).rec s fun _ s => s.turn
  let r := i % 6 / 2 + 1
  (i % 2).rec (t.attach L.zero L.add p q L.neg v r) fun _ _ => t.attach L.zero L.add q p v L.neg r

/-- **The coefficients of all discs after the same letter is read on each of them.** -/
theorem holds_act (h : Holds x val A (s.coeff L.zero) j) (hL : L.Reads (x : S) val)
    (hj : j < L.width) (hA : A.IsWellFormed) (hnd : A.rim.Nodup) (hs : s.ends = A.rim.length)
    {i : ℕ} (h4 : 4 ≤ (A.act i).rim.length) (h8 : (A.act i).rim.length ≤ 8) :
    (s.act L i).ends = (A.act i).rim.length ∧
      Holds x val (A.act i) ((s.act L i).coeff L.zero) j := by
  have hl : ∀ n, (A.rotate n).rim.length = A.rim.length := length_rim_rotate A
  have h3 : 4 ≤ A.rim.length := hs ▸ by cases s <;> simp [ends]
  rw [length_rim_act (by omega)] at h4 h8 ⊢
  obtain ⟨t, ht⟩ : ∃ t : Row E, (i / 6).rec s (fun _ s => s.turn) = t := ⟨_, rfl⟩
  obtain ⟨hte, hth⟩ : t.ends = A.rim.length ∧
      Holds x val (A.rotate (i / 6)) (t.coeff L.zero) j := by
    rw [← ht]
    generalize i / 6 = n
    induction n with
    | zero => exact ⟨hs, by rwa [show A.rotate 0 = A by simp [Disc.rotate]]⟩
    | succ n ih =>
      have := holds_turn ih.2 (hA.rotate n) (List.nodup_rotate.2 hnd) ((hl n).symm ▸ h3)
      rw [rotate_rotate] at this
      exact ⟨(ends_turn _).trans ih.1, this⟩
  have key : ∀ {b : Bool} {p q u v : E → E},
      (∀ a, val (p a) j = x ^ (bif b then 2 else 1) * val a j) →
      (∀ a, val (q a) j = x ^ (bif b then 1 else 2) * val a j) →
      (∀ a, val (u a) j = -x ^ (bif b then 3 else 0) * val a j) →
      (∀ a, val (v a) j = -x ^ (bif b then 0 else 3) * val a j) →
      (t.attach L.zero L.add p q u v (i % 6 / 2 + 1)).ends = A.rim.length + 2 - 2 * (i % 6 / 2) ∧
        Holds x val ((A.rotate (i / 6)).attach (i % 6 / 2 + 1) b)
          ((t.attach L.zero L.add p q u v (i % 6 / 2 + 1)).coeff L.zero) j := by
    intro b p q u v hp hq hu hv
    refine ⟨(ends_attach t (by omega) (by omega) (by omega) (by omega)).trans (by omega),
      (HasVector.attach hth (hA.rotate _) (List.nodup_rotate.2 hnd) (by omega)
        (by rw [hl]; omega) (by rw [hl]; omega) _).congr fun κ hκ => ?_⟩
    rw [length_rim_attach_sub (by omega) (by rw [hl]; omega), hl, ← hte] at hκ
    rw [val_coeff_attach (hL.zero j hj) (fun a b => hL.add a b j hj) b hp hq hu hv t (by omega)
      (by omega) (by omega) (by omega) hκ, hl, hte, show ((A.rotate (i / 6)).attach
        (i % 6 / 2 + 1) b).size = (A.rotate (i / 6)).size + 1 from rfl, pow_succ, mul_assoc,
      x.inv_mul_cancel_left]
    simp only [attachVector, Finset.mul_sum, mul_assoc]
  have hx : ∀ a, val (L.times a) j = x * val a j := fun a => hL.times a j hj
  have hn : ∀ a, val (L.neg a) j = -val a j := fun a => hL.neg a j hj
  rw [Disc.act, act, ht]
  obtain h | h := Nat.mod_two_eq_zero_or_one i <;> rw [h]
  · exact key (by simp [hx]) (by simp [hx, pow_two, mul_assoc]) (by simp [hn])
      (by simp [hx, hn, pow_succ, mul_assoc])
  · exact key (by simp [hx, pow_two, mul_assoc]) (by simp [hx])
      (by simp [hx, hn, pow_succ, mul_assoc]) (by simp [hn])

end Row

end RefinedNotions.JonesUnknot
