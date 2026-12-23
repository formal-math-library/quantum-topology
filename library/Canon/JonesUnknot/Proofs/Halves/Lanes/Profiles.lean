/-
The profiles of many discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Blocks
import Canon.JonesUnknot.Proofs.Halves.Lanes.Words
import Canon.JonesUnknot.Proofs.Halves.Profiles

/-!
# Profiles of many discs at once

The gains of many discs with up to eight arcs on their rims are found letter by letter, all at once.
The block `64 * e + 16 * t + 8 * o + g` of a long number tells for which discs a strand that enters
at the end `e` gains at least `t - 1` at the region before the end `g`, where `o = 1` if the strand
passes above the crossings and `o = 0` if it passes below them.

* `RefinedNotions.JonesUnknot.Disc.HasGain`: the gain that belongs to a block.
* `RefinedNotions.JonesUnknot.Profiles.readLetter`: the gains after all discs get the same letter.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.hasGain_step`: they are gains of the new discs.
-/

namespace RefinedNotions.JonesUnknot

open Lanes

namespace Profiles

section Program

variable (N : ℕ)

/-- The regions with the numbers below `a`. -/
def below (a : ℕ) : ℕ := copies (8 * N) (full N a) 6

/-- The `m` regions are counted from the region `a` on. -/
def turnRegions (m a x : ℕ) : ℕ :=
  (fun y => (x ^^^ y) >>> (a * N) ||| y <<< ((m - a) * N)) (x &&& below N a)

/-- The rim with `m` places is read from the place `a` on. -/
def turnRim (m a x : ℕ) : ℕ :=
  turnRegions N m a (x >>> (64 * a * N) ||| low (64 * a * N) x <<< (64 * (m - a) * N))

/-- At the regions next to a region the gains are smaller by one at most. -/
def widen (m x : ℕ) : ℕ :=
  (fun y => x ||| turnRegions N m 1 y ||| turnRegions N m (m - 1) y)
    ((x &&& copies (64 * N) (full N 48 <<< (16 * N)) 3) >>> (16 * N))

/-- The gains at all regions, if those next to each other have not been compared. -/
def widenAll (m : ℕ) : ℕ → ℕ := (widen N m)^[m / 2 - 1]

/-- The gains at one end, larger by one. -/
def raise (x : ℕ) : ℕ := low (64 * N) (x <<< (16 * N)) ||| low (16 * N) x

/-- The gains at the end `e` before the first crossing. -/
def zeros (m e : ℕ) : ℕ :=
  copies (8 * N) (full N 1 <<< (e * N) ||| full N 1 <<< ((e + 1) % m * N)) 2

/-- The strands at the darts of the parity `p` of a new crossing, for the labels `b`. -/
def sides (b p : ℕ) : ℕ :=
  (fun c => if p = 1 then copies (16 * N) (copies N c 3 ||| copies N b 3 <<< (8 * N)) 2 else
    copies (16 * N) (copies N b 3 ||| copies N c 3 <<< (8 * N)) 2) (full N 1 ^^^ b)

/-- The gains at the new ends of discs with `m` arcs on their rims, when a crossing with the labels
`b` is added that meets `r` arcs and `y` has the gains at the old ends. -/
def newEnds (b m r y : ℕ) : ℕ :=
  (List.range (4 - r)).foldr (fun e z => (zeros N m e ||| (sides N b ((r + e) % 2) &&& raise N
    (if (r + e + 2) % 4 < r then low (64 * N) (y >>> (64 * (r - 1 - (r + e + 2) % 4) * N)) else
      zeros N m ((r + e + 2) % 4 - r)))) <<< (64 * e * N) ||| z) 0

/-- The regions that are left when a crossing is added that meets `r` arcs have new numbers. -/
def renamed (r x : ℕ) : ℕ :=
  (x &&& below N 1) ||| ((x ^^^ (x &&& below N r)) <<< (4 * N)) >>> (2 * r * N)

/-- The gains after a crossing with the labels `b` is added to discs with `m` arcs on their rims so
that it meets `r` of them. -/
def attach (b m r x : ℕ) : ℕ :=
  (fun y => newEnds N b (m + 4 - 2 * r) r y ||| (y >>> (64 * r * N)) <<< (64 * (4 - r) * N))
    (renamed N r x)

/-- The gains after discs with eight arcs on their rims get a clasp on the first two of them. -/
def clasp (x : ℕ) : ℕ :=
  (fun y => zeros N 8 0 ||| (y >>> (128 * N)) <<< (64 * N) ||| zeros N 8 7 <<< (448 * N))
    ((x &&& below N 1) <<< (7 * N) ||| (x ^^^ (x &&& below N 2)) >>> (1 * N))

/-- The gains after discs with `m` arcs on their rims get the crossings of a letter of the kind `q`
with the labels `b` on the first of them. -/
def extend (b m q x : ℕ) : ℕ := if q < 6 then attach N b m (3 - q / 2) x else clasp N x

/-- The gains after discs with `m` arcs on their rims get the letter `i`. -/
def readLetter (m i x : ℕ) : ℕ :=
  widenAll N (endsAfter m i) (extend N (full N (i % 2)) m (letterKind i)
    (turnRim N m (letterPlace i % m) (low (64 * m * N) x)))

end Program

variable {N j u m a x y : ℕ}

section Blocks

variable (hj : j < N)
include hj

/-- The regions counted from another one on. -/
theorem mem_turnRegions (hx : ∀ v ∈ blocks N j x, v < 512) (ha : a ≤ m) (hm : m ≤ 8)
    (h : u ∈ blocks N j (turnRegions N m a x)) : ∃ v ∈ blocks N j x, v / 8 = u / 8 ∧
      (u % 8 + a = v % 8 ∨ v % 8 < a ∧ u % 8 + a = v % 8 + m) := by
  simp only [turnRegions, below, mem_blocks_or, mem_blocks_shiftRight, mem_blocks_xor_and,
    mem_blocks_shiftLeft hj, mem_blocks_and, mem_blocks_copies hj, mem_blocks_full hj] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h1, -, h2⟩
  · have := hx _ h
    exact ⟨_, h, by omega⟩
  · exact ⟨_, h1, by omega⟩

/-- The rim read from another place on. -/
theorem mem_turnRim (hx : ∀ v ∈ blocks N j x, v < 64 * m) (ha : a ≤ m) (hm : m ≤ 8)
    (h : u ∈ blocks N j (turnRim N m a x)) : u < 64 * m ∧ ∃ v ∈ blocks N j x,
      v / 8 % 8 = u / 8 % 8 ∧ (u / 64 + a = v / 64 ∨ u / 64 + a = v / 64 + m) ∧
        (u % 8 + a = v % 8 ∨ v % 8 < a ∧ u % 8 + a = v % 8 + m) := by
  have key : ∀ {v}, v ∈ blocks N j (x >>> (64 * a * N) ||| low (64 * a * N) x <<<
      (64 * (m - a) * N)) → v < 64 * m ∧ ∃ w ∈ blocks N j x, w % 64 = v % 64 ∧
        (v / 64 + a = w / 64 ∨ v / 64 + a = w / 64 + m) := fun {v} h => by
    simp only [mem_blocks_or, mem_blocks_shiftRight, mem_blocks_shiftLeft hj,
      mem_blocks_low hj] at h
    rcases h with h | ⟨h, h1, h2⟩
    · have := hx _ h
      exact ⟨by omega, _, h, by omega⟩
    · exact ⟨by omega, _, h2, by omega⟩
  obtain ⟨v, h1, h2, h3⟩ := mem_turnRegions hj (fun v h => (key h).1.trans_le (by omega)) ha hm h
  obtain ⟨h4, w, h5, h6, h7⟩ := key h1
  exact ⟨by omega, w, h5, by omega⟩

/-- The regions next to others. -/
theorem mem_widen (hm : 0 < m) (h8 : m ≤ 8) (h : u ∈ blocks N j (widen N m x)) :
    u ∈ blocks N j x ∨ ∃ v ∈ blocks N j x, v / 8 = u / 8 + 2 ∧ v / 64 = u / 64 ∧
      (v % 8 < m → u % 8 < m) ∧ (u % 8 + 1 = v % 8 ∨ u % 8 + 1 = v % 8 + m ∨ u % 8 = v % 8 + 1 ∨
        u % 8 + m = v % 8 + 1) := by
  have key : ∀ {v}, v ∈ blocks N j
      ((x &&& copies (64 * N) (full N 48 <<< (16 * N)) 3) >>> (16 * N)) →
        v < 512 ∧ v + 16 ∈ blocks N j x ∧ (v + 16) / 64 = v / 64 := fun {v} h => by
    simp only [mem_blocks_shiftRight, mem_blocks_and, mem_blocks_copies hj, mem_blocks_shiftLeft hj,
      mem_blocks_full hj] at h
    exact ⟨by omega, h.1, by omega⟩
  simp only [widen, mem_blocks_or] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · obtain ⟨v, h1, h2, h3⟩ := mem_turnRegions hj (fun v h => (key h).1) hm h8 h
    obtain ⟨h4, h5, h6⟩ := key h1
    exact Or.inr ⟨_, h5, by omega⟩
  · obtain ⟨v, h1, h2, h3⟩ := mem_turnRegions hj (fun v h => (key h).1) (Nat.sub_le m 1) h8 h
    obtain ⟨h4, h5, h6⟩ := key h1
    exact Or.inr ⟨_, h5, by omega⟩

/-- The gains that are larger by one. -/
theorem mem_raise (h : u ∈ blocks N j (raise N x)) :
    u < 64 ∧ ∃ v ∈ blocks N j x, v % 16 = u % 16 ∧ u / 16 ≤ v / 16 + 1 := by
  simp only [raise, mem_blocks_or, mem_blocks_shiftLeft hj, mem_blocks_low hj] at h
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1⟩
  · exact ⟨h, _, h2, by omega⟩
  · exact ⟨by omega, _, h1, by omega⟩

/-- The regions on both sides of an end. -/
theorem mem_zeros {e : ℕ} (h : u ∈ blocks N j (zeros N m e)) :
    u < 32 ∧ (u % 8 = e ∨ u % 8 = (e + 1) % m) := by
  simp only [zeros, mem_blocks_or, mem_blocks_shiftLeft hj, mem_blocks_copies hj,
    mem_blocks_full hj] at h
  omega

/-- The strand above the other one at a crossing. -/
theorem mem_sides {b p : ℕ} (h : u ∈ blocks N j (sides N b p)) :
    (b.testBit j == (p == 1)) = (u / 8 % 2 == 1) := by
  have hc : (full N 1 ^^^ b).testBit j = !b.testBit j := by
    rw [Nat.testBit_xor, full, one_mul, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      decide_eq_true hj, Bool.true_xor]
  have hu : u / 8 % 2 = 1 ↔ 8 ≤ u % 16 := by omega
  unfold sides at h
  rw [Bool.eq_iff_iff, beq_iff_eq (b := 1), hu]
  split_ifs at h with hp <;>
    simp only [mem_blocks_or, mem_blocks_shiftLeft hj, mem_blocks_copies hj, mem_blocks_mask hj,
      hc] at h <;> cases hb : b.testBit j <;> simp_all

/-- A strand from a new end goes on to an old end, or to another new one. -/
theorem mem_newEnds {b r : ℕ} (h : u ∈ blocks N j (newEnds N b m r y)) :
    ∃ e < 4 - r, ∃ w < 64, u = 64 * e + w ∧ (w ∈ blocks N j (zeros N m e) ∨
      (b.testBit j == ((r + e) % 2 == 1)) = (w / 8 % 2 == 1) ∧
        ∃ v ∈ blocks N j (if (r + e + 2) % 4 < r then
          low (64 * N) (y >>> (64 * (r - 1 - (r + e + 2) % 4) * N)) else
            zeros N m ((r + e + 2) % 4 - r)), v % 16 = w % 16 ∧ w / 16 ≤ v / 16 + 1) := by
  have key : ∀ (l : List ℕ) (f : ℕ → ℕ), u ∈ blocks N j (l.foldr (fun e z => f e ||| z) 0) →
      ∃ e ∈ l, u ∈ blocks N j (f e) := fun l f h => by
    induction l with
    | nil => simp [mem_blocks] at h
    | cons a l ih =>
      rw [List.foldr_cons, mem_blocks_or] at h
      rcases h with h | h
      · exact ⟨a, List.mem_cons_self, h⟩
      · obtain ⟨e, he, h⟩ := ih h
        exact ⟨e, List.mem_cons_of_mem _ he, h⟩
  obtain ⟨e, he, h⟩ := key _ _ h
  rw [mem_blocks_shiftLeft hj, mem_blocks_or, mem_blocks_and] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨e, List.mem_range.1 he, u - 64 * e, ?_, (Nat.add_sub_of_le h1).symm, ?_⟩
  · rcases h2 with h2 | ⟨-, h2⟩
    · exact (mem_zeros hj h2).1.trans (by norm_num)
    · exact (mem_raise hj h2).1
  · exact h2.imp_right fun h => ⟨mem_sides hj h.1, (mem_raise hj h.2).2⟩

/-- The old regions with their new numbers. -/
theorem mem_renamed {r : ℕ} (hx : ∀ v ∈ blocks N j x, v < 64 * m ∧ v % 8 < m) (h4 : r < 4)
    (hr : r < m) (hm : m + 4 - 2 * r ≤ 8) (h8 : m ≤ 8) (h : u ∈ blocks N j (renamed N r x)) :
    ∃ v ∈ blocks N j x, v / 8 = u / 8 ∧
      (v % 8 = 0 ∧ u % 8 = 0 ∨ r ≤ v % 8 ∧ u % 8 + 2 * r = v % 8 + 4) := by
  simp only [renamed, below, mem_blocks_or, mem_blocks_shiftRight, mem_blocks_xor_and,
    mem_blocks_shiftLeft hj, mem_blocks_and, mem_blocks_copies hj, mem_blocks_full hj] at h
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · exact ⟨_, h, by omega⟩
  · have := hx _ h1
    exact ⟨_, h1, by omega⟩

/-- The gains of the old ends have new places, and those of the new ones are small. -/
theorem mem_clasp (hx : ∀ v ∈ blocks N j x, v < 512) (h : u ∈ blocks N j (clasp N x)) :
    (∃ e, (e = 0 ∨ e = 7) ∧ u / 64 = e ∧ u % 64 < 32 ∧ (u % 8 = e ∨ u % 8 = (e + 1) % 8)) ∨
      64 ≤ u ∧ ∃ v ∈ blocks N j x, 128 ≤ v ∧ v / 8 = u / 8 + 8 ∧
        (v % 8 = 0 ∧ u % 8 = 7 ∨ 2 ≤ v % 8 ∧ u % 8 + 1 = v % 8) := by
  simp only [clasp, below, mem_blocks_or, mem_blocks_shiftRight, mem_blocks_xor_and,
    mem_blocks_shiftLeft hj, mem_blocks_and, mem_blocks_copies hj, mem_blocks_full hj] at h
  rcases h with (h | ⟨h, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩) | ⟨h, h1⟩
  · have := mem_zeros hj h
    exact Or.inl ⟨0, Or.inl rfl, by omega⟩
  · exact Or.inr ⟨h, _, h2, by omega⟩
  · have := hx _ h1
    exact Or.inr ⟨h, _, h1, by omega⟩
  · have := mem_zeros hj h1
    exact Or.inl ⟨7, Or.inr rfl, by omega⟩

end Blocks

end Profiles

namespace Disc

open Profiles

variable {A : Disc} {N M j x : ℕ}

/-- The block `u = 64 * e + 16 * t + 8 * o + g` belongs to a gain of at least `t - 1` at the region
before the end `g`, for a strand that enters the disc at the end `e`. -/
def HasGain (A : Disc) (u : ℕ) : Prop := u < 64 * A.rim.length ∧ u % 8 < A.rim.length ∧
  A.Gains (u / 8 % 2 == 1) (u / 64) ((u / 16 % 4 : ℕ) - 1) (u % 8)

/-- The rim is read from another place. -/
theorem hasGain_turnRim (hA : A.IsWellFormed) (hj : j < N) {a : ℕ} (ha : a ≤ A.rim.length)
    (h8 : A.rim.length ≤ 8) (hx : ∀ v ∈ blocks N j x, A.HasGain v) :
    ∀ u ∈ blocks N j (turnRim N A.rim.length a x), (A.rotate a).HasGain u := fun u hu => by
  have key : ∀ v : ℕ, v / 8 % 8 = u / 8 % 8 → v / 8 % 2 = u / 8 % 2 ∧ v / 16 % 4 = u / 16 % 4 := by
    omega
  obtain ⟨h, v, h1, h2, h3, h4⟩ := mem_turnRim hj (fun v hv => (hx v hv).1) ha h8 hu
  obtain ⟨h5, h6, h7⟩ := hx v h1
  rw [(key v h2).1, (key v h2).2] at h7
  rw [HasGain, length_rim_rotate]
  refine ⟨h, ?_,
    Gains.rotate (h7.of_eq (h3.imp_right Or.inl) (h4.imp_right fun h => Or.inl h.2)) hA⟩
  clear h2 h3
  omega

/-- The gains at the regions next to others. -/
theorem IsGrown.hasGain_widen (hA : A.IsGrown M) (hj : j < N) (h0 : 0 < A.rim.length)
    (h8 : A.rim.length ≤ 8) (hx : ∀ v < 512, v ∈ blocks N j x → A.HasGain v) :
    ∀ u < 512, u ∈ blocks N j (widen N A.rim.length x) → A.HasGain u := fun u h hu => by
  rcases mem_widen hj h0 h8 hu with h1 | ⟨v, h1, h2, h3, h4, h5⟩
  · exact hx u h h1
  · obtain ⟨h6, h7, h9⟩ := hx v (by omega) h1
    refine ⟨by omega, h4 h7, ?_⟩
    have e1 : v / 8 % 2 = u / 8 % 2 := by omega
    have e2 : ((u / 16 % 4 : ℕ) : ℤ) - 1 = (v / 16 % 4 : ℕ) - 1 - 1 := by omega
    rw [e1, h3] at h9
    rw [e2]
    rw [← or_assoc] at h5
    rcases h5 with h5 | h5
    · exact hA.gains_next.2 (h9.of_eq (Or.inl rfl) (h5.imp_right Or.inl))
    · exact (hA.gains_next.1 h9).of_eq (Or.inl rfl) (h5.imp_right fun h => Or.inr h.symm)

/-- The gains at all regions. -/
theorem IsGrown.hasGain_widenAll (hA : A.IsGrown M) (hj : j < N) (h0 : 0 < A.rim.length)
    (h8 : A.rim.length ≤ 8) : ∀ {x}, (∀ v < 512, v ∈ blocks N j x → A.HasGain v) →
      ∀ u < 512, u ∈ blocks N j (widenAll N A.rim.length x) → A.HasGain u := by
  rw [widenAll]
  induction A.rim.length / 2 - 1 with
  | zero => exact fun hx => hx
  | succ k ih => exact fun hx => ih (hA.hasGain_widen hj h0 h8 hx)

/-- The gains of the new ends. -/
theorem IsGrown.hasGain_newEnds (hA : A.IsGrown M) (hj : j < N) {b r y : ℕ}
    (hr : 4 - r ≤ A.rim.length)
    (h1 : ∀ e < 4 - r, r ≤ (r + e + 2) % 4 →
      A.Gains (b.testBit j == ((r + e) % 2 == 1)) e 1 ((r + e + 2) % 4 - r) ∧
        A.Gains (b.testBit j == ((r + e) % 2 == 1)) e 1 ((r + e + 2) % 4 - r + 1))
    (h2 : ∀ e < 4 - r, (r + e + 2) % 4 < r → ∀ v ∈ blocks N j y, v / 64 = r - 1 - (r + e + 2) % 4 →
      (b.testBit j == ((r + e) % 2 == 1)) = (v / 8 % 2 == 1) → v % 8 < A.rim.length ∧
        A.Gains (v / 8 % 2 == 1) e (v / 16 % 4 : ℕ) (v % 8)) :
    ∀ u ∈ blocks N j (newEnds N b A.rim.length r y), A.HasGain u := fun u hu => by
  obtain ⟨e, he, w, hw, rfl, h⟩ := mem_newEnds hj hu
  have e1 : (64 * e + w) / 8 % 2 = w / 8 % 2 := by omega
  have e2 : (64 * e + w) / 16 % 4 = w / 16 := by omega
  have e3 : (64 * e + w) / 64 = e := by omega
  have e4 : (64 * e + w) % 8 = w % 8 := by omega
  -- the regions on both sides of an end
  have key : ∀ {o t g i}, g < A.rim.length → A.Gains o e t g ∧ A.Gains o e t (g + 1) →
      (i = g ∨ i = (g + 1) % A.rim.length) → i < A.rim.length ∧ A.Gains o e t i := by
    rintro o t g i hg ⟨h3, h4⟩ (rfl | rfl)
    · exact ⟨hg, h3⟩
    · refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rwa [← gains_mod, Nat.mod_mod, gains_mod]
  rw [HasGain, e1, e2, e3, e4]
  refine ⟨by omega, ?_⟩
  rcases h with h | ⟨h3, v, h4, h5, h6⟩
  · obtain ⟨h3, h4⟩ := mem_zeros hj h
    obtain ⟨h5, h6⟩ := key (by omega) (hA.gains_self (w / 8 % 2 == 1) e) h4
    exact ⟨h5, h6.of_le (by omega)⟩
  · split_ifs at h4 with hq
    · rw [mem_blocks_low hj, mem_blocks_shiftRight] at h4
      obtain ⟨h7, h4⟩ := h4
      have f1 : (v + 64 * (r - 1 - (r + e + 2) % 4)) / 8 % 2 = w / 8 % 2 := by omega
      have f2 : (v + 64 * (r - 1 - (r + e + 2) % 4)) / 16 % 4 = v / 16 := by omega
      have f3 : (v + 64 * (r - 1 - (r + e + 2) % 4)) % 8 = w % 8 := by omega
      obtain ⟨h8, h9⟩ := h2 e he hq _ h4 (by omega) (by rw [f1, h3])
      rw [f1, f2, f3] at h9
      exact ⟨f3 ▸ h8, h9.of_le (by omega)⟩
    · obtain ⟨h7, h8⟩ := mem_zeros hj h4
      rw [← h3]
      obtain ⟨h9, h10⟩ := key (by omega) (h1 e he (not_lt.1 hq)) h8
      rw [show v % 8 = w % 8 by omega] at h9 h10
      exact ⟨h9, h10.of_le (by omega)⟩

/-- **The gains of a disc with one more crossing.** -/
theorem IsGrown.hasGain_attach (hA : A.IsGrown M) (hj : j < N) {b r : ℕ} {b' : Bool}
    (hb : b.testBit j = b') (h0 : 0 < r) (h4 : r < 4) (hr : r < A.rim.length)
    (hM : (A.attach r b').rim.length ≤ M) (h8 : A.rim.length ≤ 8)
    (h8' : A.rim.length + 4 - 2 * r ≤ 8) (hx : ∀ v ∈ blocks N j x, A.HasGain v) :
    ∀ u ∈ blocks N j (Profiles.attach N b A.rim.length r x), (A.attach r b').HasGain u := by
  have hl := length_rim_attach_sub (A := A) (b := b') h4.le hr.le
  have hA' := hA.attach h0 h4 hr b' hM
  -- the gains of the old ends at the regions with new numbers
  have hy : ∀ v ∈ blocks N j (renamed N r x), v / 64 < A.rim.length ∧
      v % 8 < A.rim.length + 4 - 2 * r ∧ ∃ g, r ≤ g ∧ g ≤ A.rim.length ∧
        A.Gains (v / 8 % 2 == 1) (v / 64) ((v / 16 % 4 : ℕ) - 1) g ∧
          (v % 8 = g + 4 - 2 * r ∨ g + 4 - 2 * r = v % 8 + (A.rim.length + 4 - 2 * r)) := by
    intro v hv
    obtain ⟨w, h1, h2, h3⟩ :=
      mem_renamed hj (fun w hw => ⟨(hx w hw).1, (hx w hw).2.1⟩) h4 hr h8' h8 hv
    obtain ⟨h5, h6, h7⟩ := hx w h1
    have e1 : w / 8 % 2 = v / 8 % 2 := by rw [h2]
    have e2 : w / 16 % 4 = v / 16 % 4 := by omega
    have e3 : w / 64 = v / 64 := by omega
    rw [e1, e2, e3] at h7
    rcases h3 with ⟨h3, h9⟩ | ⟨h3, h9⟩
    · exact ⟨by omega, by omega, _, hr.le, le_rfl, h7.of_eq (Or.inl rfl) (by omega), by omega⟩
    · exact ⟨by omega, by omega, _, h3, h6.le, h7, by omega⟩
  intro u hu
  rw [Profiles.attach, mem_blocks_or, mem_blocks_shiftLeft hj, mem_blocks_shiftRight] at hu
  rcases hu with hu | ⟨h1, h2⟩
  · rw [← hl] at hu
    refine hA'.hasGain_newEnds hj (by omega) (fun e he hq => ?_) (fun e he hq v hv h1 h2 => ?_) u hu
    · exact (hA.gains_attach_new h0 h4 hr hM he (congrArg (· == _) hb.symm)).1 hq
    · obtain ⟨-, h10, g, h11, h12, h13, h14⟩ := hy v hv
      rw [h1] at h13
      have h15 := (hA.gains_attach_new h0 h4 hr hM he (hb ▸ h2)).2 hq h11 h12 h13
      rw [sub_add_cancel] at h15
      rw [hl]
      exact ⟨h10, h15.of_eq (Or.inl rfl) (hl ▸ h14.imp_right Or.inr)⟩
  · obtain ⟨h3, h5, g, h6, h7, h9, h10⟩ := hy _ h2
    have h11 := hA.gains_attach h0 h4 hr hM (by omega) h3 h6 h7 h9
    generalize hv : u - 64 * (4 - r) + 64 * r = v at *
    have f1 : v / 8 % 2 = u / 8 % 2 := by omega
    have f2 : v / 16 % 4 = u / 16 % 4 := by omega
    have f3 : v / 64 + 4 - 2 * r = u / 64 := by omega
    have f4 : v % 8 = u % 8 := by omega
    rw [f1, f2, f3] at h11
    rw [f4] at h5 h10
    rw [HasGain, hl]
    exact ⟨by omega, h5, h11.of_eq (Or.inl rfl) (hl ▸ h10.imp_right Or.inr)⟩

/-- **The gains of a disc with a clasp** on the first two of its eight ends. -/
theorem IsGrown.gains_clasp (hA : A.IsGrown 10) (h8 : A.rim.length = 8) {o : Bool} {e g : ℕ} {t : ℤ}
    (he : 2 ≤ e) (he' : e < 8) (hg : 2 ≤ g) (hg' : g ≤ 8) (h : A.Gains o e t g) (b b' : Bool) :
    (((A.attach 1 b).rotate 1).attach 3 b').Gains o (e - 1) t (g - 1) := by
  have hl : (A.attach 1 b).rim.length = 10 := by rw [length_rim_attach, h8]
  have hB := hA.attach one_pos (by norm_num) (by omega) b hl.le
  have h1 := hA.gains_attach one_pos (by norm_num) (by omega) hl.le (e := e) (g := g) (by omega)
    (by omega) (by omega) (by omega) h
  have h2 : ((A.attach 1 b).rotate 1).Gains o (e + 1) t (g + 1) := Gains.rotate h1 hB.isWellFormed
  have h3 := (hB.rotate 1).gains_attach (r := 3) (b := b') (by norm_num) (by norm_num)
    (by rw [length_rim_rotate]; omega) (by rw [length_rim_attach, length_rim_rotate]; omega)
    (e := e + 1) (g := g + 1) (by omega) (by rw [length_rim_rotate]; omega) (by omega)
    (by rw [length_rim_rotate]; omega) h2
  exact h3

/-- **The gains after the crossings of a letter** are added on the first ends. -/
theorem IsGrown.hasGain_extend (hA : A.IsGrown 10) (hj : j < N) {b q : ℕ}
    (hb : b.testBit j = (q % 2 == 1)) (h4 : 4 ≤ A.rim.length) (h8 : A.rim.length ≤ 8)
    (hq : if q < 6 then A.rim.length + 2 * (q / 2) ≤ 10 else A.rim.length = 8)
    (hx : ∀ v ∈ blocks N j x, A.HasGain v) :
    ∀ u ∈ blocks N j (extend N b A.rim.length q x), (A.receiveKind q).HasGain u := by
  unfold extend receiveKind
  split_ifs at hq ⊢ with h
  · exact hA.hasGain_attach hj hb (by omega) (by omega) (by omega)
      (by rw [length_rim_attach_sub] <;> omega) h8 (by omega) hx
  · have hB := (hA.attach one_pos (by norm_num) (by omega) (q % 2 == 1)
      (by rw [length_rim_attach, hq]; norm_num)).rotate 1
    have hl : (((A.attach 1 (q % 2 == 1)).rotate 1).attach 3 (!(q % 2 == 1))).rim.length = 8 := by
      rw [length_rim_attach, length_rim_rotate, length_rim_attach, hq]
    have hB' := hB.attach (r := 3) (by norm_num) (by norm_num)
      (by rw [length_rim_rotate, length_rim_attach, hq]; norm_num) (!(q % 2 == 1)) (by omega)
    intro u hu
    rw [HasGain, hl]
    rcases mem_clasp hj (fun v hv => (hx v hv).1.trans_le (by omega)) hu with
      ⟨e, he, h1, h2, h3⟩ | ⟨h1, v, h2, h3, h4, h5⟩
    · obtain ⟨h4, h5⟩ := hB'.gains_self (u / 8 % 2 == 1) e
      refine ⟨by omega, by omega, h1 ▸ ?_⟩
      rcases h3 with h3 | h3
      · rw [h3]
        exact h4.of_le (by omega)
      · exact (h5.of_eq (Or.inl rfl) (by omega)).of_le (by omega)
    · obtain ⟨h6, h7, h9⟩ := hx v h2
      refine ⟨by omega, by omega, ?_⟩
      rw [show v / 8 % 2 = u / 8 % 2 by omega, show v / 16 % 4 = u / 16 % 4 by omega] at h9
      rw [show u / 64 = v / 64 - 1 by omega]
      rcases h5 with ⟨h5, h10⟩ | ⟨h5, h10⟩
      · rw [h10]
        exact hA.gains_clasp hq (by omega) (by omega) (g := 8) (by omega) le_rfl
          (h9.of_eq (Or.inl rfl) (by omega)) _ _
      · rw [show u % 8 = v % 8 - 1 by omega]
        exact hA.gains_clasp hq (by omega) (by omega) h5 (by omega) h9 _ _

/-- A letter can be read on up to eight ends if there are not more than eight afterwards. -/
theorem kind_of_endsAfter_le {m i : ℕ} (hi : CanRead m i) (h : endsAfter m i ≤ 8) :
    if letterKind i < 6 then m + 2 * (letterKind i / 2) ≤ 10 else m = 8 := by
  unfold letterKind
  unfold endsAfter at h
  rcases hi with ⟨h1, -⟩ | ⟨h1, -, h2⟩
  · rw [if_pos h1] at h
    rw [if_pos h1, if_pos (by omega)]
    omega
  · rw [if_neg (not_lt.2 h1), if_neg (by omega)]
    exact h2

/-- **The gains after a letter** that all discs get. -/
theorem IsGrown.hasGain_step (hA : A.IsGrown 10) (hj : j < N) (h4 : 4 ≤ A.rim.length)
    (h8 : A.rim.length ≤ 8) {i : ℕ} (hi : CanRead A.rim.length i)
    (hi' : endsAfter A.rim.length i ≤ 8) (hx : ∀ v < 512, v ∈ blocks N j x → A.HasGain v) :
    ∀ u < 512, u ∈ blocks N j (readLetter N A.rim.length i x) → (A.step i).HasGain u := by
  have hy := hasGain_turnRim hA.isWellFormed hj (a := letterPlace i % A.rim.length)
    (x := low (64 * A.rim.length * N) x) (Nat.mod_lt _ (by omega)).le h8 fun v hv => by
      rw [mem_blocks_low hj] at hv
      exact hx v (by omega) hv.2
  have h0 : 0 < endsAfter A.rim.length i := by
    unfold endsAfter
    split_ifs <;> omega
  have hk := kind_of_endsAfter_le hi hi'
  have hb : (full N (i % 2)).testBit j = (letterKind i % 2 == 1) := by
    have h1 := mem_blocks_full (u := 0) (k := i % 2) hj
    rw [mem_blocks, zero_mul, zero_add] at h1
    rw [Bool.eq_iff_iff, h1, beq_iff_eq, letterKind]
    split_ifs <;> omega
  have hA' := hA.step h4 h8 hi
  rw [readLetter, ← length_rim_step hi] at *
  refine hA'.hasGain_widenAll hj h0 hi' fun v _ hv => ?_
  rw [rotate_mod] at hy
  have hB := hA.rotate (letterPlace i)
  have hm := length_rim_rotate A (letterPlace i)
  rw [step_eq]
  generalize A.rotate (letterPlace i) = B at hy hB hm ⊢
  rw [← hm] at hv h4 h8 hk
  exact hB.hasGain_extend hj hb h4 h8 hk (hm ▸ hy) v hv

end Disc

end RefinedNotions.JonesUnknot
