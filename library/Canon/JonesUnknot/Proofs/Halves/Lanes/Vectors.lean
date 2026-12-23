/-
The state sums of many discs of knot diagrams at once.
-/
import Canon.JonesUnknot.Proofs.Halves.ClaspVector
import Canon.JonesUnknot.Proofs.Halves.Lanes.Words

/-!
# The vectors of many discs at once

The vectors of many discs, one in each lane, are the list of their coefficients at the matchings
without crossings of four, six and eight places.

* `RefinedNotions.JonesUnknot.Lanewise.Holds`: a lane contains the vector of a disc.
* `RefinedNotions.JonesUnknot.Lanewise.newCoeff`: the new coefficients after a letter.
* `RefinedNotions.JonesUnknot.Lanewise.Holds.step`: the vectors of all discs after a crossing is added
  to each of them.
-/

namespace RefinedNotions.JonesUnknot

open Disc
open Lanes (item call)

namespace Lanewise

/-- The matchings without crossings of four, six and eight places. -/
def keys : List (List ℕ) := matchingList 4 ++ matchingList 6 ++ matchingList 8

/-- The smoothings of a new crossing with the label `b` that make the matching `κ'`: the number
`4 * i + 2 * l + s` stands for the matching with the number `i` and the smoothing `s`, which closes
`l` circles. -/
def terms (r : ℕ) (b : Bool) (κ' : List ℕ) : List ℕ :=
  let m := κ'.length + 2 * r - 4
  (matchingList m).flatMap fun κ => [false, true].filterMap fun s =>
    if attachedList m r b s κ = κ' then
      some (4 * keys.idxOf κ + 2 * attachedLoops r b s κ + s.toNat) else none

/-- These numbers for the six kinds of crossings and for all matchings. -/
def termTable : List (List (List ℕ)) :=
  [[[10, 9, 16, 19, 24], [14, 13, 20, 23, 25], [30, 29, 48, 51, 60, 76], [34, 33, 52, 55, 72],
    [38, 37, 56, 59, 61, 80], [42, 41, 64, 67, 73, 81], [46, 45, 68, 71, 77]],
   [[8, 11, 18, 17, 25], [12, 15, 22, 21, 24], [28, 31, 50, 49, 61, 77], [32, 35, 54, 53, 73],
    [36, 39, 58, 57, 60, 81], [40, 43, 66, 65, 72, 80], [44, 47, 70, 69, 76]],
   [[0, 3, 5], [4], [8, 11, 17, 25], [12, 15, 21], [16], [20], [24], [28, 31, 49, 61, 77],
    [32, 35, 53, 73], [36, 39, 57, 81], [40, 43, 65], [44, 47, 69], [48], [52], [56], [60], [64],
    [68], [72], [76], [80]],
   [[2, 1, 4], [5], [10, 9, 16, 24], [14, 13, 20], [17], [21], [25], [30, 29, 48, 60, 76],
    [34, 33, 52, 72], [38, 37, 56, 80], [42, 41, 64], [46, 45, 68], [49], [53], [57], [61], [65],
    [69], [73], [77], [81]],
   [[], [], [0], [4], [1], [5], [], [8], [12], [16], [20], [24], [9], [13], [17], [], [21], [25],
    [], [], []],
   [[], [], [1], [5], [0], [4], [], [9], [13], [17], [21], [25], [8], [12], [16], [], [20], [24],
    [], [], []]]

/-- The numbers in the table are right. -/
theorem termTable_eq : ∀ m ∈ [4, 6, 8], ∀ q < 6, 4 ≤ m + 4 - 2 * (3 - q / 2) →
    m + 4 - 2 * (3 - q / 2) ≤ 8 → ∀ κ' ∈ matchingList (m + 4 - 2 * (3 - q / 2)),
      item [] (item [] termTable q) (keys.idxOf κ') = terms (3 - q / 2) (q % 2 == 1) κ' := by
  decide +kernel

/-- The numbers of the matchings after their places are turned by one. -/
def turnTable : List ℕ :=
  [1, 0, 5, 4, 6, 2, 3, 16, 14, 17, 12, 13, 18, 15, 19, 20, 7, 8, 9, 10, 11]

/-- The numbers in the table are right. -/
theorem turnTable_eq : ∀ κ ∈ keys,
    item 0 turnTable (keys.idxOf κ) = keys.idxOf (turnBack κ.length 1 κ) := by
  decide +kernel

/-- Each matching has a number in the table. -/
theorem length_keys : keys.length = turnTable.length := by decide +kernel

variable {E : Type} (L : Lanes E)

/-- The contribution of a smoothing, times `x`, where the number `2 * l + s` stands for the
smoothing `s`, which closes `l` circles. -/
def scaled (a : E) (t : ℕ) : E :=
  let b : E := (t / 2).rec (L.times a) fun _ _ => L.neg (L.add (L.times (L.times a)) a)
  (t % 2).rec b fun _ _ => L.times b

/-- The new coefficient at the matching with the number `k` after a crossing of the kind `q` is
added. -/
def attachSum (s : ℕ → E) (k q : ℕ) : E :=
  L.total (fun t => scaled L (call s (t / 4)) (t % 4)) (item [] (item [] termTable q) k)

/-- The new coefficient at the matching with the number `k` of eight places after a clasp with the
label `b` is added. -/
def claspSum (s : ℕ → E) (k : ℕ) (b : Bool) : E :=
  call (fun i => bif b then L.add (L.times (L.times (attachSum L s i 2))) (L.neg (L.times (s i)))
    else L.add (L.times (attachSum L s i 3))
      (L.neg (L.times (L.times (L.times (L.times (L.times (s i)))))))) (item 0 turnTable k)

/-- The new coefficient at the matching with the number `k` after a letter of the kind `q`. -/
def newCoeff (s : ℕ → E) (k q : ℕ) : E :=
  bif q.blt 6 then attachSum L s k q else bif k.blt 7 then L.zero else claspSum L s k (q % 2 == 1)

variable {L} {m r : ℕ} {κ κ' : List ℕ}

/-- The matchings without crossings of four, six and eight places have coefficients. -/
theorem mem_keys (hm : 4 ≤ m) (h : κ ∈ matchings m) : κ ∈ keys ∧ κ.length = m := by
  have key : ∀ m ∈ [0, 2, 4, 6, 8], 4 ≤ m → ∀ κ ∈ matchings m, κ ∈ keys ∧ κ.length = m := by
    decide +kernel
  exact key m (mem_of_mem_matchings h) hm κ h

variable {S : Type*} [CommRing S] {x : Sˣ} {val : E → ℕ → S}

/-- The lane `j` of the state `s` contains the vector of the disc `A`, multiplied by a power of
`x`. -/
def Holds (x : Sˣ) (val : E → ℕ → S) (A : Disc) (s : ℕ → E) (j : ℕ) : Prop :=
  A.HasVector x fun κ => ((x⁻¹ : Sˣ) : S) ^ A.size * val (s (keys.idxOf κ)) j

/-- The contribution of a smoothing. -/
theorem val_scaled (hL : L.Reads (x : S) val) (s : Bool) {l : ℕ} (hl : l ≤ 1) (a : E) {j : ℕ}
    (hj : j < L.width) : val (scaled L a (2 * l + s.toNat)) j =
      x * ((if s then (x : S) else 1) * (-(x : S) - ((x⁻¹ : Sˣ) : S)) ^ l * val a j) := by
  have hx := x.mul_inv
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · cases s <;> simp [scaled, hL.times _ j hj]
  · have h1 : val (L.neg (L.add (L.times (L.times a)) a)) j =
        x * ((-(x : S) - ((x⁻¹ : Sˣ) : S)) * val a j) := by
      rw [hL.neg _ j hj, hL.add _ _ j hj, hL.times _ j hj, hL.times _ j hj]
      linear_combination val a j * hx
    cases s
    · refine h1.trans ?_
      simp
    · refine (hL.times (L.neg (L.add (L.times (L.times a)) a)) j hj).trans ?_
      rw [h1, if_pos rfl, pow_one]
      ring

/-- The new coefficients are those of the disc with one more crossing, times `x`. -/
theorem val_attachSum (hL : L.Reads (x : S) val) {q : ℕ} (hq : q < 6) (hm : m ∈ [4, 6, 8])
    (h4 : 4 ≤ m + 4 - 2 * (3 - q / 2))
    (h8 : m + 4 - 2 * (3 - q / 2) ≤ 8) (s : ℕ → E)
    (hκ' : κ' ∈ matchings (m + 4 - 2 * (3 - q / 2))) {j : ℕ} (hj : j < L.width) :
    val (attachSum L s (keys.idxOf κ') q) j =
      x * attachVector x m (3 - q / 2) (q % 2 == 1) (fun κ => val (s (keys.idxOf κ)) j) κ' := by
  have hloops : ∀ m ∈ [4, 6, 8], ∀ r < 4, 0 < r → m + 4 - 2 * r ≤ 8 → ∀ κ ∈ matchingList m,
      ∀ b s : Bool, attachedLoops r b s κ ≤ 1 := by decide +kernel
  have hnodup : ∀ m, (matchingList m).Nodup := fun m => by
    unfold matchingList
    split <;> decide +kernel
  have hlen := (mem_keys h4 hκ').2
  rw [attachSum, termTable_eq m hm q hq h4 h8 κ' (List.mem_toFinset.1 hκ'), Lanes.val_total hL hj]
  obtain ⟨r, hr⟩ : ∃ r, 3 - q / 2 = r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (q % 2 == 1) = b := ⟨_, rfl⟩
  rw [hr, hb]
  rw [hr] at h4 h8 hlen
  have hm4 : 4 ≤ m := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have hm' : κ'.length + 2 * r - 4 = m := by omega
  rw [terms, hm', attachVector, matchings, List.sum_toFinset _ (hnodup m)]
  have key : ∀ l : List (List ℕ), (∀ κ ∈ l, κ ∈ matchingList m) →
      ((l.flatMap fun κ => [false, true].filterMap fun s =>
        if attachedList m r b s κ = κ' then
          some (4 * keys.idxOf κ + 2 * attachedLoops r b s κ + s.toNat) else none).map
            fun t => val (scaled L (call s (t / 4)) (t % 4)) j).sum =
      x * (l.map fun κ => val (s (keys.idxOf κ)) j *
        ((if attachedList m r b false κ = κ' then
            (-(x : S) - ((x⁻¹ : Sˣ) : S)) ^ attachedLoops r b false κ else 0) +
          if attachedList m r b true κ = κ' then
            (x : S) * (-(x : S) - ((x⁻¹ : Sˣ) : S)) ^ attachedLoops r b true κ else 0)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons κ l ih =>
      have h0 := hloops m hm r (by omega) (by omega) h8 κ (hl κ (by simp)) b
      have h1 : ∀ s : Bool, (4 * keys.idxOf κ + 2 * attachedLoops r b s κ + s.toNat) / 4 =
          keys.idxOf κ ∧ (4 * keys.idxOf κ + 2 * attachedLoops r b s κ + s.toNat) % 4 =
            2 * attachedLoops r b s κ + s.toNat := fun s => by
        have := h0 s
        have := s.toNat_lt
        omega
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        mul_add, ← ih fun κ hκ => hl κ (List.mem_cons_of_mem _ hκ)]
      refine congrArg (· + _) ?_
      simp only [List.filterMap_cons, List.filterMap_nil]
      split_ifs <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (h1 _).1,
        (h1 _).2, Lanes.call_eq, val_scaled hL _ (h0 _) _ hj, if_true, Bool.false_eq_true,
        if_false] <;> ring
  exact key _ fun κ hκ => hκ

variable {A : Disc} {s s' : ℕ → E} {j : ℕ}

/-- Only the elements in the lane matter. -/
theorem Holds.congr (h : Holds x val A s j) (h4 : 4 ≤ A.rim.length)
    (hs : ∀ k < turnTable.length, val (s k) j = val (s' k) j) : Holds x val A s' j :=
  HasVector.congr h fun κ hκ => by
    rw [hs _ (length_keys ▸ List.idxOf_lt_length_of_mem (mem_keys h4 hκ).1)]

/-- The rim of the disc in a lane is read from the next place. -/
theorem Holds.rotate (h : Holds x val A s j) (hA : A.IsWellFormed) (hnd : A.rim.Nodup)
    (h4 : 4 ≤ A.rim.length) : Holds x val (A.rotate 1) (fun k => s (item 0 turnTable k)) j := by
  refine (HasVector.rotate h hA hnd (by omega)).congr fun κ hκ => ?_
  rw [show (A.rotate 1).rim.length = A.rim.length from List.length_rotate _ _] at hκ
  obtain ⟨h1, h3⟩ := mem_keys h4 hκ
  beta_reduce
  rw [turnTable_eq κ h1, h3]
  rfl

/-- The new coefficients are those of the disc with a clasp, times `x ^ 2`. -/
theorem val_claspSum (hL : L.Reads (x : S) val) (s : ℕ → E) (b : Bool) (hκ : κ ∈ matchings 8)
    {j : ℕ} (hj : j < L.width) : val (claspSum L s (keys.idxOf κ) b) j =
      x ^ 2 * claspVector x b (fun κ => val (s (keys.idxOf κ)) j) (turnBack 8 1 κ) := by
  have hx := x.mul_inv
  obtain ⟨h1, h2⟩ := mem_keys (by norm_num) hκ
  have h3 := turnTable_eq κ h1
  have h4 := (turnBack_mem (by norm_num : 1 < 8) hκ).1
  have h5 : ∀ q b, q / 2 = 1 → (q % 2 == 1) = b →
      val (attachSum L s (keys.idxOf (turnBack 8 1 κ)) q) j =
        x * attachVector x 8 2 b (fun κ => val (s (keys.idxOf κ)) j) (turnBack 8 1 κ) :=
    fun q b hq hb => by
      have := val_attachSum (m := 8) (q := q) hL (by omega) (by decide) (by omega) (by omega) s
        (κ' := turnBack 8 1 κ) (by rwa [hq]) hj
      rwa [hq, hb] at this
  rw [h2] at h3
  rw [claspSum, Lanes.call_eq, h3, claspVector]
  cases b
  · rw [if_neg Bool.false_ne_true, cond_false, hL.add _ _ j hj, hL.neg _ j hj, hL.times _ j hj,
      h5 3 true rfl rfl]
    simp only [hL.times _ j hj]
    ring
  · rw [if_pos rfl, cond_true, hL.add _ _ j hj, hL.neg _ j hj, hL.times _ j hj, hL.times _ j hj,
      h5 2 false rfl rfl]
    simp only [hL.times _ j hj]
    linear_combination x * val (s (keys.idxOf (turnBack 8 1 κ))) j * hx

/-- The crossings of a letter of the kind `q` are added to the disc in a lane. -/
theorem Holds.receiveKind (h : Holds x val A s j) (hL : L.Reads (x : S) val) (hj : j < L.width)
    (hA : A.IsWellFormed) (hnd : A.rim.Nodup) (hm : A.rim.length ∈ [4, 6, 8]) {q : ℕ}
    (hq : if q < 6 then A.rim.length + 4 - 2 * (3 - q / 2) ∈ [4, 6, 8] else A.rim.length = 8) :
    Holds x val (A.receiveKind q) (fun k => newCoeff L s k q) j := by
  have hx := x.inv_mul
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold Disc.receiveKind
  split_ifs at hq ⊢ with h6
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    refine (HasVector.attach h hA hnd (by omega) (by omega) (by omega) _).congr fun κ hκ => ?_
    rw [length_rim_attach_sub (by omega) (by omega)] at hκ
    beta_reduce
    rw [newCoeff, Nat.blt_eq.mpr h6, cond_true,
      val_attachSum hL h6 (by simpa using hm) (by omega) (by omega) s hκ hj,
      show (A.attach (3 - q / 2) (q % 2 == 1)).size = A.size + 1 from rfl, pow_succ, mul_assoc,
      x.inv_mul_cancel_left]
    simp only [attachVector, Finset.mul_sum, mul_assoc]
  · refine (HasVector.clasp h hA hnd hq _).congr fun κ hκ => ?_
    have hl : (((A.attach 1 (q % 2 == 1)).rotate 1).attach 3 (!(q % 2 == 1))).rim.length = 8 := by
      rw [length_rim_attach_sub (by norm_num) (by
        rw [show (((A.attach 1 (q % 2 == 1)).rotate 1).rim.length = _) from List.length_rotate _ _,
          length_rim_attach_sub (by norm_num) (by omega)]
        omega),
        show (((A.attach 1 (q % 2 == 1)).rotate 1).rim.length = _) from List.length_rotate _ _,
        length_rim_attach_sub (by norm_num) (by omega), hq]
    rw [hl] at hκ
    have hlt : ∀ {n m : ℕ}, ¬ n < m → n.blt m = false := fun h =>
      Bool.eq_false_iff.2 fun h' => h (Nat.blt_eq.mp h')
    have h7 : ¬ keys.idxOf κ < 7 := by
      have : ∀ κ ∈ matchings 8, ¬ keys.idxOf κ < 7 := by decide +kernel
      exact this κ hκ
    beta_reduce
    rw [newCoeff, hlt h6, cond_false, hlt h7, cond_false, val_claspSum hL s _ hκ hj,
      show (((A.attach 1 (q % 2 == 1)).rotate 1).attach 3 (!(q % 2 == 1))).size = A.size + 2 from
        rfl]
    have hlin : ∀ (a : S) (w : List ℕ → S) (b : Bool) (κ : List ℕ),
        claspVector x b (fun κ => a * w κ) κ = a * claspVector x b w κ := fun a w b κ => by
      simp only [claspVector, attachVector_mul]
      split_ifs <;> ring
    rw [hlin, pow_add]
    linear_combination (-(((x⁻¹ : Sˣ) : S) ^ A.size * claspVector x (q % 2 == 1)
      (fun κ => val (s (keys.idxOf κ)) j) (turnBack 8 1 κ)) * (((x⁻¹ : Sˣ) : S) * x + 1)) * hx

/-- **The vectors of all discs after a letter is read on each of them.** -/
theorem Holds.step (h : Holds x val A s j) (hL : L.Reads (x : S) val) (hj : j < L.width)
    (hA : A.IsWellFormed) (hnd : A.rim.Nodup) (hm : A.rim.length ∈ [4, 6, 8]) {i : ℕ}
    (hi : CanRead A.rim.length i) (he : endsAfter A.rim.length i ∈ [4, 6, 8]) {ps qs : List ℕ}
    (hp : Lanes.digit ps j = letterPlace i) (hq : Lanes.digit qs j = letterKind i) :
    Holds x val (A.step i) (L.step (item 0 turnTable) (newCoeff L) ps qs s) j := by
  have hl : ∀ n, (A.rotate n).rim.length = A.rim.length := fun n => List.length_rotate _ _
  have h4 : 4 ≤ A.rim.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  have h4' : 4 ≤ endsAfter A.rim.length i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  have hq' : if letterKind i < 6 then A.rim.length + 4 - 2 * (3 - letterKind i / 2) ∈ [4, 6, 8] else
      A.rim.length = 8 := by
    unfold letterKind
    unfold endsAfter at he
    rcases hi with ⟨hi, h3⟩ | ⟨hi, -, h8⟩
    · rw [if_pos hi] at he ⊢
      rw [if_pos (by omega)]
      rwa [show A.rim.length + 4 - 2 * (3 - (2 * (2 - i % 6 / 2) + i % 2) / 2) =
        A.rim.length + 2 - 2 * (i % 6 / 2) by omega]
    · rw [if_neg (not_lt.2 hi), if_neg (by omega), h8]
  have hlen := length_rim_step hi
  rw [step_eq] at hlen ⊢
  refine (Lanes.step_of (H := fun A s => 4 ≤ A.rim.length ∧ Holds x val A s j) hL.select hj
    (fun h hs => ⟨h.1, h.2.congr h.1 hs⟩) ⟨h4, h⟩ (fun n s h => ⟨hl _ ▸ h4, ?_⟩) hp hq
    fun s s' h hs => ⟨hlen ▸ h4', (h.2.receiveKind hL hj (hA.rotate _) (List.nodup_rotate.2 hnd)
      (hl _ ▸ hm) (hl _ ▸ hq')).congr (hlen ▸ h4') hs⟩).2
  have := h.2.rotate (hA.rotate n) (List.nodup_rotate.2 hnd) h.1
  rwa [show (A.rotate n).rotate 1 = A.rotate (n + 1) from
    congrArg (fun l => { A with rim := l }) (List.rotate_rotate _ _ _)] at this

/-- The vector of a single crossing, if `one` is one in the lane. -/
theorem holds_single (hL : L.Reads (x : S) val) (hj : j < L.width) {one : E} (h1 : val one j = 1) :
    Holds x val (single true) (item L.zero [L.times one, L.times (L.times one)]) j := by
  have hx := x.inv_mul
  refine (hasVector_single x true).congr fun κ hκ => ?_
  have key : attachVector x 0 0 true (fun _ => (1 : S)) κ =
      (if [1, 0, 3, 2] = κ then 1 else 0) + if [3, 2, 1, 0] = κ then (x : S) else 0 := by
    have h2 : attachedList 0 0 true false [] = [1, 0, 3, 2] ∧
        attachedList 0 0 true true [] = [3, 2, 1, 0] ∧ ∀ s, attachedLoops 0 true s [] = 0 := by
      decide +kernel
    rw [attachVector, show matchings 0 = {[]} from rfl, Finset.sum_singleton, h2.1, h2.2.1, h2.2.2,
      h2.2.2, pow_zero, one_mul, mul_one]
  rw [key]
  have hκ' : κ = [1, 0, 3, 2] ∨ κ = [3, 2, 1, 0] := by
    simpa [matchings, matchingList] using show κ ∈ matchings 4 from hκ
  obtain rfl | rfl := hκ'
  · rw [show item L.zero [L.times one, L.times (L.times one)] (keys.idxOf [1, 0, 3, 2]) =
      L.times one from rfl, hL.times _ j hj, h1]
    simp [single]
  · rw [show item L.zero [L.times one, L.times (L.times one)] (keys.idxOf [3, 2, 1, 0]) =
      L.times (L.times one) from rfl, hL.times _ j hj, hL.times _ j hj, h1]
    simp [single]

/-- **The vectors of all discs** with the numbers in the lanes. -/
theorem holds_readWords (hL : L.Reads (x : S) val) (hj : j < L.width) {one : E} (h1 : val one j = 1)
    {w : ℕ} {col : ℕ → ℕ} {a : ℕ} (hcol : ∀ i < w, (col i).testBit j = a.testBit i)
    (ha : a < 2 ^ w) (hA : Spells a A) (h2 : 256 ≤ a) {n : ℕ} (hn : a < 2 * 256 ^ n) :
    Holds x val A (L.readWords w col (L.step (item 0 turnTable) (newCoeff L))
      (item L.zero [L.times one, L.times (L.times one)]) n 0) j := by
  refine Lanes.readWords_of (H := fun A s => Holds x val A s j) (M := A.size) hL.select hj
    (fun h _ h' hs => h'.congr ?_ hs) (fun h hi he _ h' hp hq => ?_) (holds_single hL hj h1) hcol ha
    hA le_rfl h2 hn
  · have := h.isGrown.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    omega
  · exact h'.step hL hj h.isGrown.2.isWellFormed h.isGrown.2.nodup_rim h.isGrown.1 hi he hp hq

end Lanewise

end RefinedNotions.JonesUnknot
