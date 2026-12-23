/-
Many words of letters, read at once.
-/
import Canon.JonesUnknot.Proofs.Halves.Lanes.Columns
import Canon.JonesUnknot.Proofs.Halves.Lanes.Steps

/-!
# Many words at once

Discs of knot diagrams are named by numbers: the digits of the number of a disc tell its letters,
and the last letter has the lowest digits.  The discs with the numbers of a list are made letter by
letter in lanes.

* `RefinedNotions.JonesUnknot.Spells`: the disc that belongs to a number.
* `RefinedNotions.Lanes.readWords`: the letters of all numbers are read.
* `RefinedNotions.Lanes.readWords_of`: what holds of the discs after that.
-/

namespace RefinedNotions

namespace JonesUnknot

/-- The disc `A` belongs to the number `c`: a single crossing has the number `1`, and after a letter
the new number is the old one, followed by the kind, the place and the label of the letter and by a
digit below `4`. -/
inductive Spells : ℕ → Disc → Prop
  | single : Spells 1 (Disc.single true)
  | step {c e i : ℕ} {A : Disc} (h : Spells c A) (hi : CanRead A.rim.length i)
      (hm : endsAfter A.rim.length i ∈ [4, 6, 8]) (he : e < 4) :
      Spells (256 * c + 64 * (letterKind i / 2) + 8 * letterPlace i + 4 * (letterKind i % 2) + e)
        (A.step i)

variable {c : ℕ} {A : Disc}

/-- The discs have four, six or eight arcs on their rims, and are made crossing by crossing. -/
theorem Spells.isGrown (h : Spells c A) : A.rim.length ∈ [4, 6, 8] ∧ A.IsGrown 10 := by
  induction h with
  | single => exact ⟨by decide, .single _⟩
  | @step c e i A h hi hm he ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    exact ⟨Disc.length_rim_step hi ▸ hm, h2.step (by omega) (by omega) hi⟩

/-- The number is `1`, or it has the digits of a letter. -/
theorem Spells.eq_single_or_le (h : Spells c A) : c = 1 ∧ A = Disc.single true ∨ 256 ≤ c := by
  induction h with
  | single => exact Or.inl ⟨rfl, rfl⟩
  | step _ _ _ _ ih => exact Or.inr (by omega)

/-- The digits of a letter. -/
theorem letter_lt {m i : ℕ} (hi : CanRead m i) : letterPlace i < 8 ∧ letterKind i < 8 := by
  unfold letterPlace letterKind
  rcases hi with ⟨hi, -⟩ | ⟨hi, h6, -⟩
  · rw [if_pos hi, if_pos hi]
    omega
  · rw [if_neg (by omega), if_neg (by omega)]
    omega

/-- The digits of a number are those of its last letter. -/
theorem digits_eq {p q e : ℕ} (hp : p < 8) (hq : q < 8) (he : e < 4) (c : ℕ) :
    let N := 256 * c + 64 * (q / 2) + 8 * p + 4 * (q % 2) + e
    N / 8 % 2 + 2 * (N / 16 % 2 + 2 * (N / 32 % 2)) = p ∧
      N / 4 % 2 + 2 * (N / 64 % 2 + 2 * (N / 128 % 2)) = q := by
  intro N
  have key : ∀ p < 8, p % 2 % 2 + 2 * (p / 2 % 2 % 2 + 2 * (p / 4 % 2)) = p := by decide
  rw [show N / 8 = 2 * (16 * c + 4 * (q / 2) + p / 2) + p % 2 by omega,
    show N / 16 = 2 * (8 * c + 2 * (q / 2) + p / 4) + p / 2 % 2 by omega,
    show N / 32 = 2 * (4 * c + q / 2) + p / 4 by omega,
    show N / 4 = 2 * (32 * c + 8 * (q / 2) + p) + q % 2 by omega,
    show N / 64 = 2 * (2 * c + q / 4) + q / 2 % 2 by omega,
    show N / 128 = 2 * c + q / 4 by omega]
  simp only [Nat.mul_add_mod]
  exact ⟨key p hp, key q hq⟩

end JonesUnknot

namespace Lanes

open JonesUnknot

variable {E : Type} (L : Lanes E) (w : ℕ) (col : ℕ → ℕ)

/-- The lanes that have a digit in the `n` columns from the place `i` on. -/
def anyDigit (n : ℕ) : ℕ → ℕ := n.rec (fun _ => 0) fun _ f i => Nat.lor (col i) (f (Nat.succ i))

/-- The lanes whose numbers have the highest digit at the place `i`, if they have `w` digits in the
columns `col`. -/
def highest (i : ℕ) : ℕ :=
  Nat.xor (col i) (Nat.land (col i) (anyDigit col (w - i - 1) (i + 1)))

/-- The letters from the place `i` on are read in all lanes, at most `n` of them, where `g` reads
one letter, and each lane begins with its first letter in the state `s`. -/
def readWords (g : List ℕ → List ℕ → (ℕ → E) → ℕ → E) (s : ℕ → E) (n : ℕ) : ℕ → ℕ → E :=
  n.rec (fun _ => s) fun _ f i =>
    g [col (i + 3), col (i + 4), col (i + 5)] [col (i + 2), col (i + 6), col (i + 7)] fun k =>
      L.select (highest w col (i + 8)) (s k) (f (i + 8) k)

variable {L w col} {T : Type*} {val : E → ℕ → T} {a i j : ℕ}

/-- The lanes with a digit in some columns. -/
theorem testBit_anyDigit : ∀ {n i : ℕ}, (anyDigit col n i).testBit j ↔
    ∃ k < n, (col (i + k)).testBit j
  | 0, i => by simp [anyDigit]
  | n + 1, i => by
    have ih := testBit_anyDigit (n := n) (i := i + 1)
    rw [show anyDigit col (n + 1) i = col i ||| anyDigit col n (i + 1) from rfl, Nat.testBit_or,
      Bool.or_eq_true, ih]
    refine ⟨?_, fun ⟨k, hk, h⟩ => ?_⟩
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨0, n.succ_pos, h⟩
      · exact ⟨k + 1, by omega, by rwa [← add_assoc, add_right_comm]⟩
    · cases k with
      | zero => exact .inl h
      | succ k => exact .inr ⟨k, by omega, by rwa [add_right_comm, add_assoc]⟩

/-- These are the lanes with this highest digit. -/
theorem testBit_highest (hcol : ∀ i < w, (col i).testBit j = a.testBit i) (ha : a < 2 ^ w)
    (hi : i < w) : (highest w col i).testBit j = decide (a >>> i = 1) := by
  have h : a >>> i = 1 ↔ a.testBit i ∧ ¬ (anyDigit col (w - i - 1) (i + 1)).testBit j := by
    rw [testBit_anyDigit]
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => Nat.eq_of_testBit_eq fun k => ?_⟩
    · have h1 : ∀ k, a.testBit (i + k) = (1 : ℕ).testBit k := fun k => by
        rw [← Nat.testBit_shiftRight, h]
      refine ⟨by simpa using h1 0, fun ⟨k, hk, hk'⟩ => ?_⟩
      rw [hcol _ (by omega), add_assoc, h1, Nat.testBit_one_eq_true_iff_self_eq_zero] at hk'
      omega
    · rw [Nat.testBit_shiftRight]
      cases k with
      | zero => simpa using h
      | succ k =>
        refine Eq.trans (Bool.eq_false_iff.2 fun hk => ?_)
          (Bool.eq_false_iff.2 fun hk =>
            k.succ_ne_zero (Nat.testBit_one_eq_true_iff_self_eq_zero.1 hk)).symm
        by_cases hk' : i + (k + 1) < w
        · exact h' ⟨k, by omega, by rwa [hcol _ (by omega), add_assoc, add_comm 1 k]⟩
        · rw [Nat.testBit_lt_two_pow
            (ha.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hk')))] at hk
          exact Bool.false_ne_true hk
  change (col i ^^^ (col i &&& anyDigit col (w - i - 1) (i + 1))).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and, hcol i hi, Bool.eq_iff_iff, decide_eq_true_iff, h]
  cases a.testBit i <;> cases (anyDigit _ _ _).testBit j <;> simp

/-- **The letters of all numbers are read**, if `g` reads a letter and `H` only depends on the
elements in the lane. -/
theorem readWords_of (hL : L.Selects val) (hj : j < L.width) {K M : ℕ}
    {H : Disc → (ℕ → E) → Prop} (hH : ∀ {c A s s'}, Spells c A → A.size ≤ M → H A s →
      (∀ k < K, val (s k) j = val (s' k) j) → H A s')
    {g : List ℕ → List ℕ → (ℕ → E) → ℕ → E}
    (hg : ∀ {c A s i ps qs}, Spells c A → CanRead A.rim.length i →
      endsAfter A.rim.length i ∈ [4, 6, 8] → (A.step i).size ≤ M → H A s →
        digit ps j = letterPlace i → digit qs j = letterKind i → H (A.step i) (g ps qs s))
    {s : ℕ → E} (hs : H (Disc.single true) s) (hcol : ∀ i < w, (col i).testBit j = a.testBit i)
    (ha : a < 2 ^ w) : ∀ {n i : ℕ} {A : Disc}, Spells (a >>> i) A → A.size ≤ M →
      256 ≤ a >>> i → a >>> i < 2 * 256 ^ n → H A (readWords L w col g s n i)
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, i, A, hA, hM, h1, h2 => by
    obtain ⟨N, hN⟩ : ∃ N, a >>> i = N := ⟨_, rfl⟩
    rw [hN] at hA h1 h2
    cases hA with
    | single => omega
    | @step c e i' A h hi hm he =>
      obtain ⟨h3, h4⟩ := letter_lt hi
      have h5 : a >>> (i + 8) = c := by
        rw [Nat.shiftRight_add, hN, Nat.shiftRight_eq_div_pow]
        omega
      have hw : i + 8 < w := by
        by_contra hw
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
          (ha.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 hw)))] at h5
        omega
      have hsize : A.size ≤ M := by
        rw [Disc.size_step] at hM
        omega
      have hdig : ∀ k, i + k < w → ((col (i + k)).testBit j).toNat = a >>> i / 2 ^ k % 2 :=
        fun k hk => by
          rw [hcol _ hk, ← Nat.toNat_testBit, Nat.testBit_shiftRight]
      obtain ⟨h6, h7⟩ := digits_eq h3 h4 he c
      rw [← hN] at h6 h7
      have hbit := testBit_highest hcol ha hw
      rw [h5] at hbit
      have hget : ∀ k, val (L.select (highest w col (i + 8)) (s k)
          (readWords L w col g s n (i + 8) k)) j =
            val (if c = 1 then s k else readWords L w col g s n (i + 8) k) j := fun k => by
        rw [hL _ _ _ j hj, hbit, apply_ite (val · j)]
        simp
      refine hg h hi hm hM ?_ ?_ ?_
      · rcases h.eq_single_or_le with ⟨rfl, rfl⟩ | h9
        · exact hH h hsize hs fun k _ => ((hget k).trans (by rw [if_pos rfl])).symm
        · have h8 : c ≠ 1 := by omega
          refine hH h hsize (readWords_of hL hj hH hg hs hcol ha (n := n) (i := i + 8) (h5.symm ▸ h)
            hsize (by omega) (by rw [pow_succ] at h2; omega)) fun k _ =>
              ((hget k).trans (by rw [if_neg h8])).symm
      · simpa only [digit, hdig 3 (by omega), hdig 4 (by omega), hdig 5 (by omega), Nat.reducePow,
          mul_zero, add_zero] using h6
      · simpa only [digit, hdig 2 (by omega), hdig 6 (by omega), hdig 7 (by omega), Nat.reducePow,
          mul_zero, add_zero] using h7

end Lanes

end RefinedNotions
