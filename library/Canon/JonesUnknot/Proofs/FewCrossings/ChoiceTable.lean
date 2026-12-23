/-
Boolean functions of the choices of upper strands, each as one number.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker

/-!
# Tables of choices

A shadow with `n` crossings has `2 ^ n` choices of upper strands, numbered by their binary digits.
A property of choices is one number with `2 ^ n` bits, so that the kernel treats all choices of a
shadow by a few operations.

* `RefinedNotions.JonesUnknot.upperTable`: the choices for which a visit is the upper one.
* `RefinedNotions.JonesUnknot.mixedTable`: the choices for which a run of visits is neither upper
  throughout nor lower throughout.
* `RefinedNotions.JonesUnknot.everyRest`: a test of all choices whose bit is set.
-/

namespace RefinedNotions.JonesUnknot

open VolumeConjecture.Expansion.SignedWord VolumeConjecture.Expansion.SignedWord.KernelChecker

/-- All `2 ^ n` choices. -/
def allChoices (n : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1

/-- The choices whose digit `c` is `0`. -/
def zeroTable (n c : ℕ) : ℕ := Nat.div (allChoices n) (Nat.add (Nat.pow 2 (Nat.pow 2 c)) 1)

/-- The choices for which the first visit of the crossing `c` is the upper one, or its second visit
if `first` is false. -/
def upperTable (n c : ℕ) (first : Bool) : ℕ :=
  cond first (Nat.xor (allChoices n) (zeroTable n c)) (zeroTable n c)

/-- The choices for which the visits with the tables `a :: l` do not agree, by the recursor. -/
def mixedTable (a : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun b _ r a => Nat.lor (Nat.xor a b) (r b)) l a

/-- The number of a choice: its truth values are the binary digits, the first of them the last
digit. -/
def choiceNumber : List Bool → ℕ
  | [] => 0
  | b :: o => b.toNat + 2 * choiceNumber o

/-- Whether a test accepts all choices whose bit in `m` is set, by the recursors: a part of `m`
without bits is passed over. -/
def everyRest (n m : ℕ) (f : List Bool → Bool) : Bool :=
  Nat.rec (motive := fun _ => ℕ → List Bool → Bool)
    (fun m o => cond (Nat.beq m 0) true (f o))
    (fun i r m o => cond (Nat.beq m 0) true
      (cond (forceNat (Nat.mod m (Nat.pow 2 (Nat.pow 2 i))) fun a => r a (false :: o))
        (forceNat (Nat.div m (Nat.pow 2 (Nat.pow 2 i))) fun a => r a (true :: o)) false)) n m []

theorem testBit_allChoices (n j : ℕ) : (allChoices n).testBit j = decide (j < 2 ^ n) :=
  Nat.testBit_two_pow_sub_one _ _

/-- A table for `n + 1` crossings is that for `n` crossings, repeated. -/
theorem zeroTable_succ {n c : ℕ} (hc : c < n) :
    zeroTable (n + 1) c = 2 ^ 2 ^ n * zeroTable n c + zeroTable n c ∧
      (2 ^ 2 ^ c + 1) * zeroTable n c = 2 ^ 2 ^ n - 1 := by
  have hsq : ∀ k : ℕ, 2 ^ 2 ^ (k + 1) - 1 = (2 ^ 2 ^ k + 1) * (2 ^ 2 ^ k - 1) := fun k => by
    rw [pow_succ 2 k, pow_mul, ← Nat.sq_sub_sq, one_pow]
  have hdvd : ∀ k, c < k → 2 ^ 2 ^ c + 1 ∣ 2 ^ 2 ^ k - 1 := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hsq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      exacts [(ih h).mul_left _, dvd_mul_right _ _]
  have hmul : (2 ^ 2 ^ c + 1) * zeroTable n c = 2 ^ 2 ^ n - 1 := Nat.mul_div_cancel' (hdvd n hc)
  refine ⟨?_, hmul⟩
  show (2 ^ 2 ^ (n + 1) - 1) / (2 ^ 2 ^ c + 1) = _
  rw [hsq, ← hmul]
  refine Nat.div_eq_of_eq_mul_right (Nat.succ_pos _) ?_
  ring

/-- The digits of the choices in a table. -/
theorem testBit_zeroTable {n c : ℕ} (hc : c < n) (j : ℕ) :
    (zeroTable n c).testBit j = (decide (j < 2 ^ n) && !j.testBit c) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have hlt : c < n → zeroTable n c < 2 ^ 2 ^ n := fun h => by
      have := (zeroTable_succ h).2
      have : zeroTable n c ≤ (2 ^ 2 ^ c + 1) * zeroTable n c := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have := Nat.two_pow_pos (2 ^ n)
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    · rw [(zeroTable_succ h).1, Nat.testBit_two_pow_mul_add _ (hlt h)]
      split_ifs with hj
      · rw [ih h, decide_eq_true hj, decide_eq_true (hj.trans (Nat.pow_lt_pow_right one_lt_two
          n.lt_succ_self))]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hj)
        rw [Nat.add_sub_cancel_left, ih h]
        congr 1
        · rw [pow_succ]
          exact decide_eq_decide.2 (by omega)
        · rw [Nat.testBit_two_pow_add_gt h]
    · have : zeroTable (c + 1) c = 2 ^ 2 ^ c - 1 := by
        show (2 ^ 2 ^ (c + 1) - 1) / (2 ^ 2 ^ c + 1) = _
        rw [pow_succ 2 c, pow_mul, show (2 ^ 2 ^ c) ^ 2 - 1 = (2 ^ 2 ^ c + 1) * (2 ^ 2 ^ c - 1) from by
          rw [← Nat.sq_sub_sq, one_pow], Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
      rw [this, Nat.testBit_two_pow_sub_one]
      rcases lt_or_ge j (2 ^ c) with hj | hj
      · rw [Nat.testBit_lt_two_pow hj, decide_eq_true hj,
          decide_eq_true (hj.trans (Nat.pow_lt_pow_right one_lt_two c.lt_succ_self))]
        rfl
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [decide_eq_false (not_lt.2 hj), Nat.testBit_two_pow_add_eq]
        rcases lt_or_ge i (2 ^ c) with hi | hi
        · rw [Nat.testBit_lt_two_pow hi]
          simp
        · rw [decide_eq_false (by rw [pow_succ]; omega)]
          rfl

/-- **The table of a visit**: the digit `c` tells whether the first visit is the upper one. -/
theorem testBit_upperTable {n c j : ℕ} (hc : c < n) (hj : j < 2 ^ n) (first : Bool) :
    (upperTable n c first).testBit j = (j.testBit c == first) := by
  cases first
  · show (zeroTable n c).testBit j = _
    rw [testBit_zeroTable hc, decide_eq_true hj]
    cases j.testBit c <;> rfl
  · show (allChoices n ^^^ zeroTable n c).testBit j = _
    rw [Nat.testBit_xor, testBit_allChoices, testBit_zeroTable hc, decide_eq_true hj]
    cases j.testBit c <;> rfl

/-- A choice is not in the table of a run exactly when the visits agree. -/
theorem testBit_mixedTable (j : ℕ) : ∀ (a : ℕ) (l : List ℕ),
    (mixedTable a l).testBit j = false ↔ ∀ b ∈ l, b.testBit j = a.testBit j
  | a, [] => by simp [mixedTable]
  | a, b :: l => by
    show (Nat.lor (Nat.xor a b) (mixedTable b l)).testBit j = false ↔ _
    rw [show (Nat.lor (Nat.xor a b) (mixedTable b l)) = (a ^^^ b) ||| mixedTable b l from rfl,
      Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_false_iff, testBit_mixedTable j b l,
      List.forall_mem_cons]
    constructor
    · rintro ⟨h, hl⟩
      have hab : b.testBit j = a.testBit j := by
        cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp [ha, hb] at h ⊢
      exact ⟨hab, fun c hc => (hl c hc).trans hab⟩
    · rintro ⟨h, hl⟩
      exact ⟨by rw [h]; simp, fun c hc => (hl c hc).trans h.symm⟩

/-- The digits of the number of a choice. -/
theorem testBit_choiceNumber : ∀ (o : List Bool) (c : ℕ),
    (choiceNumber o).testBit c = o.getD c false
  | [], c => by simp [choiceNumber]
  | b :: o, 0 => by
    rw [choiceNumber, Nat.testBit_zero, List.getD_cons_zero]
    cases b <;> simp
  | b :: o, c + 1 => by
    rw [choiceNumber, Nat.testBit_succ, List.getD_cons_succ, ← testBit_choiceNumber o c]
    congr 1
    cases b <;> simp
    omega

/-- The number of a choice of `n` upper strands is less than `2 ^ n`. -/
theorem choiceNumber_lt : ∀ o : List Bool, choiceNumber o < 2 ^ o.length
  | [] => Nat.one_pos
  | b :: o => by
    have := choiceNumber_lt o
    have := b.toNat_le
    rw [choiceNumber, List.length_cons, pow_succ]
    omega

/-- A last truth value is the first digit. -/
theorem choiceNumber_append : ∀ (o : List Bool) (b : Bool),
    choiceNumber (o ++ [b]) = 2 ^ o.length * b.toNat + choiceNumber o
  | [], b => by simp [choiceNumber]
  | a :: o, b => by
    rw [List.cons_append, choiceNumber, choiceNumber_append o b, choiceNumber, List.length_cons,
      pow_succ]
    ring

/-- **What an accepted table says**: the test accepts every choice whose bit is set. -/
theorem of_everyRest {n m : ℕ} {f : List Bool → Bool} (h : everyRest n m f = true) {o : List Bool}
    (ho : o.length = n) (hm : m.testBit (choiceNumber o) = true) : f o = true := by
  suffices key : ∀ (i m : ℕ) (s : List Bool),
      Nat.rec (motive := fun _ => ℕ → List Bool → Bool)
        (fun m o => cond (Nat.beq m 0) true (f o))
        (fun i r m o => cond (Nat.beq m 0) true
          (cond (forceNat (Nat.mod m (Nat.pow 2 (Nat.pow 2 i))) fun a => r a (false :: o))
            (forceNat (Nat.div m (Nat.pow 2 (Nat.pow 2 i))) fun a => r a (true :: o)) false))
        i m s = true →
      ∀ o : List Bool, o.length = i → m.testBit (choiceNumber o) = true → f (o ++ s) = true by
    simpa using key n m [] h o ho hm
  clear h hm ho o m
  intro i
  induction i with
  | zero =>
    intro m s h o ho hm
    obtain rfl := List.length_eq_zero_iff.1 ho
    have h0 : Nat.beq m 0 = false := by
      rw [beq_eq_decide, decide_eq_false_iff_not]
      rintro rfl
      simp at hm
    simpa [h0] using h
  | succ i ih =>
    intro m s h o ho hm
    have h0 : Nat.beq m 0 = false := by
      rw [beq_eq_decide, decide_eq_false_iff_not]
      rintro rfl
      simp at hm
    change cond (Nat.beq m 0) true (cond (forceNat _ _) (forceNat _ _) false) = true at h
    rw [h0, cond_false, forceNat_eq, forceNat_eq, Bool.cond_false_right, Bool.and_eq_true] at h
    obtain ⟨o, b, rfl⟩ : ∃ o' b, o = o' ++ [b] :=
      ⟨o.dropLast, o.getLast (by rintro rfl; simp at ho), (List.dropLast_append_getLast _).symm⟩
    have hlen : o.length = i := by simpa using ho
    have hlt := choiceNumber_lt o
    rw [choiceNumber_append, hlen] at hm
    rw [hlen] at hlt
    rw [List.append_assoc]
    cases b
    · refine ih _ _ h.1 o hlen ?_
      show (m % 2 ^ 2 ^ i).testBit _ = true
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt]
      simpa using hm
    · refine ih _ _ h.2 o hlen ?_
      show (m / 2 ^ 2 ^ i).testBit _ = true
      rw [Nat.testBit_div_two_pow]
      simpa [add_comm] using hm

end RefinedNotions.JonesUnknot
