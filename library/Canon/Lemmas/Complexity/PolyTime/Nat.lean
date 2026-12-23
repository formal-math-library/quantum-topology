import Canon.Lemmas.Complexity.PolyTime.List
import Canon.Lemmas.TM2.BinaryMul

/-!
# Arithmetic of natural numbers in polynomial time

Natural numbers are coded by their binary digits, lowest first (`Complexity.PCode.instNat`). This
file shows that their product, their sum and their comparison are computed in polynomial time
(`Complexity.PolyTime`), together with the passage between a number and its list of digits, the
powers of two and the number of digits.

The product is computed by the machine of `Canon.Lemmas.TM2.BinaryMul`. The sum and the
comparison are computed by one loop (`Complexity.digitRound`) that reads the digits of two
numbers in step, keeps one bit of state and writes one digit in each round.

## Main results

* `Complexity.polyTime_mul`, `Complexity.polyTime_add`, `Complexity.polyTime_natLE`: the product,
  the sum and the comparison of two natural numbers.
* `Complexity.polyTime_bits`, `Complexity.polyTime_bitsVal_reverse`: the list of digits of a
  number, and the number with given digits, highest first.
* `Complexity.polyTime_two_pow`, `Complexity.polyTime_natSize`:
  the power of two with a unary exponent and the number of digits in unary.
-/

namespace Complexity

open PCode TM2

variable {α : Type} [PCode α]

section Mul

/-- The product of two natural numbers is computed in polynomial time. -/
theorem polyTime_mul : PolyTime fun p : ℕ × ℕ => p.1 * p.2 :=
  polyTime_iff.2 ⟨Turing.FinTM2.binMulAux, (2 * Polynomial.X + 3) ^ 2, fun p => by
    have h := Turing.FinTM2.binMulAux_outputsInTime (Nat.bits p.1) (Nat.bits p.2)
    rw [bitsVal_bits, bitsVal_bits] at h
    have e : ((2 * Polynomial.X + 3) ^ 2 : Polynomial ℕ).eval (enc p).length =
        (2 * ((Nat.bits p.1).length + (Nat.bits p.2).length) + 3) ^ 2 := by
      change ((2 * Polynomial.X + 3) ^ 2 : Polynomial ℕ).eval
        ((Nat.bits p.1).map Sum.inl ++ (Nat.bits p.2).map Sum.inr).length = _
      simp
    rw [e]
    exact h⟩

/-- The product of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.mul {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a * g a :=
  polyTime_mul.comp (hf.prodMk hg)

end Mul

section Digits

/-- The list of the binary digits of a natural number, lowest first, is computed in polynomial
time. -/
theorem polyTime_bits : PolyTime (Nat.bits : ℕ → List Bool) :=
  PolyTime.of_polyFun (polyFun_flatMap fun b : Bool => [none, some b]) fun _ => rfl

/-- The list of the binary digits of a natural number computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natBits {f : α → ℕ} (hf : PolyTime f) : PolyTime fun a => Nat.bits (f a) :=
  polyTime_bits.comp hf

/-- The word of a list of digits without its separators. -/
theorem filterMap_enc_list_bool (l : List Bool) :
    (enc l).filterMap (fun x : Option Bool => x) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ((none : Option Bool) :: ([some b] ++ encList l)).filterMap (fun x => x) = b :: l
    rw [List.filterMap_cons_none rfl, List.filterMap_append]
    exact congrArg (b :: ·) ih

/-- Dropping the first zeros of a word of digits is the run of a transducer with two states. -/
theorem fwdRun_dropWhile_not (w : List Bool) :
    fwdRun (fun (q : Bool) (x : Bool) => (q || x, if q || x then [x] else []))
      (fun _ => []) false w = w.dropWhile fun x => !x := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases x
    · rw [fwdRun_cons, List.dropWhile_cons_of_pos rfl]
      exact ih
    · rw [fwdRun_cons, List.dropWhile_cons_of_neg (by simp)]
      exact congrArg (true :: ·) (fwdRun_of_copy _ _ true w (fun a => by simp) rfl)

/-- The number whose binary digits are given highest first is computed in polynomial time. -/
theorem polyTime_bitsVal_reverse : PolyTime fun l : List Bool => bitsVal l.reverse := by
  have h₁ : PolyFun fun w : List (Option Bool) =>
      ((w.filterMap fun x => x).dropWhile fun x => !x).reverse :=
    polyFun_reverse.comp (((polyFun_fwdRun
      (fun (q : Bool) (x : Bool) => (q || x, if q || x then [x] else []))
      (fun _ => []) false).congr fwdRun_dropWhile_not).comp (polyFun_filterMap fun x => x))
  refine PolyTime.of_polyFun h₁ fun l => ?_
  rw [filterMap_enc_list_bool, reverse_dropWhile_not_eq_bits]
  rfl

end Digits

section DigitLoop

/-- Every function of three bits, applied to bits computed in polynomial time, is computed in
polynomial time. -/
theorem PolyTime.bool₃ (κ : Bool → Bool → Bool → Bool) {f g h : α → Bool} (hf : PolyTime f)
    (hg : PolyTime g) (hh : PolyTime h) : PolyTime fun a => κ (f a) (g a) (h a) := by
  have h₁ : PolyTime fun a =>
      bif f a then
        (bif g a then (bif h a then κ true true true else κ true true false)
          else (bif h a then κ true false true else κ true false false))
      else
        (bif g a then (bif h a then κ false true true else κ false true false)
          else (bif h a then κ false false true else κ false false false)) := by
    fun_prop
  exact h₁.congr fun a => by cases f a <;> cases g a <;> cases h a <;> rfl

/-- One round of a loop that reads two lists of digits in step. The state holds the two lists,
one bit and the digits written so far. The round removes the first digit of each list, a missing
digit counting as zero, replaces the bit by `κ` of the two digits and the bit, and puts `δ` of
them in front of the digits written. -/
def digitRound (κ δ : Bool → Bool → Bool → Bool)
    (s : (List Bool × List Bool) × Bool × List Bool) : (List Bool × List Bool) × Bool × List Bool :=
  ((s.1.1.tail, s.1.2.tail),
    κ (s.1.1.head?.getD false) (s.1.2.head?.getD false) s.2.1,
    δ (s.1.1.head?.getD false) (s.1.2.head?.getD false) s.2.1 :: s.2.2)

/-- A round of the digit loop is computed in polynomial time. -/
theorem polyTime_digitRound (κ δ : Bool → Bool → Bool → Bool) : PolyTime (digitRound κ δ) := by
  have hx : PolyTime fun s : (List Bool × List Bool) × Bool × List Bool =>
      s.1.1.head?.getD false := by fun_prop
  have hy : PolyTime fun s : (List Bool × List Bool) × Bool × List Bool =>
      s.1.2.head?.getD false := by fun_prop
  have hc : PolyTime fun s : (List Bool × List Bool) × Bool × List Bool => s.2.1 := by fun_prop
  exact PolyTime.prodMk (by fun_prop) (PolyTime.prodMk (PolyTime.bool₃ κ hx hy hc)
    (PolyTime.cons (PolyTime.bool₃ δ hx hy hc) (by fun_prop)))

/-- A quantity that no round changes is the same after any number of rounds. -/
theorem iterate_eq_of_invariant {S V : Type*} (f : S → S) (J : S → V) (h : ∀ s, J (f s) = J s)
    (i : ℕ) (s : S) : J (f^[i] s) = J s := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', h, ih]

/-- After `i` rounds of the digit loop the first `i` digits of both lists are gone. -/
theorem digitRound_iterate_fst (κ δ : Bool → Bool → Bool → Bool) (i : ℕ)
    (s : (List Bool × List Bool) × Bool × List Bool) :
    ((digitRound κ δ)^[i] s).1 = (s.1.1.drop i, s.1.2.drop i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change ((((digitRound κ δ)^[i] s).1.1).tail, (((digitRound κ δ)^[i] s).1.2).tail) = _
    rw [ih, List.tail_drop, List.tail_drop]

/-- After `i` rounds of the digit loop `i` more digits are written. -/
theorem length_digitRound_iterate (κ δ : Bool → Bool → Bool → Bool) (i : ℕ)
    (s : (List Bool × List Bool) × Bool × List Bool) :
    ((digitRound κ δ)^[i] s).2.2.length = s.2.2.length + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (((digitRound κ δ)^[i] s).2.2).length + 1 = _
    rw [ih, Nat.add_assoc]

/-- The size of a list of digits is twice its length. -/
theorem size_list_bool (l : List Bool) : size l = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [size_cons, ih, List.length_cons]
    change 1 + 2 * l.length + 1 = _
    omega

/-- The digit loop: the bit of state and the digits written, the last one first, after as many
rounds as the two lists have digits together, from the bit `c` and no digits written. -/
def digitLoop (κ δ : Bool → Bool → Bool → Bool) (c : Bool) (p : List Bool × List Bool) :
    Bool × List Bool :=
  ((digitRound κ δ)^[p.1.length + p.2.length] (p, c, [])).2

/-- The digit loop is computed in polynomial time. -/
theorem polyTime_digitLoop (κ δ : Bool → Bool → Bool → Bool) (c : Bool) :
    PolyTime (digitLoop κ δ c) := by
  have hn : PolyTime fun p : List Bool × List Bool =>
      List.replicate (p.1.length + p.2.length) () :=
    (by fun_prop : PolyTime fun p : List Bool × List Bool =>
      List.replicate p.1.length () ++ List.replicate p.2.length ()).congr
        fun p => List.replicate_append_replicate
  have h := PolyTime.iterate (f := fun _ : List Bool × List Bool => digitRound κ δ)
    (init := fun p => (p, c, [])) (n := fun p => p.1.length + p.2.length)
    ((polyTime_digitRound κ δ).comp (PolyTime.snd polyTime_id)) (by fun_prop) hn
    (3 * Polynomial.X + 1) fun p i hi => by
      have h₁ := digitRound_iterate_fst κ δ i (p, c, [])
      have h₂ := length_digitRound_iterate κ δ i (p, c, [])
      have h₃ : size ((digitRound κ δ)^[i] (p, c, [])).2.1 = 1 := rfl
      rw [size_prod, size_prod, h₁, size_prod,
        size_list_bool ((digitRound κ δ)^[i] (p, c, [])).2.2, h₂, h₃]
      have h₄ := size_drop_le p.1 i
      have h₅ := size_drop_le p.2 i
      have h₆ := length_le_size p.1
      have h₇ := length_le_size p.2
      have h₈ := size_prod p
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one, List.length_nil]
      omega
  exact PolyTime.snd h

/-- After the digit loop both lists are empty. -/
theorem digitRound_iterate_length_fst (κ δ : Bool → Bool → Bool → Bool) (c : Bool)
    (p : List Bool × List Bool) :
    ((digitRound κ δ)^[p.1.length + p.2.length] (p, c, [])).1 = ([], []) := by
  rw [digitRound_iterate_fst, List.drop_eq_nil_of_le (Nat.le_add_right _ _),
    List.drop_eq_nil_of_le (Nat.le_add_left _ _)]

end DigitLoop

section Add

/-- A round of the loop with the carry of three digits as its bit and their sum modulo two as
the digit written keeps the number that the state stands for: the digits written, followed by
the sum of the two numbers still to be read and the carry. -/
theorem digitRound_carryBit (s : (List Bool × List Bool) × Bool × List Bool) :
    bitsVal (digitRound carryBit (fun x y c => x ^^ (y ^^ c)) s).2.2.reverse +
        2 ^ (digitRound carryBit (fun x y c => x ^^ (y ^^ c)) s).2.2.length *
          (bitsVal (digitRound carryBit (fun x y c => x ^^ (y ^^ c)) s).1.1 +
            bitsVal (digitRound carryBit (fun x y c => x ^^ (y ^^ c)) s).1.2 +
            (digitRound carryBit (fun x y c => x ^^ (y ^^ c)) s).2.1.toNat) =
      bitsVal s.2.2.reverse +
        2 ^ s.2.2.length * (bitsVal s.1.1 + bitsVal s.1.2 + s.2.1.toNat) := by
  obtain ⟨⟨u, v⟩, c, acc⟩ := s
  simp only [digitRound]
  rw [bitsVal_eq_head_add_tail u, bitsVal_eq_head_add_tail v, List.reverse_cons,
    bitsVal_append_singleton, List.length_reverse, List.length_cons, pow_succ]
  generalize u.head?.getD false = x
  generalize v.head?.getD false = y
  cases x <;> cases y <;> cases c <;> simp [carryBit] <;> ring

/-- The sum of two numbers, from the digit loop on their digits: the last carry is the highest
digit. -/
theorem bitsVal_digitLoop_carryBit (p : List Bool × List Bool) :
    bitsVal ((digitLoop carryBit (fun x y c => x ^^ (y ^^ c)) false p).1 ::
      (digitLoop carryBit (fun x y c => x ^^ (y ^^ c)) false p).2).reverse =
      bitsVal p.1 + bitsVal p.2 := by
  have h := iterate_eq_of_invariant (digitRound carryBit fun x y c => x ^^ (y ^^ c))
    (fun s => bitsVal s.2.2.reverse +
      2 ^ s.2.2.length * (bitsVal s.1.1 + bitsVal s.1.2 + s.2.1.toNat))
    digitRound_carryBit (p.1.length + p.2.length) (p, false, [])
  have h₁ := digitRound_iterate_length_fst carryBit (fun x y c => x ^^ (y ^^ c)) false p
  simp only [h₁] at h
  rw [List.reverse_cons, bitsVal_append_singleton, List.length_reverse]
  simpa [bitsVal, digitLoop] using h

/-- The sum of two natural numbers is computed in polynomial time. -/
theorem polyTime_add : PolyTime fun p : ℕ × ℕ => p.1 + p.2 := by
  have h₁ : PolyTime fun p : ℕ × ℕ => (Nat.bits p.1, Nat.bits p.2) := by fun_prop
  have h₂ := (polyTime_digitLoop carryBit (fun x y c => x ^^ (y ^^ c)) false).comp h₁
  have h₃ := polyTime_bitsVal_reverse.comp (PolyTime.cons (PolyTime.fst h₂) (PolyTime.snd h₂))
  exact h₃.congr fun p => by
    rw [bitsVal_digitLoop_carryBit, bitsVal_bits, bitsVal_bits]

/-- The sum of two natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.add {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => f a + g a :=
  polyTime_add.comp (hf.prodMk hg)

end Add

section Compare

/-- A round of the loop whose bit says whether the digits read of the first number are at most
those of the second keeps the comparison that the state stands for. -/
theorem digitRound_le (δ : Bool → Bool → Bool → Bool)
    (s : (List Bool × List Bool) × Bool × List Bool) :
    (bitsVal (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ s).1.1 <
          bitsVal (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ s).1.2 ∨
        bitsVal (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ s).1.1 =
            bitsVal (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ s).1.2 ∧
          (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ s).2.1 = true) =
      (bitsVal s.1.1 < bitsVal s.1.2 ∨ bitsVal s.1.1 = bitsVal s.1.2 ∧ s.2.1 = true) := by
  obtain ⟨⟨u, v⟩, c, acc⟩ := s
  simp only [digitRound]
  rw [bitsVal_eq_head_add_tail u, bitsVal_eq_head_add_tail v]
  generalize u.head?.getD false = x
  generalize v.head?.getD false = y
  generalize bitsVal u.tail = m
  generalize bitsVal v.tail = n
  cases x <;> cases y <;> cases c <;> simp <;> omega

/-- The comparison of two numbers, from the digit loop on their digits. -/
theorem digitLoop_le (δ : Bool → Bool → Bool → Bool) (p : List Bool × List Bool) :
    (digitLoop (fun x y c => (!x && y) || ((x == y) && c)) δ true p).1 =
      decide (bitsVal p.1 ≤ bitsVal p.2) := by
  have h := iterate_eq_of_invariant (digitRound (fun x y c => (!x && y) || ((x == y) && c)) δ)
    (fun s => bitsVal s.1.1 < bitsVal s.1.2 ∨ bitsVal s.1.1 = bitsVal s.1.2 ∧ s.2.1 = true)
    (digitRound_le δ) (p.1.length + p.2.length) (p, true, [])
  have h₁ := digitRound_iterate_length_fst (fun x y c => (!x && y) || ((x == y) && c)) δ true p
  simp only [h₁, bitsVal, lt_self_iff_false, false_or, true_and, and_true, eq_iff_iff] at h
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.le_iff_lt_or_eq]
  exact h

/-- Whether one natural number is at most another is computed in polynomial time. -/
theorem polyTime_natLE : PolyTime fun p : ℕ × ℕ => decide (p.1 ≤ p.2) := by
  have h₁ : PolyTime fun p : ℕ × ℕ => (Nat.bits p.1, Nat.bits p.2) := by fun_prop
  have h₂ := (polyTime_digitLoop (fun x y c => (!x && y) || ((x == y) && c))
    (fun _ _ _ => false) true).comp h₁
  exact (PolyTime.fst h₂).congr fun p => by
    rw [digitLoop_le, bitsVal_bits, bitsVal_bits]

/-- Whether one natural number computed in polynomial time is at most another. -/
@[fun_prop]
theorem PolyTime.natLE {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a ≤ g a) :=
  polyTime_natLE.comp (hf.prodMk hg)

/-- Whether one natural number computed in polynomial time is less than another. -/
@[fun_prop]
theorem PolyTime.natLT {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a < g a) :=
  (PolyTime.bnot (PolyTime.natLE hg hf)).congr fun a => by
    rw [← decide_not]
    exact decide_eq_decide.2 Nat.not_le

/-- Whether two natural numbers computed in polynomial time are equal. -/
@[fun_prop]
theorem PolyTime.natEq {f g : α → ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => decide (f a = g a) :=
  (PolyTime.band (PolyTime.natLE hf hg) (PolyTime.natLE hg hf)).congr fun a => by
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 Nat.le_antisymm_iff.symm

end Compare

section Powers

variable {β : Type} [PCode β]

/-- A fixed power of a natural number computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.pow_const {f : α → ℕ} (hf : PolyTime f) (k : ℕ) :
    PolyTime fun a => f a ^ k := by
  induction k with
  | zero => exact (polyTime_const 1).congr fun a => (pow_zero _).symm
  | succ k ih => exact (ih.mul hf).congr fun a => (pow_succ _ _).symm

/-- The sum, over a fixed finite set, of natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.finsetSum {ι : Type*} (s : Finset ι) {f : ι → α → ℕ}
    (hf : ∀ i ∈ s, PolyTime (f i)) : PolyTime fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (polyTime_const 0).congr fun a => Finset.sum_empty.symm
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr
        fun a => (Finset.sum_insert (f := fun j => f j a) hi).symm

/-- The product, over a fixed finite set, of natural numbers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.finsetProd {ι : Type*} (s : Finset ι) {f : ι → α → ℕ}
    (hf : ∀ i ∈ s, PolyTime (f i)) : PolyTime fun a => ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (polyTime_const 1).congr fun a => Finset.prod_empty.symm
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr
        fun a => (Finset.prod_insert (f := fun j => f j a) hi).symm

/-- The binary digits of a power of two: zeros and a one. -/
theorem bits_two_pow (n : ℕ) : Nat.bits (2 ^ n) = List.replicate n false ++ [true] := by
  have h₀ : bitsVal (List.replicate n false) = 0 := by
    simpa [bitsVal] using bitsVal_append_replicate [] n
  have h := bits_bitsVal_append_true (List.replicate n false)
  rwa [bitsVal_append_singleton, h₀, List.length_replicate, Bool.toNat_true, mul_one,
    zero_add] at h

/-- The power of two whose exponent is the length of a list of units is computed in polynomial
time. -/
theorem polyTime_two_pow : PolyTime fun l : List Unit => 2 ^ l.length :=
  PolyTime.of_polyFun (polyFun_map_append (fun _ : Option Empty => false) [true]) fun l => by
    obtain ⟨k, rfl⟩ : ∃ k, l = List.replicate k () :=
      ⟨l.length, List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩⟩
    rw [enc_replicate_unit, List.length_replicate, List.map_replicate]
    exact (bits_two_pow _).symm

/-- The power of two whose exponent is computed in unary in polynomial time. -/
theorem PolyTime.two_pow {n : α → ℕ} (hn : PolyTime fun a => List.replicate (n a) ()) :
    PolyTime fun a => 2 ^ n a :=
  (polyTime_two_pow.comp hn).congr fun a => by rw [List.length_replicate]

/-- The number of binary digits of a natural number, in unary, is computed in polynomial time. -/
theorem polyTime_natSize : PolyTime fun n : ℕ => List.replicate n.size () :=
  PolyTime.of_polyFun (polyFun_map fun _ : Bool => (none : Option Empty)) fun n => by
    rw [enc_replicate_unit, ← Nat.size_eq_bits_len]
    exact List.map_const'

/-- The number of binary digits, in unary, of a natural number computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.natSize {f : α → ℕ} (hf : PolyTime f) :
    PolyTime fun a => List.replicate (f a).size () :=
  polyTime_natSize.comp hf

/-- The size of a natural number is its number of binary digits. -/
theorem size_nat (n : ℕ) : size n = n.size :=
  Nat.size_eq_bits_len n

/-- A natural number is at least as large as its size. -/
theorem size_nat_le (n : ℕ) : size n ≤ n := by
  rw [size_nat]
  exact Nat.size_le.2 Nat.lt_two_pow_self

/-- A natural number computed in unary in polynomial time is computed in polynomial time. -/
theorem PolyTime.of_unary {n : α → ℕ} (hn : PolyTime fun a => List.replicate (n a) ()) :
    PolyTime n := by
  obtain ⟨q, hq⟩ := hn.size_le
  have hi : ∀ i : ℕ, (fun a : ℕ => a + 1)^[i] 0 = i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih]
  have h := PolyTime.iterate (f := fun (_ : α) (a : ℕ) => a + 1) (init := fun _ => 0) (n := n)
    (by fun_prop) (polyTime_const 0) hn q fun c i hic => by
      have h₁ := size_nat_le i
      have h₂ := hq c
      rw [size_replicate_unit] at h₂
      rw [hi]
      omega
  exact h.congr fun c => hi (n c)

/-- The length of a list computed in polynomial time, as a natural number. -/
@[fun_prop]
theorem PolyTime.natLength {f : α → List β} (hf : PolyTime f) : PolyTime fun a => (f a).length :=
  PolyTime.of_unary hf.length

end Powers

end Complexity
