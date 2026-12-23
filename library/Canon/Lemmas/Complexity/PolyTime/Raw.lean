import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Nat
import Canon.Complexity.BQP
import Canon.JonesApproximation
import Canon.Lemmas.TM2.BinaryMul

/-!
# Raw words and typed codes

The statements on complexity classes speak of machines on raw words: words of bits, numbers in
unary as words of bits `true`, lists of integers in binary over Mathlib's machine alphabet. The
typed layer `Complexity.PolyTime` speaks of codes of values. This file translates between the
two.

* `Complexity.PolyTime.polyFun`, `Complexity.PolyFun.polyTime`: a function on lists of bits is
  computed in polynomial time on codes exactly when it is on the raw words.
* `Complexity.polyTime_of_inFP_unary`: a function in FP on numbers in unary, followed by a
  parser of its values, is computed in polynomial time on lists of units.
* `Complexity.PolyTime.unaryMul`, `Complexity.polyTime_unary_eval`: products and polynomials of
  unary numbers.
* `Complexity.unaryDecode`, `Complexity.unaryDecode_unaryCode`,
  `Complexity.polyTime_unaryDecode`: the parser of the raw unary code
  `JonesApproximation.wordCode.unaryCode` of a list of unary numbers.
* `Complexity.polyTime_circuit_of_inFP`: the steps of the circuits of a uniform family, as a
  list of pairs of a gate and a position in unary.
* `Complexity.polyTime_natOfBits`: the number that a list of bits writes in binary, highest digit
  first.
* `Complexity.parseInts`, `Complexity.parseInts_intListCode`, `Complexity.polyTime_ints_of_inFP`,
  `Complexity.polyTime_rat_pair_of_inFP`: the parser of `Complexity.intListCode`, and the
  numerators and denominators of the approximations of an efficiently computable number.
* `Complexity.dyadicParts`, `Complexity.numRe_eq_dyadicParts`, `Complexity.numIm_eq_dyadicParts`,
  `Complexity.polyTime_dyadicParts`: the sign bits and magnitudes of the two numerators of the
  number that a raw answer writes (`JonesApproximation.dyadicOfBits`).
* `Complexity.polyTime_unary_half`: half of a unary number.
-/

namespace Complexity

open PCode JonesApproximation Computability

variable {α β γ : Type} [PCode α] [PCode β] [PCode γ]

/-! ### Words of bits -/

/-- The code of a list of bits: a separator before each bit. -/
theorem enc_list_bool (w : List Bool) :
    (enc w : List (Option Bool)) = w.flatMap fun b => [none, some b] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (none : Option Bool) :: (([b] : List Bool).map some ++ encList w) = _
    rw [List.flatMap_cons]
    exact congrArg (fun v => none :: some b :: v) ih

/-- A word of bits is turned into its code as a list of bits in linear time. -/
theorem polyFun_enc_list_bool :
    PolyFun fun w : List Bool => (enc w : List (Option Bool)) :=
  (polyFun_flatMap fun b : Bool => [none, some b]).congr fun w => (enc_list_bool w).symm

/-- A function on lists of bits that is computed in polynomial time on codes is computed in
polynomial time on the words themselves. -/
theorem PolyTime.polyFun {f : List Bool → List Bool} (hf : PolyTime f) : PolyFun f := by
  obtain ⟨g, hg, hg'⟩ := hf
  have h₁ : PolyFunOn Set.univ fun w : List Bool => g (enc w) :=
    hg.comp (polyFun_enc_list_bool.polyFunOn _) fun w _ => ⟨w, rfl⟩
  have h₂ : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  exact (h₂.comp_polyFunOn h₁).congr fun w _ => by
    rw [hg']
    exact filterMap_enc_list_bool (f w)

/-- A function on words of bits that is computed in polynomial time is computed in polynomial
time on the codes of lists of bits. -/
theorem PolyFun.polyTime {f : List Bool → List Bool} (hf : PolyFun f) : PolyTime f := by
  have h₂ : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  refine PolyTime.of_polyFun (g := fun v => enc (f (v.filterMap fun x => x)))
    (polyFun_enc_list_bool.comp (hf.comp h₂)) fun w => ?_
  rw [filterMap_enc_list_bool]

/-- A function in FP on numbers given in unary, whose values are written as words that a
polynomial-time parser turns into codes, is computed in polynomial time on unary numbers given as
lists of units. -/
theorem polyTime_of_inFP_unary {ρ Γ₁ : Type} {out : ρ → List Γ₁} {f : ℕ → ρ}
    (h : InFP (fun n : ℕ => List.replicate n true) out f) {P : List Γ₁ → List (Letter γ)}
    (hP : PolyFun P) {t : ρ → γ} (ht : ∀ b, P (out b) = enc (t b)) :
    PolyTime fun l : List Unit => t (f l.length) := by
  obtain ⟨-, -, hM⟩ := h
  obtain ⟨F, hF, hF'⟩ := exists_polyFunOn_range (enc := fun n : ℕ => List.replicate n true)
    (val := fun n => out (f n)) hM
  have h₁ : PolyFun (List.map fun _ : Option Empty => true) := polyFun_map _
  have hl : ∀ l : List Unit, (enc l : List (Option Empty)).map (fun _ => true) =
      List.replicate l.length true := by
    intro l
    have e : l = List.replicate l.length () := List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
    conv_lhs => rw [e]
    rw [enc_replicate_unit, List.map_replicate]
  refine PolyTime.of_polyFunOn (g := fun v => P (F (v.map fun _ => true)))
    (hP.comp_polyFunOn (hF'.comp (h₁.polyFunOn _) ?_)) fun l => ?_
  · rintro _ ⟨l, rfl⟩
    exact ⟨l.length, (hl l).symm⟩
  · change P (F ((enc l : List (Option Empty)).map fun _ => true)) = _
    rw [hl, hF, ht]

/-! ### Unary numbers -/

/-- A list of units is determined by its length. -/
theorem eq_replicate_length_unit (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-- The product of two unary numbers computed in polynomial time is computed in polynomial
time. -/
theorem PolyTime.unaryMul {a b : γ → ℕ} (ha : PolyTime fun c => List.replicate (a c) ())
    (hb : PolyTime fun c => List.replicate (b c) ()) :
    PolyTime fun c => List.replicate (a c * b c) () := by
  obtain ⟨qa, hqa⟩ := ha.size_le
  obtain ⟨qb, hqb⟩ := hb.size_le
  have key : ∀ (c : γ) (i : ℕ), (fun acc : List Unit => List.replicate (a c) () ++ acc)^[i] [] =
      List.replicate (a c * i) () := by
    intro c i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, ← List.replicate_add, Nat.mul_succ, Nat.add_comm]
  have hstep : PolyTime fun p : γ × List Unit => List.replicate (a p.1) () ++ p.2 :=
    (ha.comp PolyTime.fst').append PolyTime.snd'
  have h := PolyTime.iterate (f := fun c acc => List.replicate (a c) () ++ acc)
    (init := fun _ => ([] : List Unit)) (n := b) hstep (polyTime_const _) hb (qa * qb) ?_
  · exact h.congr fun c => key c (b c)
  · intro c i hi
    rw [key, size_replicate_unit, Polynomial.eval_mul]
    have h₁ := hqa c
    have h₂ := hqb c
    rw [size_replicate_unit] at h₁ h₂
    exact Nat.mul_le_mul h₁ (hi.trans h₂)

/-- The value of a polynomial at a unary number is computed in polynomial time, in unary. -/
theorem polyTime_unary_eval (p : Polynomial ℕ) :
    PolyTime fun l : List Unit => List.replicate (p.eval l.length) () := by
  have hid : PolyTime fun l : List Unit => List.replicate l.length () := polyTime_length
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.append hq).congr fun l => ?_
    rw [Polynomial.eval_add, List.replicate_add]
  | monomial n a =>
    induction n with
    | zero =>
      refine (polyTime_const (List.replicate a ())).congr fun l => ?_
      rw [Polynomial.eval_monomial, pow_zero, mul_one]
    | succ n ih =>
      refine (ih.unaryMul hid).congr fun l => ?_
      rw [Polynomial.eval_monomial, Polynomial.eval_monomial, pow_succ, mul_assoc]

/-! ### Lists of numbers in unary -/

/-- The code of a list of unary numbers: a separator before each member and one letter for each
unit. -/
theorem enc_list_list_unit (L : List (List Unit)) :
    (enc L : List (Option (Option Empty))) =
      L.flatMap fun u => none :: List.replicate u.length (some none) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    change (none : Option (Option Empty)) :: ((enc u : List (Option Empty)).map some ++ encList L)
      = _
    have e : (enc u : List (Option Empty)) = List.replicate u.length none := by
      have hu : u = List.replicate u.length () := List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
      conv_lhs => rw [hu]
      exact enc_replicate_unit _
    rw [e, List.map_replicate, List.flatMap_cons]
    exact congrArg (fun v => none :: (List.replicate u.length (some none) ++ v)) ih

/-- The numbers that a word of bits writes in unary, read with the units `acc` already counted:
each bit `true` counts one more unit and each bit `false` closes a number; a last number that is
not closed is kept if it is not zero. -/
def unaryDecodeAux : List Unit → List Bool → List (List Unit)
  | acc, [] => if acc.isEmpty then [] else [acc]
  | acc, true :: w => unaryDecodeAux (() :: acc) w
  | acc, false :: w => acc :: unaryDecodeAux [] w

/-- The list of unary numbers that a word of bits writes: each maximal run of bits `true` closed
by a bit `false` is one number; a last run that is not closed is kept if it is not empty. -/
def unaryDecode (w : List Bool) : List (List Unit) :=
  unaryDecodeAux [] w

/-- Reading the code of one number. -/
theorem unaryDecodeAux_replicate (acc : List Unit) (k : ℕ) (w : List Bool) :
    unaryDecodeAux acc (List.replicate k true ++ false :: w) =
      (List.replicate k () ++ acc) :: unaryDecodeAux [] w := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, unaryDecodeAux, ih, List.replicate_succ']
    simp

/-- Decoding the raw unary code of a list of numbers gives the numbers back. -/
theorem unaryDecode_unaryCode (l : List ℕ) :
    unaryDecode (wordCode.unaryCode l) = l.map fun k => List.replicate k () := by
  unfold unaryDecode
  induction l with
  | nil => rfl
  | cons k l ih =>
    have e : wordCode.unaryCode (k :: l) =
        List.replicate k true ++ false :: wordCode.unaryCode l := by
      simp [wordCode.unaryCode]
    rw [e, unaryDecodeAux_replicate, ih, List.append_nil, List.map_cons]

/-- The transducer that turns a raw unary code into the code of the list of numbers: a separator
and a unit at the first bit `true` of a number, a unit at each further one, a separator for a
number without units. The state says whether the current number has units. -/
def unaryDecodeStep (q : Bool) (b : Bool) : Bool × List (Option (Option Empty)) :=
  match q, b with
  | false, true => (true, [none, some none])
  | true, true => (true, [some none])
  | false, false => (false, [none])
  | true, false => (false, [])

/-- The transducer of `unaryDecode` writes the code of the decoded list. -/
theorem fwdRun_unaryDecode (acc : List Unit) (w : List Bool) :
    (enc (unaryDecodeAux acc w) : List (Option (Option Empty))) =
      (if acc.isEmpty then [] else none :: List.replicate acc.length (some none)) ++
        fwdRun unaryDecodeStep (fun _ => []) (!acc.isEmpty) w := by
  induction w generalizing acc with
  | nil =>
    rw [unaryDecodeAux, fwdRun_nil, List.append_nil]
    split_ifs with h
    · rfl
    · rw [enc_list_list_unit]
      simp
  | cons b w ih =>
    cases b with
    | true =>
      rw [unaryDecodeAux, ih, fwdRun_cons]
      cases acc with
      | nil => rfl
      | cons x acc =>
        change _ = (none :: List.replicate (acc.length + 1) (some none)) ++
          ([some none] ++ fwdRun unaryDecodeStep (fun _ => []) true w)
        rw [← List.append_assoc, List.cons_append, ← List.replicate_succ']
        rfl
    | false =>
      rw [unaryDecodeAux, fwdRun_cons]
      have e : (enc (acc :: unaryDecodeAux [] w) : List (Option (Option Empty))) =
          none :: List.replicate acc.length (some none) ++ enc (unaryDecodeAux [] w) := by
        rw [enc_list_list_unit, List.flatMap_cons, ← enc_list_list_unit]
      rw [e, ih]
      cases acc with
      | nil => rfl
      | cons x acc => rfl

/-- Decoding a raw unary code is computed in polynomial time. -/
theorem polyFun_enc_unaryDecode :
    PolyFun fun w : List Bool => (enc (unaryDecode w) : List (Option (Option Empty))) :=
  (polyFun_fwdRun unaryDecodeStep (fun _ => []) false).congr fun w => by
    rw [unaryDecode, fwdRun_unaryDecode]
    rfl

/-- The parser of raw unary codes is computed in polynomial time. -/
theorem polyTime_unaryDecode : PolyTime unaryDecode := by
  have h₁ : PolyFun (List.filterMap fun x : Option Bool => x) := polyFun_filterMap _
  refine PolyTime.of_polyFun (g := fun v : List (Option Bool) =>
    (enc (unaryDecode (v.filterMap fun x => x)) : List (Option (Option Empty))))
    (polyFun_enc_unaryDecode.comp h₁) fun w => ?_
  rw [filterMap_enc_list_bool]

/-! ### Descriptions of circuits -/

/-- The code of a list of steps of a circuit, the positions in unary: for each step a separator,
the letter of the gate and one letter for each unit of the position. -/
theorem enc_circuit {N : ℕ} (c : List (Fin N × List Unit)) :
    (enc c : List (Option (Fin N ⊕ Option Empty))) =
      c.flatMap fun s => none :: some (Sum.inl s.1) ::
        List.replicate s.2.length (some (Sum.inr none)) := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    change (none : Option (Fin N ⊕ Option Empty)) ::
      ((([s.1] : List (Fin N)).map Sum.inl ++ (enc s.2 : List (Option Empty)).map Sum.inr).map some
        ++ encList c) = _
    have e : (enc s.2 : List (Option Empty)) = List.replicate s.2.length none := by
      have hu : s.2 = List.replicate s.2.length () :=
        List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
      conv_lhs => rw [hu]
      exact enc_replicate_unit _
    rw [e, List.flatMap_cons]
    simp only [List.map_cons, List.map_nil, List.map_replicate, List.cons_append,
      List.nil_append]
    exact congrArg (fun v => none :: some (Sum.inl s.1) ::
      (List.replicate s.2.length (some (Sum.inr none)) ++ v)) ih

/-- The transducer that reads the raw description of a circuit over `N` gates. In a state
`Sum.inl j` it is reading the index of a gate and has counted `j` bits `true`; at the bit `false`
it writes a separator and the gate. In the state `Sum.inr ()` it is reading a position and writes
one unit for each bit `true`. -/
def circuitStep (N : ℕ) (q : Fin (N + 1) ⊕ Unit) (b : Bool) :
    (Fin (N + 1) ⊕ Unit) × List (Option (Fin N ⊕ Option Empty)) :=
  match q, b with
  | Sum.inl j, true => (Sum.inl (if h : (j : ℕ) < N then ⟨j + 1, by omega⟩ else j), [])
  | Sum.inl j, false =>
    (Sum.inr (), if h : (j : ℕ) < N then [none, some (Sum.inl ⟨j, h⟩)] else [])
  | Sum.inr _, true => (Sum.inr (), [some (Sum.inr none)])
  | Sum.inr _, false => (Sum.inl 0, [])

/-- Counting the bits of the index of a gate. -/
theorem fwdRun_circuit_index {N : ℕ} (k j : ℕ) (hjk : j + k ≤ N) (w : List Bool) :
    fwdRun (circuitStep N) (fun _ => []) (Sum.inl ⟨j, by omega⟩) (List.replicate k true ++ w) =
      fwdRun (circuitStep N) (fun _ => []) (Sum.inl ⟨j + k, by omega⟩) w := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, fwdRun_cons]
    have h : (j : ℕ) < N := by omega
    have e : circuitStep N (Sum.inl ⟨j, by omega⟩) true = (Sum.inl ⟨j + 1, by omega⟩, []) := by
      simp [circuitStep, h]
    rw [e, List.nil_append, ih (j + 1) (by omega)]
    congr 3
    omega

/-- The transducer of circuit descriptions turns the raw description of a circuit into the code
of its list of steps, the positions in unary. -/
theorem fwdRun_circuitCode {N : ℕ} (c : List (Fin N × ℕ)) :
    fwdRun (circuitStep N) (fun _ => []) (Sum.inl 0) (InBQP.circuitCode c) =
      enc (c.map fun s => (s.1, List.replicate s.2 ())) := by
  induction c with
  | nil => rfl
  | cons s c ih =>
    have e₁ : InBQP.circuitCode (s :: c) = List.replicate (s.1 : ℕ) true ++
        (false :: (List.replicate s.2 true ++ false :: InBQP.circuitCode c)) := by
      simp [InBQP.circuitCode]
    have h0 : (Sum.inl 0 : Fin (N + 1) ⊕ Unit) = Sum.inl ⟨0, by omega⟩ := rfl
    rw [e₁, h0, fwdRun_circuit_index (s.1 : ℕ) 0 (by have := s.1.isLt; omega), fwdRun_cons]
    have e₂ : circuitStep N (Sum.inl ⟨0 + (s.1 : ℕ), by have := s.1.isLt; omega⟩) false =
        (Sum.inr (), [none, some (Sum.inl s.1)]) := by
      simp [circuitStep]
    rw [e₂, fwdRun_append_of_fixed _ _ _ _ _ fun x hx => by
      rw [List.eq_of_mem_replicate hx]
      rfl, fwdRun_cons]
    change _ ++ (_ ++ ([] ++ fwdRun (circuitStep N) (fun _ => []) (Sum.inl 0) _)) = _
    rw [ih, List.map_cons, enc_circuit, enc_circuit, List.flatMap_cons, List.length_replicate]
    have e₃ : ((List.replicate s.2 true).flatMap fun a => (circuitStep N (Sum.inr ()) a).2) =
        List.replicate s.2 (some (Sum.inr none)) := by
      induction s.2 with
      | zero => rfl
      | succ k ihk => rw [List.replicate_succ, List.flatMap_cons, ihk]; rfl
    rw [e₃]
    rfl

/-- The steps of the circuits of a uniform family, each a gate with its position in unary, are
computed in polynomial time from the number of the circuit in unary. -/
theorem polyTime_circuit_of_inFP {N : ℕ} {δ : ℕ → List (Fin N × ℕ)}
    (h : InFP (fun n : ℕ => List.replicate n true) InBQP.circuitCode δ) :
    PolyTime fun l : List Unit => (δ l.length).map fun s => (s.1, List.replicate s.2 ()) :=
  polyTime_of_inFP_unary h (polyFun_fwdRun (circuitStep N) (fun _ => []) (Sum.inl 0))
    fwdRun_circuitCode

/-! ### Binary numerals -/

/-- The number written in binary by a list of bits, highest digit first, is the number whose
digits, lowest first, are the mirror image of the list. -/
theorem natOfBits_eq_bitsVal_reverse (l : List Bool) :
    dyadicOfBits.natOfBits l = TM2.bitsVal l.reverse := by
  have h : ∀ l : List Bool, TM2.bitsVal l = Nat.ofDigits 2 (l.map Bool.toNat) := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [TM2.bitsVal, Nat.ofDigits_cons, ih]
  rw [dyadicOfBits.natOfBits, h]

/-- The number written in binary by a list of bits, highest digit first and with any number of
zeros at the head, is computed in polynomial time. -/
theorem polyTime_natOfBits : PolyTime dyadicOfBits.natOfBits :=
  polyTime_bitsVal_reverse.congr fun l => (natOfBits_eq_bitsVal_reverse l).symm

/-! ### Lists of integers in binary -/

/-- A number that is not zero has a one as its highest binary digit. -/
theorem exists_bits_eq_append_true {n : ℕ} (hn : n ≠ 0) : ∃ l, n.bits = l ++ [true] := by
  induction n using Nat.binaryRec' with
  | zero => exact absurd rfl hn
  | bit b m hbm ih =>
    rw [Nat.bits_append_bit m b hbm]
    by_cases hm : m = 0
    · subst hm
      rw [hbm rfl]
      exact ⟨[], rfl⟩
    · obtain ⟨l, hl⟩ := ih hm
      exact ⟨b :: l, by rw [hl]; rfl⟩

/-- The first transducer of the parser of lists of integers: it marks the sign bit of each
integer as `Sum.inl`, its binary digits as `Sum.inr (some ·)` and the comma as `Sum.inr none`,
and it drops the single digit of the numeral of zero. The state `0` expects a sign bit, the
state `1` the first digit, the state `2` the other digits. -/
def intCleanStep (q : Fin 3) (x : Γ') : Fin 3 × List (Bool ⊕ Option Bool) :=
  match x, q with
  | Γ'.comma, _ => (0, [Sum.inr none])
  | Γ'.bit s, 0 => (1, [Sum.inl s])
  | Γ'.bit false, 1 => (2, [])
  | Γ'.bit true, 1 => (2, [Sum.inr (some true)])
  | Γ'.bit d, 2 => (2, [Sum.inr (some d)])
  | _, q => (q, [])

/-- The marked word of a list of integers: for each integer its sign bit, the binary digits of
its absolute value, highest first and none for zero, and a comma. -/
def cleanInts (l : List ℤ) : List (Bool ⊕ Option Bool) :=
  l.flatMap fun z => Sum.inl (decide (z < 0)) ::
    ((z.natAbs.bits.reverse.map fun d => Sum.inr (some d)) ++ [Sum.inr none])

/-- The first transducer of the parser on the numeral of a natural number followed by a comma. -/
theorem fwdRun_intClean_binaryNat (n : ℕ) (w : List Γ') :
    fwdRun intCleanStep (fun _ => []) 1 (binaryNat n ++ Γ'.comma :: w) =
      (n.bits.reverse.map fun d => Sum.inr (some d)) ++ Sum.inr none ::
        fwdRun intCleanStep (fun _ => []) 0 w := by
  by_cases hn : n = 0
  · subst hn
    rfl
  · obtain ⟨l, hl⟩ := exists_bits_eq_append_true hn
    rw [binaryNat, if_neg hn, hl, List.map_append, List.reverse_append, List.reverse_append]
    change fwdRun intCleanStep (fun _ => []) 1
      (Γ'.bit true :: ((l.map Γ'.bit).reverse ++ Γ'.comma :: w)) = _
    rw [fwdRun_cons]
    change [Sum.inr (some true)] ++ fwdRun intCleanStep (fun _ => []) 2 _ = _
    rw [fwdRun_append_of_fixed _ _ _ _ _ fun x hx => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      rfl, fwdRun_cons]
    have e : ((l.map Γ'.bit).reverse.flatMap fun a => (intCleanStep 2 a).2) =
        l.reverse.map fun d => Sum.inr (some d) := by
      rw [← List.map_reverse, List.flatMap_map]
      induction l.reverse with
      | nil => rfl
      | cons d r ih => rw [List.flatMap_cons, ih]; rfl
    rw [e]
    rfl

/-- The first transducer of the parser writes the marked word of a list of integers. -/
theorem fwdRun_intClean (l : List ℤ) :
    fwdRun intCleanStep (fun _ => []) 0 (intListCode l) = cleanInts l := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    have e : intListCode (z :: l) =
        Γ'.bit (decide (z < 0)) :: (binaryNat z.natAbs ++ Γ'.comma :: intListCode l) := by
      simp [intListCode, binaryInt]
    rw [e, fwdRun_cons]
    change [Sum.inl (decide (z < 0))] ++ fwdRun intCleanStep (fun _ => []) 1 _ = _
    rw [fwdRun_intClean_binaryNat, ih]
    simp [cleanInts]

/-- The letters of the code of a list of pairs of a number and a sign that the marked letters
become: a separator for a comma, a digit of the number, the sign. -/
def intLetterCode : Bool ⊕ Option Bool → List (Option (Bool ⊕ Bool))
  | Sum.inr none => [none]
  | Sum.inr (some d) => [some (Sum.inl d)]
  | Sum.inl s => [some (Sum.inr s)]

/-- The parser of lists of integers: mark the letters, turn the word around, and translate the
letters. -/
def parseInts (w : List Γ') : List (Option (Bool ⊕ Bool)) :=
  (fwdRun intCleanStep (fun _ => []) 0 w).reverse.flatMap intLetterCode

/-- The parser of lists of integers is computed in polynomial time. -/
theorem polyFun_parseInts : PolyFun parseInts := by
  have h₁ : PolyFun (fwdRun intCleanStep (fun _ => []) 0) := polyFun_fwdRun _ _ _
  have h₂ : PolyFun (List.reverse : List (Bool ⊕ Option Bool) → _) := polyFun_reverse
  have h₃ : PolyFun fun v : List (Bool ⊕ Option Bool) => v.flatMap intLetterCode :=
    polyFun_flatMap _
  exact h₃.comp (h₂.comp h₁)

/-- The code of a list of pairs of a number and a sign: for each pair a separator, the binary
digits of the number, lowest first, and the sign. -/
theorem enc_list_nat_bool (m : List (ℕ × Bool)) :
    (enc m : List (Option (Bool ⊕ Bool))) = m.flatMap fun p =>
      none :: ((p.1.bits.map fun d => some (Sum.inl d)) ++ [some (Sum.inr p.2)]) := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    change (none : Option (Bool ⊕ Bool)) ::
      ((p.1.bits.map Sum.inl ++ ([p.2] : List Bool).map Sum.inr).map some ++ encList m) = _
    rw [List.flatMap_cons]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.cons_append,
      List.append_assoc, List.nil_append]
    exact congrArg (fun v => none :: (p.1.bits.map (some ∘ Sum.inl) ++
      some (Sum.inr p.2) :: v)) ih

/-- On the word that writes a list of integers, the parser gives the code of the list, in the
opposite order, of the absolute values with the signs (`true` for a negative integer). -/
theorem parseInts_intListCode (l : List ℤ) :
    parseInts (intListCode l) = enc (l.reverse.map fun z => (z.natAbs, decide (z < 0))) := by
  rw [parseInts, fwdRun_intClean, enc_list_nat_bool]
  induction l with
  | nil => rfl
  | cons z l ih =>
    have e : cleanInts (z :: l) = Sum.inl (decide (z < 0)) ::
        ((z.natAbs.bits.reverse.map fun d => Sum.inr (some d)) ++ [Sum.inr none]) ++
          cleanInts l := rfl
    have e₃ : ((z :: l).reverse.map fun z : ℤ => (z.natAbs, decide (z < 0))) =
        (l.reverse.map fun z : ℤ => (z.natAbs, decide (z < 0))) ++
          [(z.natAbs, decide (z < 0))] := by
      rw [List.reverse_cons, List.map_append]
      rfl
    have e₂ : ((z.natAbs.bits.map fun d => (Sum.inr (some d) : Bool ⊕ Option Bool)).flatMap
        intLetterCode) = z.natAbs.bits.map fun d => some (Sum.inl d) := by
      rw [List.flatMap_map]
      induction z.natAbs.bits with
      | nil => rfl
      | cons d r ihr => rw [List.flatMap_cons, ihr]; rfl
    rw [e, List.reverse_append, List.flatMap_append, ih, e₃, List.flatMap_append]
    congr 1
    rw [List.reverse_cons, List.reverse_append, ← List.map_reverse, List.reverse_reverse,
      List.flatMap_append, List.flatMap_append, e₂]
    simp [intLetterCode]

/-- For a function in FP on numbers in unary whose values are written as lists of integers in
binary, the absolute values and the signs of these integers, in the opposite order, are computed
in polynomial time. -/
theorem polyTime_ints_of_inFP {ρ : Type} {ints : ρ → List ℤ} {f : ℕ → ρ}
    (h : InFP (fun n : ℕ => List.replicate n true) (fun b => intListCode (ints b)) f) :
    PolyTime fun l : List Unit =>
      (ints (f l.length)).reverse.map fun z : ℤ => (z.natAbs, decide (z < 0)) :=
  polyTime_of_inFP_unary (γ := List (ℕ × Bool)) h polyFun_parseInts
    (t := fun b => (ints b).reverse.map fun z : ℤ => (z.natAbs, decide (z < 0)))
    fun b => parseInts_intListCode (ints b)

/-- For a function in FP on numbers in unary whose values are pairs of rational numbers, written
as in `Complexity.IsEfficientlyComputable`, the absolute value and the sign of the numerator and
the denominator of each of the two rationals are computed in polynomial time. -/
theorem polyTime_rat_pair_of_inFP {f : ℕ → ℚ × ℚ}
    (h : InFP (fun n : ℕ => List.replicate n true)
      (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den]) f) :
    PolyTime fun l : List Unit =>
      ((((f l.length).1.num.natAbs, decide ((f l.length).1.num < 0)), (f l.length).1.den),
        (((f l.length).2.num.natAbs, decide ((f l.length).2.num < 0)), (f l.length).2.den)) := by
  have hL := polyTime_ints_of_inFP (ints := fun q : ℚ × ℚ =>
    [q.1.num, (q.1.den : ℤ), q.2.num, (q.2.den : ℤ)]) h
  have key : ∀ L : List Unit → List (ℕ × Bool), PolyTime L → PolyTime fun l =>
      (((L l).tail.tail.tail.head?.getD (0, false), ((L l).tail.tail.head?.getD (0, false)).1),
        ((L l).tail.head?.getD (0, false), ((L l).head?.getD (0, false)).1)) := by
    intro L hL
    fun_prop
  refine (key _ hL).congr fun l => ?_
  simp

/-! ### The numerators of a raw answer -/

/-- One round of halving a unary number: every second unit is kept. -/
def halfStep (s : Bool × List Unit) (_ : Unit) : Bool × List Unit :=
  bif s.1 then (false, () :: s.2) else (true, s.2)

/-- Halving a unary number by keeping every second unit. -/
theorem foldl_halfStep (n : ℕ) (b : Bool) (acc : List Unit) :
    (List.replicate n ()).foldl halfStep (b, acc) =
      (decide ((n + b.toNat) % 2 = 1), List.replicate ((n + b.toNat) / 2) () ++ acc) := by
  induction n generalizing b acc with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    cases b with
    | false =>
      change (List.replicate n ()).foldl halfStep (true, acc) = _
      rw [ih]
      rfl
    | true =>
      change (List.replicate n ()).foldl halfStep (false, () :: acc) = _
      rw [ih]
      have e : (n + 1 + true.toNat) / 2 = (n + false.toNat) / 2 + 1 := by
        simp only [Bool.toNat_true, Bool.toNat_false]
        omega
      have e' : (n + 1 + true.toNat) % 2 = (n + false.toNat) % 2 := by
        simp only [Bool.toNat_true, Bool.toNat_false]
        omega
      rw [e, e', List.replicate_succ', List.append_assoc]
      rfl

/-- Half of a unary number, rounded down, is computed in polynomial time. -/
theorem polyTime_unary_half :
    PolyTime fun u : List Unit => List.replicate (u.length / 2) () := by
  have hf : PolyTime fun p : List Unit × (Bool × List Unit) × Unit => halfStep p.2.1 p.2.2 := by
    unfold halfStep
    fun_prop
  have h := PolyTime.foldl_of_size_le_add (f := fun (_ : List Unit) s x => halfStep s x)
    (init := fun _ => (false, ([] : List Unit))) (l := fun u : List Unit => u) hf
    (polyTime_const _) polyTime_id (Polynomial.C 1) fun c b a _ => by
      rw [Polynomial.eval_C]
      obtain ⟨t, acc⟩ := b
      cases t
      · change size (true, acc) ≤ size (false, acc) + 1
        rw [size_prod, size_prod]
        exact Nat.le_succ _
      · change size (false, () :: acc) ≤ size (true, acc) + 1
        rw [size_prod, size_prod, size_cons]
        change (1 : ℕ) + (0 + size acc + 1) ≤ 1 + size acc + 1
        omega
  refine (PolyTime.snd h).congr fun u => ?_
  have hu : u = List.replicate u.length () := eq_replicate_length_unit u
  conv_lhs => rw [hu]
  rw [foldl_halfStep]
  simp

/-- One round of the search for the bits of a raw answer behind its leading bits `true` and the
bit `false` that ends them: before that bit `false` nothing is kept, after it every bit. -/
def restStep (s : Bool × List Bool) (b : Bool) : Bool × List Bool :=
  bif s.1 then (true, s.2 ++ [b]) else bif b then (false, []) else (true, [])

/-- Once the bit `false` has been passed, every bit is kept. -/
theorem foldl_restStep_true (w acc : List Bool) :
    w.foldl restStep (true, acc) = (true, acc ++ w) := by
  induction w generalizing acc with
  | nil => rw [List.foldl_nil, List.append_nil]
  | cons b w ih =>
    rw [List.foldl_cons]
    change w.foldl restStep (true, acc ++ [b]) = _
    rw [ih, List.append_assoc]
    rfl

/-- The bits of a raw answer behind its leading bits `true` and the bit `false` that ends
them, as a fold. -/
theorem foldl_restStep (y : List Bool) :
    (y.foldl restStep (false, [])).2 = y.drop (dyadicOfBits.exponent y + 1) := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.foldl_cons]
    cases b with
    | false =>
      change (y.foldl restStep (true, [])).2 = _
      rw [foldl_restStep_true]
      rfl
    | true =>
      change (y.foldl restStep (false, [])).2 = _
      rw [ih]
      rfl

/-- The bits of a raw answer behind its leading bits `true` and the bit `false` that ends them
are computed in polynomial time. -/
theorem polyTime_dyadic_rest :
    PolyTime fun y : List Bool => y.drop (dyadicOfBits.exponent y + 1) := by
  have hf : PolyTime fun p : List Bool × (Bool × List Bool) × Bool => restStep p.2.1 p.2.2 := by
    unfold restStep
    fun_prop
  have h := PolyTime.foldl_of_size_le_add (f := fun (_ : List Bool) s x => restStep s x)
    (init := fun _ => (false, ([] : List Bool))) (l := fun y : List Bool => y) hf
    (polyTime_const _) polyTime_id (Polynomial.C 2) fun c b a _ => by
      rw [Polynomial.eval_C]
      obtain ⟨t, acc⟩ := b
      cases t
      · cases a
        · change size (true, ([] : List Bool)) ≤ size (false, acc) + 2
          rw [size_prod, size_prod]
          change 1 + 0 ≤ 1 + size acc + 2
          omega
        · change size (false, ([] : List Bool)) ≤ size (false, acc) + 2
          rw [size_prod, size_prod]
          change 1 + 0 ≤ 1 + size acc + 2
          omega
      · change size (true, acc ++ [a]) ≤ size (true, acc) + 2
        rw [size_prod, size_prod, size_append, size_cons]
        change (1 : ℕ) + (size acc + (1 + 0 + 1)) ≤ 1 + size acc + 2
        omega
  exact (PolyTime.snd h).congr foldl_restStep

/-- The sign bits and the magnitudes of the two numerators that a raw answer writes: the bits
behind the leading bits `true` and the bit `false` that ends them are cut into two halves, and
each half gives its first bit, `false` if there is none, and the number written in binary by its
other bits. -/
def dyadicParts (y : List Bool) : (Bool × ℕ) × (Bool × ℕ) :=
  ((((y.drop (dyadicOfBits.exponent y + 1)).take
        ((y.drop (dyadicOfBits.exponent y + 1)).length / 2)).head?.getD false,
      dyadicOfBits.natOfBits ((y.drop (dyadicOfBits.exponent y + 1)).take
        ((y.drop (dyadicOfBits.exponent y + 1)).length / 2)).tail),
    (((y.drop (dyadicOfBits.exponent y + 1)).drop
        ((y.drop (dyadicOfBits.exponent y + 1)).length / 2)).head?.getD false,
      dyadicOfBits.natOfBits ((y.drop (dyadicOfBits.exponent y + 1)).drop
        ((y.drop (dyadicOfBits.exponent y + 1)).length / 2)).tail))

/-- The integer written by a sign bit and binary digits, from its sign bit and magnitude. -/
theorem intOfBits_eq (v : List Bool) :
    dyadicOfBits.intOfBits v =
      if v.head?.getD false then -(dyadicOfBits.natOfBits v.tail : ℤ)
      else (dyadicOfBits.natOfBits v.tail : ℤ) := by
  cases v with
  | nil => rfl
  | cons s l => rfl

/-- The numerator of the real part of the number that a raw answer writes, from its sign bit
and magnitude. -/
theorem numRe_eq_dyadicParts (y : List Bool) :
    dyadicOfBits.numRe y =
      if (dyadicParts y).1.1 then -((dyadicParts y).1.2 : ℤ) else ((dyadicParts y).1.2 : ℤ) :=
  intOfBits_eq _

/-- The numerator of the imaginary part of the number that a raw answer writes, from its sign
bit and magnitude. -/
theorem numIm_eq_dyadicParts (y : List Bool) :
    dyadicOfBits.numIm y =
      if (dyadicParts y).2.1 then -((dyadicParts y).2.2 : ℤ) else ((dyadicParts y).2.2 : ℤ) :=
  intOfBits_eq _

/-- The sign bits and the magnitudes of the numerators of a raw answer are computed in polynomial
time. -/
theorem polyTime_dyadicParts : PolyTime dyadicParts := by
  have hR := polyTime_dyadic_rest
  have hh : PolyTime fun y : List Bool =>
      List.replicate ((y.drop (dyadicOfBits.exponent y + 1)).length / 2) () :=
    (polyTime_unary_half.comp (PolyTime.length hR)).congr fun y => by
      rw [List.length_replicate]
  have part : ∀ v : List Bool → List Bool, PolyTime v → PolyTime fun y =>
      ((v y).head?.getD false, dyadicOfBits.natOfBits (v y).tail) := fun v hv =>
    ((PolyTime.head? hv).getD (polyTime_const false)).prodMk
      (polyTime_natOfBits.comp (PolyTime.tail hv))
  exact (part _ (PolyTime.take hh hR)).prodMk (part _ (PolyTime.drop hh hR))

end Complexity
