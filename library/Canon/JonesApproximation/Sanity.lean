import Canon.JonesApproximation
import Canon.Lemmas.Diagram.Orientable
import Mathlib.Computability.Encoding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Norm

/-!
# Tests for the bit strings of the Jones approximation problems

* Codes of words and of instances: computed values on the round unknot and on the Hopf link, drawn
  as plat closures, injectivity, polynomial bounds on the length, and every word is part of an
  instance.
* Answers: computed values, every complex number with dyadic rational parts is written by a
  string, of length linear in the number of binary digits of its numerators, such numbers are
  dense, and one third is written by no string.
-/

namespace JonesApproximation

open wordCode instanceCode dyadicOfBits

/-! ### Lists of numbers in unary -/

theorem unaryCode_cons (k : ℕ) (l : List ℕ) :
    unaryCode (k :: l) = List.replicate k true ++ false :: unaryCode l := by
  simp [unaryCode]

theorem unaryCode_append (l l' : List ℕ) : unaryCode (l ++ l') = unaryCode l ++ unaryCode l' := by
  simp [unaryCode]

/-- A number in unary is the unary numeral of Mathlib followed by the closing bit. -/
theorem unaryCode_singleton (k : ℕ) :
    unaryCode [k] = Computability.unaryEncodeNat k ++ [false] := by
  simp only [unaryCode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Computability.unaryEncodeNat, ih]

theorem replicate_true_append_false_inj {a b : ℕ} {x y : List Bool}
    (h : List.replicate a true ++ false :: x = List.replicate b true ++ false :: y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [List.replicate_succ] at h
    | succ b =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by rw [h1], h2⟩

/-- Different lists of numbers have different unary codes. -/
theorem unaryCode_injective : Function.Injective unaryCode := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => rfl
    | cons k l' =>
      rw [unaryCode_cons] at h
      have := congrArg List.length h
      simp [unaryCode] at this
  | cons k l ih =>
    intro l' h
    cases l' with
    | nil =>
      rw [unaryCode_cons] at h
      have := congrArg List.length h
      simp [unaryCode] at this
    | cons k' l' =>
      rw [unaryCode_cons, unaryCode_cons] at h
      obtain ⟨h1, h2⟩ := replicate_true_append_false_inj h
      rw [h1, ih h2]

/-- The unary code of a list has one bit for each unit of each member and one closing bit for
each member. -/
theorem unaryCode_length (l : List ℕ) : (unaryCode l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [unaryCode_cons]
    simp [ih]
    ring

/-! ### Codes of words -/

theorem wordNumbers_cons {n : ℕ} (x : Fin (2 * n - 1) × Bool)
    (w : List (Fin (2 * n - 1) × Bool)) :
    wordNumbers (x :: w) = x.1.val :: x.2.toNat :: wordNumbers w := by
  simp [wordNumbers]

theorem wordNumbers_length {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) :
    (wordNumbers w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [wordNumbers_cons]; simp [ih]; ring

theorem wordNumbers_injective {n : ℕ} :
    Function.Injective (wordNumbers : List (Fin (2 * n - 1) × Bool) → List ℕ) := by
  intro w
  induction w with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons x w' => rw [wordNumbers_cons] at h; simp [wordNumbers] at h
  | cons x w ih =>
    intro w' h
    cases w' with
    | nil => rw [wordNumbers_cons] at h; simp [wordNumbers] at h
    | cons x' w' =>
      rw [wordNumbers_cons, wordNumbers_cons] at h
      simp only [List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hx : x = x' := by
        refine Prod.ext (Fin.ext h1) ?_
        revert h2
        cases x.2 <;> cases x'.2 <;> simp
      rw [hx, ih h3]

theorem wordNumbers_sum_le {n : ℕ} (w : List (Fin (2 * n - 1) × Bool)) :
    (wordNumbers w).sum ≤ 2 * n * w.length := by
  induction w with
  | nil => simp [wordNumbers]
  | cons x w ih =>
    rw [wordNumbers_cons]
    have h1 := x.1.isLt
    have h2 : x.2.toNat ≤ 1 := Bool.toNat_le x.2
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The code of a word of two letters on four strands. -/
theorem wordCode_value :
    wordCode 2 [(1, true), (1, false)] =
      [true, true, false, true, true, false, true, false, true, false, true, false, false] := by
  decide

/-- The code of the empty word on `2n` strands is `n` in unary followed by zero in unary. -/
theorem wordCode_nil (n : ℕ) : wordCode n [] = List.replicate n true ++ [false, false] := by
  simp [wordCode, wordNumbers, unaryCode]

/-- A generator and its inverse have different codes. -/
theorem wordCode_generator_ne_inverse : wordCode 1 [(0, true)] ≠ wordCode 1 [(0, false)] := by
  decide

/-- The code determines the number of strands and the word. -/
theorem wordCode_injective {n n' : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {w' : List (Fin (2 * n' - 1) × Bool)} (h : wordCode n w = wordCode n' w') :
    (⟨n, w⟩ : Σ n : ℕ, List (Fin (2 * n - 1) × Bool)) = ⟨n', w'⟩ := by
  have h' := unaryCode_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h'
  obtain ⟨rfl, -, h3⟩ := h'
  rw [wordNumbers_injective h3]

/-- The length of the code is bounded by a polynomial in the number of strands and the number of
letters. -/
theorem wordCode_length_le (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    (wordCode n w).length ≤ (2 * n + 3) * (w.length + 1) := by
  have h := wordNumbers_sum_le w
  simp only [wordCode, unaryCode_length, List.cons_append, List.nil_append, List.sum_cons,
    List.length_cons, wordNumbers_length]
  nlinarith

/-- A string that writes a single number is not the code of a word. -/
theorem wordCode_ne_one (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    wordCode n w ≠ [true, false] := by
  intro h
  have h1 : wordCode n w = unaryCode [1] := by rw [h]; rfl
  have h2 := congrArg List.length (unaryCode_injective h1)
  simp at h2

/-! ### Codes of instances -/

/-- The two orientations of the round unknot, the plat closure of the empty word on two
strands. -/
def unknotOrientation (b : Bool) : (Braid.platClosure 1 []).Orientation where
  out := fun _ => false
  out_edge := fun d => d.1.elim0
  out_opp := fun d => d.1.elim0
  loopDir := fun _ => b

/-- The orientation of the Hopf link, drawn as the plat closure of the square of the middle
generator on four strands, in which both strands point down at both crossings. -/
def hopfOrientation :
    (Braid.platClosure 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)]).Orientation where
  out := fun d => d.2 == 0 || d.2 == 3
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

/-- The orientation of the same diagram of the Hopf link with one of the two components
reversed. -/
def hopfOrientationReversed :
    (Braid.platClosure 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)]).Orientation where
  out := fun d => (d.2 == 0 || d.2 == 3) != (d.1.val + d.2.val == 1 || d.1.val + d.2.val == 3)
  out_edge := by decide
  out_opp := by decide
  loopDir := fun i => i.elim0

theorem instanceCode_unknot :
    instanceCode 1 [] (unknotOrientation false) 3 =
      [true, true, true, false, true, false, false, false] := by
  decide

theorem instanceCode_unknot_ne :
    instanceCode 1 [] (unknotOrientation true) 1 ≠
      instanceCode 1 [] (unknotOrientation false) 1 := by
  decide

theorem instanceCode_accuracy_ne :
    instanceCode 1 [] (unknotOrientation false) 1 ≠
      instanceCode 1 [] (unknotOrientation false) 2 := by
  decide

theorem instanceCode_hopf :
    instanceCode 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)] hopfOrientation 1 =
      [true, false] ++
        [true, true, false, true, true, false, true, false, true, false, true, false, true,
          false] ++
        [true, false, false, true, false, false] := by
  decide

theorem instanceCode_hopf_ne :
    instanceCode 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)] hopfOrientation 1 ≠
      instanceCode 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)] hopfOrientationReversed 1 := by
  decide

theorem flatMap_pair_inj {α : Type*} {f g f' g' : α → ℕ} (l : List α)
    (h : (l.flatMap fun c => [f c, g c]) = l.flatMap fun c => [f' c, g' c]) :
    ∀ c ∈ l, f c = f' c ∧ g c = g' c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨h.1, h.2.1⟩
    · exact ih h.2.2 c hc

theorem flatMap_pair_length {α : Type*} (f g : α → ℕ) (l : List α) :
    (l.flatMap fun c => [f c, g c]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]; ring

theorem orientationNumbers_injective {D : Diagram.PD} :
    Function.Injective (orientationNumbers : D.Orientation → List ℕ) := by
  intro o o' h
  unfold orientationNumbers at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [flatMap_pair_length, flatMap_pair_length])
  have hout : ∀ c : Fin D.numCrossings,
      o.out (c, 0) = o'.out (c, 0) ∧ o.out (c, 1) = o'.out (c, 1) := by
    intro c
    have := flatMap_pair_inj _ h1 c (List.mem_finRange c)
    constructor
    · have h0 := this.1
      revert h0
      cases o.out (c, 0) <;> cases o'.out (c, 0) <;> simp
    · have h0 := this.2
      revert h0
      cases o.out (c, 1) <;> cases o'.out (c, 1) <;> simp
  have hloop : ∀ i : Fin D.loops, o.loopDir i = o'.loopDir i := by
    intro i
    have := (List.map_inj_left.1 h2) i (List.mem_finRange i)
    revert this
    cases o.loopDir i <;> cases o'.loopDir i <;> simp
  have hall : ∀ d : D.Dart, o.out d = o'.out d := by
    rintro ⟨c, i⟩
    have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 0 + 2 ∨ j = 1 + 2 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl
    · exact (hout c).1
    · exact (hout c).2
    · have e1 := o.out_opp (c, 0)
      have e2 := o'.out_opp (c, 0)
      simp only [Diagram.PD.opp] at e1 e2
      rw [e1, e2, (hout c).1]
    · have e1 := o.out_opp (c, 1)
      have e2 := o'.out_opp (c, 1)
      simp only [Diagram.PD.opp] at e1 e2
      rw [e1, e2, (hout c).2]
  obtain ⟨out, he, ho, ld⟩ := o
  obtain ⟨out', he', ho', ld'⟩ := o'
  have e1 : out = out' := funext hall
  have e2 : ld = ld' := funext hloop
  subst e1 e2
  rfl

/-- The crossings are written in increasing order: for the Hopf link with one component reversed
the two crossings have different directions. -/
theorem instanceCode_hopfReversed :
    instanceCode 2 [((1 : Fin (2 * 2 - 1)), true), (1, true)] hopfOrientationReversed 1 =
      [true, false] ++
        [true, true, false, true, true, false, true, false, true, false, true, false, true,
          false] ++
        [true, false, true, false, false, false] := by
  decide

/-- The code determines the accuracy, the number of strands, the word and the orientation. -/
theorem instanceCode_injective {n n' : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {w' : List (Fin (2 * n' - 1) × Bool)} {o : (Braid.platClosure n w).Orientation}
    {o' : (Braid.platClosure n' w').Orientation} {N N' : ℕ}
    (h : instanceCode n w o N = instanceCode n' w' o' N') :
    N = N' ∧ (⟨n, w, o⟩ : Σ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)),
      (Braid.platClosure n w).Orientation) = ⟨n', w', o'⟩ := by
  unfold instanceCode wordCode at h
  rw [← unaryCode_append, ← unaryCode_append, ← unaryCode_append, ← unaryCode_append] at h
  have h' := unaryCode_injective h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h'
  obtain ⟨hN, rfl, hm, h3⟩ := h'
  obtain ⟨h4, h5⟩ := List.append_inj h3 (by rw [wordNumbers_length, wordNumbers_length, hm])
  have hw := wordNumbers_injective h4
  subst hw
  rw [orientationNumbers_injective h5]
  exact ⟨hN, rfl⟩

/-- Every word is part of an instance, with every accuracy: its plat closure has an
orientation. -/
theorem range_instanceCode_nonempty (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (N : ℕ) :
    (Set.range fun o : (Braid.platClosure n w).Orientation => instanceCode n w o N).Nonempty := by
  obtain ⟨o⟩ := Diagram.PD.nonempty_orientation (Braid.platClosure n w)
  exact ⟨_, o, rfl⟩

theorem orientationNumbers_sum_le {D : Diagram.PD} (o : D.Orientation) :
    (orientationNumbers o).sum ≤ 2 * D.numCrossings + D.loops := by
  unfold orientationNumbers
  rw [List.sum_append]
  have h1 : ∀ l : List (Fin D.numCrossings),
      (l.flatMap fun c => [(o.out (c, 0)).toNat, (o.out (c, 1)).toNat]).sum ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := Bool.toNat_le (o.out (a, 0))
      have hb := Bool.toNat_le (o.out (a, 1))
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons,
        List.length_cons]
      omega
  have h2 : ∀ l : List (Fin D.loops), (l.map fun i => (o.loopDir i).toNat).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := Bool.toNat_le (o.loopDir a)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have := h1 (List.finRange D.numCrossings)
  have := h2 (List.finRange D.loops)
  simp only [List.length_finRange] at *
  omega

theorem orientationNumbers_length {D : Diagram.PD} (o : D.Orientation) :
    (orientationNumbers o).length = 2 * D.numCrossings + D.loops := by
  unfold orientationNumbers
  rw [List.length_append, flatMap_pair_length]
  simp

theorem platClosure_loops_le (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) :
    (Braid.platClosure n w).loops ≤ n := by
  unfold Braid.platClosure
  simp only
  exact (List.length_filter_le _ _).trans (by simp)

/-- The length of the code is bounded by a polynomial in the accuracy, the number of strands and
the number of letters. -/
theorem instanceCode_length_le (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) :
    (instanceCode n w o N).length ≤ N + (3 * n + 8) * (w.length + 1) := by
  have h1 := wordNumbers_sum_le w
  have h2 := orientationNumbers_sum_le o
  have h3 := orientationNumbers_length o
  have h4 := platClosure_loops_le n w
  have h5 : (Braid.platClosure n w).numCrossings = w.length := rfl
  simp only [instanceCode, wordCode, List.length_append, unaryCode_length, List.cons_append,
    List.nil_append, List.sum_cons, List.length_cons, wordNumbers_length, List.sum_nil,
    List.length_nil]
  rw [h5] at h2 h3
  nlinarith

/-! ### Answers -/

/-- `101` in binary is five. -/
theorem natOfBits_value : natOfBits [true, false, true] = 5 := by decide

/-- Appending a digit doubles the number and adds the digit: the most significant digit comes
first. -/
theorem natOfBits_append (l : List Bool) (b : Bool) :
    natOfBits (l ++ [b]) = 2 * natOfBits l + b.toNat := by
  simp [natOfBits, Nat.ofDigits_cons]
  ring

/-- Leading zeros do not change the number. -/
theorem natOfBits_false_cons (l : List Bool) : natOfBits (false :: l) = natOfBits l := by
  simp [natOfBits, Nat.ofDigits_append]

/-- The sign bit `true` is a minus sign. -/
theorem intOfBits_value : intOfBits [true, true, false] = -2 := by decide

theorem intOfBits_value_pos : intOfBits [false, true, true] = 3 := by decide

theorem dyadicOfBits_exponent_value : exponent [true, true, false, true] = 2 := by decide

theorem dyadicOfBits_numRe_value : numRe [true, false, false, true, true, true] = 1 := by decide

theorem dyadicOfBits_numIm_value : numIm [true, false, false, true, true, true] = -1 := by decide

/-- The empty string writes zero. -/
theorem dyadicOfBits_nil : dyadicOfBits [] = 0 := by
  simp [dyadicOfBits, numRe, numIm, exponent, intOfBits]

/-- A string that writes `1 + i`. -/
theorem dyadicOfBits_one_add_I :
    dyadicOfBits [false, false, true, false, true] = 1 + Complex.I := by
  have h1 : numRe [false, false, true, false, true] = 1 := by decide
  have h2 : numIm [false, false, true, false, true] = 1 := by decide
  have h3 : exponent [false, false, true, false, true] = 0 := by decide
  simp [dyadicOfBits, h1, h2, h3]

/-- A string that writes `(1 - i) / 2`. -/
theorem dyadicOfBits_half :
    dyadicOfBits [true, false, false, true, true, true] = (1 - Complex.I) / 2 := by
  have h1 : numRe [true, false, false, true, true, true] = 1 := by decide
  have h2 : numIm [true, false, false, true, true, true] = -1 := by decide
  have h3 : exponent [true, false, false, true, true, true] = 1 := by decide
  simp [dyadicOfBits, h1, h2, h3]
  ring

/-- Of an odd number of bits after the exponent the first half is the shorter one: after the bit
`false` that ends the exponent the bits `011` are cut into `0` and `11`, which write `0` and
`-1`. -/
theorem dyadicOfBits_neg_I : dyadicOfBits [false, false, true, true] = -Complex.I := by
  have h1 : numRe [false, false, true, true] = 0 := by decide
  have h2 : numIm [false, false, true, true] = -1 := by decide
  have h3 : exponent [false, false, true, true] = 0 := by decide
  simp [dyadicOfBits, h1, h2, h3]

/-- A string whose numerators have several digits: two bits `true` for the denominator `4`, then
`+110` and `-011`, so that it writes `(6 - 3i) / 4`.  Read with the least significant digit first
the numerators would be `3` and `-6`. -/
theorem dyadicOfBits_six_sub_three_I :
    dyadicOfBits [true, true, false, false, true, true, false, true, false, true, true] =
      (6 - 3 * Complex.I) / 4 := by
  have h1 : numRe [true, true, false, false, true, true, false, true, false, true, true] = 6 := by
    decide
  have h2 : numIm [true, true, false, false, true, true, false, true, false, true, true] = -3 := by
    decide
  have h3 : exponent [true, true, false, false, true, true, false, true, false, true, true] =
      2 := by
    decide
  simp [dyadicOfBits, h1, h2, h3]
  ring

theorem exists_natOfBits (L n : ℕ) (h : n < 2 ^ L) :
    ∃ l : List Bool, l.length = L ∧ natOfBits l = n := by
  induction L generalizing n with
  | zero => exact ⟨[], rfl, by simp at h; subst h; rfl⟩
  | succ L ih =>
    obtain ⟨l, hl, hn⟩ := ih (n / 2) (by rw [pow_succ] at h; omega)
    refine ⟨l ++ [decide (n % 2 = 1)], by simp [hl], ?_⟩
    rw [natOfBits_append, hn]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [h2] <;> omega

theorem exists_intOfBits (L : ℕ) (a : ℤ) (h : a.natAbs < 2 ^ L) :
    ∃ l : List Bool, l.length = L + 1 ∧ intOfBits l = a := by
  obtain ⟨l, hl, hn⟩ := exists_natOfBits L a.natAbs h
  refine ⟨decide (a < 0) :: l, by simp [hl], ?_⟩
  by_cases ha : a < 0
  · simp only [intOfBits, ha, decide_true, if_true, hn]
    omega
  · simp only [intOfBits, ha, decide_false, hn]
    simp only [Bool.false_eq_true, if_false]
    omega

theorem dyadicOfBits_exponent_replicate (e : ℕ) (m : List Bool) :
    exponent (List.replicate e true ++ false :: m) = e := by
  simp [exponent]

/-- Numerators are written in binary: a number whose real and imaginary parts have numerators of
absolute value below `2 ^ L` over the denominator `2 ^ e` is written by a string of length
`e + 2 * L + 3`. -/
theorem exists_dyadicOfBits_eq_of_lt (a b : ℤ) (e L : ℕ) (ha : a.natAbs < 2 ^ L)
    (hb : b.natAbs < 2 ^ L) :
    ∃ y : List Bool, y.length = e + 2 * L + 3 ∧
      dyadicOfBits y = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e := by
  obtain ⟨la, hla, ha⟩ := exists_intOfBits L a ha
  obtain ⟨lb, hlb, hb⟩ := exists_intOfBits L b hb
  refine ⟨List.replicate e true ++ false :: (la ++ lb), ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, List.length_cons, hla, hlb]
    omega
  have hd : (List.replicate e true ++ false :: (la ++ lb)).drop (e + 1) = la ++ lb := by
    rw [List.drop_append]
    simp
  have hlen : (la ++ lb).length / 2 = la.length := by
    rw [List.length_append, hla, hlb]
    omega
  simp only [dyadicOfBits, numRe, numIm, dyadicOfBits_exponent_replicate, hd, hlen,
    List.take_left', List.drop_left', ha, hb]

/-- Every complex number whose real and imaginary parts are dyadic rationals is written by some
string. -/
theorem exists_dyadicOfBits_eq (a b : ℤ) (e : ℕ) :
    ∃ y : List Bool, dyadicOfBits y = ((a : ℂ) + (b : ℂ) * Complex.I) / 2 ^ e := by
  obtain ⟨y, -, hy⟩ := exists_dyadicOfBits_eq_of_lt a b e (a.natAbs + b.natAbs)
    (lt_of_le_of_lt (Nat.le_add_right _ _) Nat.lt_two_pow_self)
    (lt_of_le_of_lt (Nat.le_add_left _ _) Nat.lt_two_pow_self)
  exact ⟨y, hy⟩

/-- The numbers written by strings are dense: every disc contains one. -/
theorem exists_dyadicOfBits_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : List Bool, ‖dyadicOfBits y - z‖ < ε := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨y, hy⟩ := exists_dyadicOfBits_eq ⌊z.re * 2 ^ e⌋ ⌊z.im * 2 ^ e⌋ e
  refine ⟨y, ?_⟩
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hw : ((⌊z.re * 2 ^ e⌋ : ℂ) + (⌊z.im * 2 ^ e⌋ : ℂ) * Complex.I) / 2 ^ e =
      (((⌊z.re * 2 ^ e⌋ : ℝ) / 2 ^ e : ℝ) : ℂ) +
        (((⌊z.im * 2 ^ e⌋ : ℝ) / 2 ^ e : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hy, hw]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : |((⌊z.re * 2 ^ e⌋ : ℝ) / 2 ^ e) - z.re| ≤ (1 / 2) ^ e := by
    have h1 := Int.floor_le (z.re * 2 ^ e)
    have h3 := Int.lt_floor_add_one (z.re * 2 ^ e)
    rw [abs_le, one_div, inv_pow]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ h2]
      have : (-(2 ^ e)⁻¹ + z.re) * 2 ^ e = z.re * 2 ^ e - 1 := by field_simp; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ h2]
      have : ((2 ^ e)⁻¹ + z.re) * 2 ^ e = z.re * 2 ^ e + 1 := by field_simp; ring
      linarith
  have him : |((⌊z.im * 2 ^ e⌋ : ℝ) / 2 ^ e) - z.im| ≤ (1 / 2) ^ e := by
    have h1 := Int.floor_le (z.im * 2 ^ e)
    have h3 := Int.lt_floor_add_one (z.im * 2 ^ e)
    rw [abs_le, one_div, inv_pow]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ h2]
      have : (-(2 ^ e)⁻¹ + z.im) * 2 ^ e = z.im * 2 ^ e - 1 := by field_simp; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ h2]
      have : ((2 ^ e)⁻¹ + z.im) * 2 ^ e = z.im * 2 ^ e + 1 := by field_simp; ring
      linarith
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  linarith

/-- One third is written by no string: its denominator is not a power of two. -/
theorem dyadicOfBits_ne_third (y : List Bool) : dyadicOfBits y ≠ 1 / 3 := by
  intro h
  have hre := congrArg Complex.re h
  have h2 : ((2 : ℂ) ^ exponent y) = (((2 : ℝ) ^ exponent y : ℝ) : ℂ) := by push_cast; rfl
  simp only [dyadicOfBits, h2] at hre
  rw [Complex.div_ofReal_re] at hre
  have h3 : ((1 : ℂ) / 3).re = 1 / 3 := by norm_num
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, h3] at hre
  have hpos : (0 : ℝ) < 2 ^ exponent y := by positivity
  have h4 : (3 * numRe y : ℝ) = 2 ^ exponent y := by
    field_simp at hre
    linarith
  have h5 : (3 * numRe y : ℤ) = 2 ^ exponent y := by exact_mod_cast h4
  have h6 : (3 : ℤ) ∣ 2 ^ exponent y := ⟨numRe y, h5.symm⟩
  have h8 : (3 : ℕ) ∣ 2 ^ exponent y := by exact_mod_cast h6
  have h9 := Nat.prime_three.dvd_of_dvd_pow h8
  omega

end JonesApproximation
