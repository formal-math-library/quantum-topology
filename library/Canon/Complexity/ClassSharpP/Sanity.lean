import Canon.Complexity.ClassSharpP
import Canon.Complexity.Counting.Sanity
import Canon.Computability.Counting.SharpP

/-!
# Tests for the class #P

`Complexity.classSharpP` is the set of the functions with the property `Complexity.SharpP`.
Members: the functions `0`, `2 ^ |x|`, `2 ^ |x| ^ 2`, the number of submasks of a word, the
number of factorisations of a number written in binary, and a function giving the number of
divisors. Non-members: the doubly exponential function; the class is a countable set of
functions, so it is not the set of all counting problems. Every member is bounded by an
exponential of a polynomial, and its values have binary numerals of polynomial length. The
problem of counting the words of the length of the input lies in this class and, as a function
problem that writes the numeral of the count, in the class `Computability.sharpP`.
-/

namespace Complexity

/-- Link with `Complexity.SharpP`: the class is the set of the functions with that property. -/
theorem mem_classSharpP_iff (f : List Bool → ℕ) : f ∈ classSharpP ↔ SharpP f :=
  ⟨fun ⟨p, R, h₁, h₂⟩ => ⟨R, p, h₁, h₂⟩, fun ⟨R, p, h₁, h₂⟩ => ⟨p, R, h₁, h₂⟩⟩

/-- Example: the number of all words of the length of the input, `x ↦ 2 ^ |x|`, is in the
class. -/
theorem two_pow_length_mem_classSharpP : (fun x : List Bool => 2 ^ x.length) ∈ classSharpP :=
  (mem_classSharpP_iff _).2 sharpP_two_pow_length

/-- Example: certificates may be polynomially longer than the input: `x ↦ 2 ^ |x| ^ 2` is in the
class. -/
theorem two_pow_length_sq_mem_classSharpP :
    (fun x : List Bool => 2 ^ x.length ^ 2) ∈ classSharpP :=
  (mem_classSharpP_iff _).2 sharpP_two_pow_length_sq

/-- Example: the zero function is in the class. -/
theorem zero_mem_classSharpP : (fun _ : List Bool => 0) ∈ classSharpP :=
  (mem_classSharpP_iff _).2 sharpP_zero

/-- Example with a verifier that reads both words: the number of submasks of a word, `2 ^ k` for
a word with `k` letters `true`, is in the class. -/
theorem two_pow_count_true_mem_classSharpP :
    (fun x : List Bool => 2 ^ x.count true) ∈ classSharpP :=
  (mem_classSharpP_iff _).2 sharpP_two_pow_count_true

/-- Example of a natural counting problem: the number of ways to write the number with binary
numeral `x`, highest digit first, as a product of two numbers below `2 ^ |x|`. -/
theorem card_factorisations_mem_classSharpP :
    (fun x : List Bool => Nat.card {p : ℕ × ℕ //
      p.1 < 2 ^ x.length ∧ p.2 < 2 ^ x.length ∧ Nat.bits (p.1 * p.2) = x.reverse}) ∈
        classSharpP :=
  (mem_classSharpP_iff _).2 sharpP_card_factorisations

/-- Example: some member of the class sends the binary numeral of every positive number, highest
digit first, to its number of divisors. -/
theorem exists_mem_classSharpP_card_divisors :
    ∃ g ∈ classSharpP, ∀ n : ℕ, 0 < n → g (Nat.bits n).reverse = n.divisors.card := by
  obtain ⟨g, hg, h⟩ := exists_sharpP_card_divisors
  exact ⟨g, (mem_classSharpP_iff g).2 hg, h⟩

/-- Property: a member of the class is at most exponential in a polynomial of the length of its
argument. -/
theorem exists_le_two_pow_of_mem_classSharpP {f : List Bool → ℕ} (hf : f ∈ classSharpP) :
    ∃ q : Polynomial ℕ, ∀ x, f x ≤ 2 ^ q.eval x.length :=
  SharpP.exists_le_two_pow ((mem_classSharpP_iff f).1 hf)

/-- Property: the values of a member of the class have binary numerals of polynomial length. -/
theorem exists_length_encodeNat_le_of_mem_classSharpP {f : List Bool → ℕ}
    (hf : f ∈ classSharpP) :
    ∃ b : Polynomial ℕ, ∀ x, (Computability.encodeNat (f x)).length ≤ b.eval x.length :=
  SharpP.exists_length_encodeNat_le ((mem_classSharpP_iff f).1 hf)

/-- Non-example: the doubly exponential function `x ↦ 2 ^ 2 ^ |x|` is not in the class. -/
theorem two_pow_two_pow_notMem_classSharpP :
    (fun x : List Bool => 2 ^ 2 ^ x.length) ∉ classSharpP := fun h =>
  not_sharpP_two_pow_two_pow ((mem_classSharpP_iff _).1 h)

/-- Property: the class is a countable set of functions. -/
theorem countable_classSharpP : classSharpP.Countable :=
  countable_setOf_sharpP.mono fun f hf => (mem_classSharpP_iff f).1 hf

/-- Property: the class is a proper part of the set of all counting problems. -/
theorem classSharpP_ne_univ : classSharpP ≠ Set.univ := fun h =>
  two_pow_two_pow_notMem_classSharpP (h ▸ Set.mem_univ _)

/-- The function problem that writes, on a word of length `n`, the letter `1` followed by `a n`
letters `0`: the binary numeral of `2 ^ a n`. -/
def powerNumeral (a : ℕ → ℕ) : Computability.ComputingProblem :=
  ⟨fun n => a n + 1, fun _ _ i => if i = 0 then 1 else 0⟩

/-- The function problem `powerNumeral a`, read as a counting problem, has the value `2 ^ a n`
on every word of length `n`. -/
theorem countValue_powerNumeral (a : ℕ → ℕ) {n : ℕ} (x : Fin n → Fin 2) :
    (powerNumeral a).countValue x = 2 ^ a n := by
  show Nat.ofDigits 2 (List.ofFn fun i : Fin (a n + 1) =>
    ((if i = 0 then 1 else 0 : Fin 2) : ℕ)).reverse = 2 ^ a n
  rw [List.ofFn_succ]
  simp [Fin.succ_ne_zero, List.ofFn_const, Nat.ofDigits_append, Nat.ofDigits_replicate_zero]

/-- The decision problem that accepts every word. -/
def acceptAll : Computability.ComputingProblem := ⟨fun _ => 1, fun _ _ _ => 1⟩

/-- The decision problem that accepts every word is computed in polynomial time. -/
theorem acceptAll_mem_classFP :
    acceptAll.eval ∈ classFP (id : List (Fin 2) → List (Fin 2)) id := by
  have h : acceptAll.eval = fun _ => [1] := by
    funext w
    simp [Computability.ComputingProblem.eval, acceptAll]
  rw [h]
  exact inFP_const id id Function.injective_id Function.injective_id [1]

/-- Link with the class `Computability.sharpP` of the counting problems that are given as
function problems writing a numeral: the problem of counting the binary words of the length of
the input lies in both classes. As a function problem it writes the numeral of `2 ^ n`, and lies
in `Computability.sharpP`; the number that it writes, as a function of the input word, lies in
`Complexity.classSharpP`. -/
theorem powerNumeral_mem_sharpP_and_classSharpP :
    powerNumeral (fun n => n) ∈ Computability.sharpP ∧
      (fun x : List Bool => (powerNumeral fun n => n).countValue fun i : Fin x.length =>
        if x.get i then (1 : Fin 2) else 0) ∈ classSharpP := by
  refine ⟨⟨⟨Polynomial.X + 1, fun n => by simp [powerNumeral]⟩, Polynomial.X, acceptAll,
    fun _ => rfl, acceptAll_mem_classFP, fun n x => ?_⟩, ?_⟩
  · rw [countValue_powerNumeral]
    simp [acceptAll]
  · have h : (fun x : List Bool => (powerNumeral fun n => n).countValue fun i : Fin x.length =>
        if x.get i then (1 : Fin 2) else 0) = fun x : List Bool => 2 ^ x.length :=
      funext fun x => countValue_powerNumeral _ _
    rw [h]
    exact two_pow_length_mem_classSharpP

end Complexity
