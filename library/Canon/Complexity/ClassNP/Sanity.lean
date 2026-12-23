import Canon.Complexity.ClassNP
import Canon.Complexity.Decision.Sanity

/-!
# Tests for the class NP

The class `Complexity.classNP enc size` collects the decision problems with `Complexity.InNP`, so
the examples, non-examples and properties of that predicate are read here as statements about
the class: which problems it contains, that it is a proper and countable part of all problems,
how it depends on the size and on the code, and that it is closed under reductions.
-/

namespace Complexity.ClassNP

open Complexity.Decision

/-- A problem is in the class exactly when `Complexity.InNP` holds of it. -/
theorem mem_classNP_iff {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Y ∈ classNP enc size ↔ InNP enc size Y :=
  Iff.rfl

/-- The two properties, one after the other. A problem is in the class exactly when the size and
the length of the code bound each other by polynomials and one machine `A` and one polynomial
`p` have two properties. First, the answer on `x` is yes exactly when `A`, started on `x`
followed by some certificate, at some time halts with the output `true`. Secondly, started on
`x` followed by any certificate, `A` has halted after at most `p (size x)` steps. No time is
named in the first property: the second one supplies it. -/
theorem mem_classNP_iff_exists_verifier {α Γ : Type} (enc : α → List Γ) (size : α → ℕ)
    (Y : Set α) :
    Y ∈ classNP enc size ↔
      (∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length) ∧
      (∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a)) ∧
      ∃ (A : Turing.TM2ComputableAux (Γ ⊕ Bool) Bool) (p : Polynomial ℕ),
        (∀ x, x ∈ Y ↔
          ∃ (c : List Bool) (t : ℕ), OutputsWithin A (withCertificate (enc x) c) [true] t) ∧
        ∀ (x : α) (c : List Bool), HaltsWithin A (withCertificate (enc x) c) (p.eval (size x)) := by
  constructor
  · rintro ⟨h1, h2, A, p, hA⟩
    refine ⟨h1, h2, A, p, fun x => ⟨fun hx => ?_, ?_⟩, fun x c => (hA x).1 c⟩
    · obtain ⟨c, hc⟩ := (hA x).2.1 hx
      exact ⟨c, _, hc⟩
    · rintro ⟨c, t, hc⟩
      exact (hA x).2.2 ⟨c, outputsWithin_of_haltsWithin ((hA x).1 c) hc⟩
  · rintro ⟨h1, h2, A, p, hA, hhalt⟩
    refine ⟨h1, h2, A, p, fun x => ⟨hhalt x, fun hx => ?_, ?_⟩⟩
    · obtain ⟨c, t, hc⟩ := (hA x).1 hx
      exact ⟨c, outputsWithin_of_haltsWithin (hhalt x c) hc⟩
    · rintro ⟨c, hc⟩
      exact (hA x).2 ⟨c, _, hc⟩

/-- Example of the source: for natural numbers written in binary, lowest digit first, and
measured by their number of digits, the problem whether a number is a product of two numbers
greater than one is in the class NP; two factors are a certificate. -/
theorem composite_mem_classNP :
    {n : ℕ | ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b} ∈
      classNP Nat.bits fun n => (Nat.bits n).length :=
  inNP_composite

/-- Example: satisfiability of formulas in conjunctive normal form, a formula being a list of
clauses, each listing for the variables `0, 1, 2, …` whether the variable occurs as itself
(`some true`), negated (`some false`) or not at all (`none`), written clause after clause with
end marks `none` and measured by the length of this word, is in the class NP. -/
theorem sat_mem_classNP :
    {φ : List (List (Option Bool)) |
        ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))} ∈
      classNP (fun φ : List (List (Option Bool)) => φ.flatMap fun r => r.map some ++ [none])
        fun φ => (φ.flatMap fun r => r.map some ++ [none]).length :=
  inNP_sat

/-- Example: over a finite alphabet, with words as instances and their length as size, the
problem whose answer is always yes is in the class NP. -/
theorem univ_mem_classNP (Γ : Type) [Fintype Γ] :
    Set.univ ∈ classNP (fun w : List Γ => w) List.length :=
  inNP_univ

/-- Example: over a finite alphabet, with words as instances and their length as size, the
problem whose answer is always no is in the class NP. -/
theorem empty_mem_classNP (Γ : Type) [Fintype Γ] :
    (∅ : Set (List Γ)) ∈ classNP (fun w : List Γ => w) List.length :=
  inNP_empty

/-- Example with another size: the number of binary digits of a natural number is often taken
to be `⌊log₂ n⌋ + 1`, which differs from the length of the code `Nat.bits n` at `n = 0`. With
this size, too, the problem whether a number is a product of two numbers greater than one is in
the class NP: the size only has to be polynomially equivalent to the length of the code. -/
theorem composite_mem_classNP_log :
    {n : ℕ | ∃ a b, 2 ≤ a ∧ 2 ≤ b ∧ n = a * b} ∈ classNP Nat.bits fun n => Nat.log 2 n + 1 := by
  have hlog : ∀ n : ℕ, Nat.log 2 n ≤ n.size := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.lt_size.2 (Nat.pow_log_le_self 2 hn.ne')).le
  refine inNP_of_size_equiv inNP_composite ⟨Polynomial.X + 1, fun n => ?_⟩
    ⟨Polynomial.X, fun n => ?_⟩
  · simpa [Nat.size_eq_bits_len] using hlog n
  · simpa [Nat.size_eq_bits_len] using
      Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)

/-- Example with a code that is not injective: let an instance be a binary word together with a
bit, coded by the word alone and measured by its length. The problem whether the word is empty
is in the class NP. Two instances with the same code are allowed; they then have the same
answer, as `mem_iff_mem_of_mem_classNP` shows. -/
theorem nil_fst_mem_classNP :
    {a : List Bool × Bool | a.1 = []} ∈
      classNP (fun a : List Bool × Bool => a.1) fun a => a.1.length :=
  inNP_comap inNP_nil Prod.fst

/-- Non-example: a size that grows exponentially with the length of the word is not admitted:
for binary words measured by `2 ^ length`, the class NP is empty. -/
theorem classNP_two_pow_length :
    classNP (fun w : List Bool => w) (fun w => 2 ^ w.length) = ∅ :=
  Set.eq_empty_of_forall_notMem fun Y hY => (not_inNP_of_size Y).1 hY

/-- Non-example: a size that forgets the length of the word is not admitted: for binary words
all of size `0`, the class NP is empty. -/
theorem classNP_const_zero :
    classNP (fun w : List Bool => w) (fun _ => 0) = ∅ :=
  Set.eq_empty_of_forall_notMem fun Y hY => (not_inNP_of_size Y).2 hY

/-- Non-example: let an instance be a binary word together with a number, coded by the word
alone and measured by the number. The problem whether the word is at most as long as the number
is not in the class NP: its answer is not a function of the code. -/
theorem length_le_size_notMem_classNP :
    {a : List Bool × ℕ | a.1.length ≤ a.2} ∉
      classNP (fun a : List Bool × ℕ => a.1) fun a => a.2 :=
  not_inNP_length_le_size

/-- Non-example: some problem on binary words is in the class NP for no size at all. -/
theorem exists_notMem_classNP :
    ∃ Y : Set (List Bool), ∀ size : List Bool → ℕ, Y ∉ classNP (fun w => w) size := by
  obtain ⟨Y, hY⟩ := exists_not_inNP
  exact ⟨Y, fun size => (hY size).2.1⟩

/-- The class NP of binary words measured by their length is a proper part of all problems. -/
theorem classNP_ne_univ : classNP (fun w : List Bool => w) List.length ≠ Set.univ := by
  intro h
  obtain ⟨Y, hY⟩ := exists_notMem_classNP
  exact hY List.length (h ▸ Set.mem_univ Y)

/-- The class NP is countable, whatever the instances, codes and sizes. -/
theorem countable_classNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) :
    (classNP enc size).Countable :=
  (countable_inNP enc).mono fun Y hY => show ∃ size, InNP enc size Y from ⟨size, hY⟩

/-- Over an infinite alphabet the class NP is empty: a machine has finitely many letters. -/
theorem classNP_eq_empty_of_infinite {α Γ : Type} [Infinite Γ] (enc : α → List Γ)
    (size : α → ℕ) : classNP enc size = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hY => not_finite_iff_infinite.2 ‹_› (inNP_finite hY)

/-- The answer of a problem in the class NP is a function of the code. -/
theorem mem_iff_mem_of_mem_classNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : Y ∈ classNP enc size) (a b : α) (hab : enc a = enc b) : a ∈ Y ↔ b ∈ Y :=
  inNP_same_code hY hab

/-- Property: the class NP contains every problem in P. -/
theorem mem_classNP_of_inP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : InP enc size Y) : Y ∈ classNP enc size :=
  inNP_of_inP hY

/-- Property: the class NP depends on the size only up to polynomials. If two sizes are both
polynomially equivalent to the length of the code, they give the same class. -/
theorem classNP_eq_of_size {α Γ : Type} (enc : α → List Γ) (size size' : α → ℕ)
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hl : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hs' : ∃ q : Polynomial ℕ, ∀ a, size' a ≤ q.eval (enc a).length)
    (hl' : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size' a)) :
    classNP enc size = classNP enc size' :=
  Set.ext fun _ => ⟨fun h => inNP_of_size_equiv h hs' hl', fun h => inNP_of_size_equiv h hs hl⟩

/-- Property: a problem of the class NP restricts to a problem of the class NP on any family of
instances, such as the knot diagrams among the link diagrams. -/
theorem preimage_mem_classNP {α β Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : Y ∈ classNP enc size) (f : β → α) :
    f ⁻¹' Y ∈ classNP (fun b => enc (f b)) fun b => size (f b) :=
  inNP_comap hY f

/-- Property: the class NP is closed under polynomial-time reductions. If a function `f` in FP
maps the instances of one problem to those of a problem in the class NP over the same alphabet,
positive instances exactly to positive ones, then the first problem is in its class NP. -/
theorem mem_classNP_of_reduction {α β Γ : Type} (enc : α → List Γ) (size : α → ℕ)
    (enc' : β → List Γ) (size' : β → ℕ) (Y : Set α) (Z : Set β) (f : α → β)
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hl : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hf : InFP enc enc' f) (hYZ : ∀ a, a ∈ Y ↔ f a ∈ Z) (hZ : Z ∈ classNP enc' size') :
    Y ∈ classNP enc size :=
  inNP_of_reduction hs hl hf hYZ hZ

/-- Property of the source: a problem of the class NP is solved by exhaustive search. For an
instance of size `n` there is a list of fewer than `2 ^ (q n + 1)` certificates, depending on
`n` alone, among which an accepted one is found exactly when the answer is yes, and each trial
takes the verifier at most `p n` steps. -/
theorem exhaustive_search_of_mem_classNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ)
    (Y : Set α) (hY : Y ∈ classNP enc size) :
    ∃ (V : Turing.TM2ComputableAux (Γ ⊕ Bool) Bool) (p q : Polynomial ℕ)
      (search : ℕ → List (List Bool)),
      (∀ n, (search n).length < 2 ^ (q.eval n + 1)) ∧ ∀ a : α,
        (∀ c : List Bool, HaltsWithin V (withCertificate (enc a) c) (p.eval (size a))) ∧
        (a ∈ Y ↔ ∃ c ∈ search (size a),
          OutputsWithin V (withCertificate (enc a) c) [true] (p.eval (size a))) :=
  inNP_exhaustive_search hY

/-- The problems whose complement is in the class NP are those in co-NP. -/
theorem compl_mem_classNP_iff {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Yᶜ ∈ classNP enc size ↔ InCoNP enc size Y :=
  Iff.rfl

end Complexity.ClassNP
