import Canon.Complexity.ClassP
import Canon.Complexity.Decision.Sanity

/-!
# Tests for the class P

The class `Complexity.classP Γ` is compared with the predicate `Complexity.InP` on decision
problems and with Mathlib's polynomial-time computability. The regular languages are examples,
a language outside the class is found by counting, and the class is closed under complements
and under preimages by functions computable in polynomial time.
-/

namespace Complexity.ClassP

open Complexity.Decision

/-- A language is in the class P exactly when the decision problem with the words as instances,
each written as itself and measured by its length, is in P in the sense of `Complexity.InP`. -/
theorem mem_classP_iff_inP (Γ : Type) [Finite Γ] (L : Language Γ) :
    L ∈ classP Γ ↔ InP (fun w : List Γ => w) List.length L := by
  classical
  constructor
  · rintro ⟨M, p, h⟩
    refine ⟨⟨Polynomial.X, fun w => by simp⟩, fun w => decide (w ∈ L),
      fun w => decide_eq_true_iff, M, p, fun w => ?_⟩
    by_cases hw : w ∈ L
    · simpa [hw] using (h w).1 hw
    · simpa [hw] using (h w).2 hw
  · rintro ⟨-, f, hf, M, p, h⟩
    refine ⟨M, p, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
    · have h1 := h w
      rwa [(hf w).2 hw] at h1
    · have h1 := h w
      have hfw : f w = false := by
        cases hfw : f w
        · rfl
        · exact absurd ((hf w).1 hfw) hw
      rwa [hfw] at h1

/-- Mathlib's notion is given back: a language is in the class P exactly when its characteristic
function, with values written as one-letter words, is computable in polynomial time in the
sense of `Turing.TM2ComputableInPolyTime`. -/
theorem mem_classP_iff_computableInPolyTime (Γ : Type) [Finite Γ] (L : Language Γ)
    [DecidablePred (· ∈ L)] :
    L ∈ classP Γ ↔ Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Γ => w)
      (fun b : Bool => [b]) fun w => decide (w ∈ L)) :=
  (mem_classP_iff_inP Γ L).trans (inP_length_iff (fun w : List Γ => w) L)

/-- The machine accepts exactly the words of the language: a language is in the class P exactly
when one machine and one polynomial `p` are such that a word `w` lies in the language if and
only if the machine halts on it with the output `true` within `p (length w)` steps, and lies
outside if and only if the machine halts on it with the output `false` within that time. -/
theorem mem_classP_iff_exactly (Γ : Type) [Finite Γ] (L : Language Γ) :
    L ∈ classP Γ ↔ ∃ (M : Turing.TM2ComputableAux Γ Bool) (p : Polynomial ℕ), ∀ w : List Γ,
      (w ∈ L ↔ OutputsWithin M w [true] (p.eval w.length)) ∧
        (w ∉ L ↔ OutputsWithin M w [false] (p.eval w.length)) := by
  have key : ∀ (M : Turing.TM2ComputableAux Γ Bool) (w : List Γ) (t t' : ℕ),
      OutputsWithin M w [true] t → OutputsWithin M w [false] t' → False := by
    rintro M w t t' ⟨h⟩ ⟨h'⟩
    have e := Turing.FinTM2.outputsInTime_output_unique h h'
    simp at e
  constructor
  · rintro ⟨M, p, h⟩
    refine ⟨M, p, fun w => ⟨⟨(h w).1, fun ht => ?_⟩, ⟨(h w).2, fun hf hw => ?_⟩⟩⟩
    · by_contra hw
      exact key M w _ _ ht ((h w).2 hw)
    · exact key M w _ _ ((h w).1 hw) hf
  · rintro ⟨M, p, h⟩
    exact ⟨M, p, fun w => ⟨(h w).1.1, (h w).2.1⟩⟩

/-- Examples: every regular language over a finite alphabet is in the class P. A finite
automaton accepting it is a machine that answers after one step for each letter and one
more. -/
theorem accepts_mem_classP (Γ : Type) [Fintype Γ] (Q : Type) [Fintype Q] (D : DFA Γ Q) :
    D.accepts ∈ classP Γ :=
  (mem_classP_iff_inP Γ D.accepts).2 (inP_accepts D)

/-- Example: the binary words with an even number of letters form a language in the class P. -/
theorem even_length_mem_classP : {w : List Bool | Even w.length} ∈ classP Bool :=
  (mem_classP_iff_inP Bool _).2 inP_even_length

/-- Example: the language of all words over a finite alphabet is in the class P. -/
theorem top_mem_classP (Γ : Type) [Fintype Γ] : (⊤ : Language Γ) ∈ classP Γ :=
  (mem_classP_iff_inP Γ ⊤).2 inP_univ

/-- Example: the empty language over a finite alphabet is in the class P. -/
theorem zero_mem_classP (Γ : Type) [Fintype Γ] : (0 : Language Γ) ∈ classP Γ :=
  (mem_classP_iff_inP Γ 0).2 inP_empty

/-- Non-example: some language of binary words is not in the class P. There are uncountably many
languages, and a machine recognises only one. -/
theorem exists_notMem_classP : ∃ L : Language Bool, L ∉ classP Bool := by
  obtain ⟨Y, hY⟩ := exists_not_inNP
  exact ⟨Y, fun h => (hY List.length).1 ((mem_classP_iff_inP Bool Y).1 h)⟩

/-- The class P over a finite alphabet is countable. -/
theorem countable_classP (Γ : Type) [Finite Γ] : (classP Γ).Countable :=
  (countable_inNP (fun w : List Γ => w)).mono fun L hL =>
    show ∃ size, InNP (fun w : List Γ => w) size L from
      ⟨List.length, inNP_of_inP ((mem_classP_iff_inP Γ L).1 hL)⟩

/-- The class P of binary words is a proper part of all languages. -/
theorem classP_ne_univ : classP Bool ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := exists_notMem_classP
  exact hL (h ▸ Set.mem_univ L)

/-- Property: the class P is closed under complements: the same machine, with its two answers
exchanged, recognises the complementary language. -/
theorem compl_mem_classP (Γ : Type) [Finite Γ] (L : Language Γ) (hL : L ∈ classP Γ) :
    Lᶜ ∈ classP Γ :=
  (mem_classP_iff_inP Γ Lᶜ).2 (inP_compl ((mem_classP_iff_inP Γ L).1 hL))

/-- Property: a language of the class P is in NP and in co-NP, as a decision problem on words
measured by their length. -/
theorem inNP_and_inCoNP_of_mem_classP (Γ : Type) [Finite Γ] (L : Language Γ)
    (hL : L ∈ classP Γ) :
    InNP (fun w : List Γ => w) List.length L ∧ InCoNP (fun w : List Γ => w) List.length L :=
  ⟨inNP_of_inP ((mem_classP_iff_inP Γ L).1 hL), inCoNP_of_inP ((mem_classP_iff_inP Γ L).1 hL)⟩

/-- Property: the class P is closed under polynomial-time reductions. If a function `f` from
words over `Γ` to words over `Γ'` is computable in polynomial time, in the sense of
`Complexity.InFP`, the words of a language of the class P over `Γ'` have as preimage a language
of the class P over `Γ`. -/
theorem preimage_mem_classP (Γ Γ' : Type) [Finite Γ] [Finite Γ'] (f : List Γ → List Γ')
    (hf : InFP (fun w : List Γ => w) (fun w : List Γ' => w) f) (L : Language Γ')
    (hL : L ∈ classP Γ') : {w : List Γ | f w ∈ L} ∈ classP Γ :=
  (mem_classP_iff_inP Γ _).2 (inP_of_reduction ⟨Polynomial.X, fun w => by simp⟩
    ⟨Polynomial.X, fun w => by simp⟩ hf (fun _ => Iff.rfl) ((mem_classP_iff_inP Γ' L).1 hL))

end Complexity.ClassP
