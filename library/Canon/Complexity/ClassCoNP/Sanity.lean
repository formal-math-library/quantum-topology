import Canon.Complexity.ClassCoNP
import Canon.Complexity.Decision.Sanity

/-!
# Tests for the class co-NP

The class `Complexity.classCoNP enc size` collects the decision problems whose negation is in
NP. The tests name problems in the class (primality, unsatisfiability), problems outside it, and
its first properties: it is the image of NP under complementation and not the complement of NP,
it contains P, it is countable, and it is closed under reductions.
-/

namespace Complexity.ClassCoNP

open Complexity.Decision

/-- A problem is in the class exactly when `Complexity.InCoNP` holds of it. -/
theorem mem_classCoNP_iff {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Y ∈ classCoNP enc size ↔ InCoNP enc size Y :=
  Iff.rfl

/-- A problem is in the class co-NP exactly when its negation, the problem with the
complementary set of positive instances, is in NP. -/
theorem mem_classCoNP_iff_compl {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Y ∈ classCoNP enc size ↔ InNP enc size Yᶜ :=
  Iff.rfl

/-- The negation of a problem is in the class co-NP exactly when the problem is in NP: negating
twice gives the problem back. -/
theorem compl_mem_classCoNP_iff {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Yᶜ ∈ classCoNP enc size ↔ InNP enc size Y :=
  inCoNP_compl

/-- The class co-NP is the image of the problems in NP under negation. -/
theorem classCoNP_eq_image_compl {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) :
    classCoNP enc size = compl '' {Y : Set α | InNP enc size Y} := by
  ext Y
  constructor
  · intro hY
    exact ⟨Yᶜ, hY, compl_compl Y⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact inCoNP_compl.2 hZ

/-- Example: for natural numbers at least two, written in binary, lowest digit first, and
measured by their number of digits, primality is in the class co-NP: two factors greater than
one certify that the answer is no. -/
theorem prime_mem_classCoNP :
    {n : {n : ℕ // 2 ≤ n} | Nat.Prime (n : ℕ)} ∈
      classCoNP (fun n : {n : ℕ // 2 ≤ n} => Nat.bits (n : ℕ))
        fun n => (Nat.bits (n : ℕ)).length :=
  inCoNP_prime

/-- Example: for formulas in conjunctive normal form, a formula being a list of clauses, each
listing for the variables `0, 1, 2, …` whether the variable occurs as itself (`some true`),
negated (`some false`) or not at all (`none`), written clause after clause with end marks `none`
and measured by the length of this word, the problem whether no assignment of truth values
makes every clause true is in the class co-NP: a satisfying assignment certifies the answer
no. -/
theorem unsat_mem_classCoNP :
    {φ : List (List (Option Bool)) |
        ¬ ∃ σ : ℕ → Bool, ∀ r ∈ φ, ∃ i : ℕ, r[i]? = some (some (σ i))} ∈
      classCoNP (fun φ : List (List (Option Bool)) => φ.flatMap fun r => r.map some ++ [none])
        fun φ => (φ.flatMap fun r => r.map some ++ [none]).length :=
  inCoNP_unsat

/-- Example: over a finite alphabet, with words as instances and their length as size, the
problem whether a word is not empty is in the class co-NP. -/
theorem ne_nil_mem_classCoNP (Γ : Type) [Fintype Γ] :
    {w : List Γ | w ≠ []} ∈ classCoNP (fun w : List Γ => w) List.length :=
  inCoNP_ne_nil

/-- Example: over a finite alphabet, with words as instances and their length as size, the
problem whose answer is always no is in the class co-NP. It is also in NP: the class co-NP is
not the complement of NP. -/
theorem empty_mem_classCoNP (Γ : Type) [Fintype Γ] :
    (∅ : Set (List Γ)) ∈ classCoNP (fun w : List Γ => w) List.length ∧
      InNP (fun w : List Γ => w) List.length (∅ : Set (List Γ)) :=
  ⟨inCoNP_empty, inNP_empty⟩

/-- Example: over a finite alphabet, with words as instances and their length as size, the
problem whose answer is always yes is in the class co-NP, and also in NP. -/
theorem univ_mem_classCoNP (Γ : Type) [Fintype Γ] :
    (Set.univ : Set (List Γ)) ∈ classCoNP (fun w : List Γ => w) List.length ∧
      InNP (fun w : List Γ => w) List.length (Set.univ : Set (List Γ)) :=
  ⟨inCoNP_univ, inNP_univ⟩

/-- Example with a code that is not injective: let an instance be a binary word together with a
bit, coded by the word alone and measured by its length. The problem whether the word is not
empty is in the class co-NP. Two instances with the same code are allowed; they then have the
same answer, as `mem_iff_mem_of_mem_classCoNP` shows. -/
theorem ne_nil_fst_mem_classCoNP :
    {a : List Bool × Bool | a.1 ≠ []} ∈
      classCoNP (fun a : List Bool × Bool => a.1) fun a => a.1.length := by
  have h := inNP_comap (inNP_nil (Γ := Bool)) (Prod.fst : List Bool × Bool → List Bool)
  have e : ({a : List Bool × Bool | a.1 ≠ []})ᶜ = Prod.fst ⁻¹' {w : List Bool | w = []} := by
    ext a
    simp
  rw [mem_classCoNP_iff_compl, e]
  exact h

/-- Non-example: a size that grows exponentially with the length of the word is not admitted:
for binary words measured by `2 ^ length`, the class co-NP is empty. -/
theorem classCoNP_two_pow_length :
    classCoNP (fun w : List Bool => w) (fun w => 2 ^ w.length) = ∅ :=
  Set.eq_empty_of_forall_notMem fun Y hY => (not_inCoNP_of_size Y).1 hY

/-- Non-example: a size that forgets the length of the word is not admitted: for binary words
all of size `0`, the class co-NP is empty. -/
theorem classCoNP_const_zero :
    classCoNP (fun w : List Bool => w) (fun _ => 0) = ∅ :=
  Set.eq_empty_of_forall_notMem fun Y hY => (not_inCoNP_of_size Y).2 hY

/-- The answer of a problem in the class co-NP is a function of the code. -/
theorem mem_iff_mem_of_mem_classCoNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : Y ∈ classCoNP enc size) (a b : α) (hab : enc a = enc b) : a ∈ Y ↔ b ∈ Y :=
  not_iff_not.1 (inNP_same_code hY hab)

/-- Non-example: let an instance be a binary word together with a number, coded by the word
alone and measured by the number. The problem whether the word is at most as long as the number
is not in the class co-NP: its answer is not a function of the code. -/
theorem length_le_size_notMem_classCoNP :
    {a : List Bool × ℕ | a.1.length ≤ a.2} ∉
      classCoNP (fun a : List Bool × ℕ => a.1) fun a => a.2 := by
  intro h
  have h1 := (mem_iff_mem_of_mem_classCoNP _ _ _ h ([true], 0) ([true], 1) rfl).2 (by simp)
  simp at h1

/-- Non-example: some problem on binary words is in the class co-NP for no size at all. -/
theorem exists_notMem_classCoNP :
    ∃ Y : Set (List Bool), ∀ size : List Bool → ℕ, Y ∉ classCoNP (fun w => w) size := by
  obtain ⟨Y, hY⟩ := exists_not_inNP
  exact ⟨Y, fun size => (hY size).2.2⟩

/-- The class co-NP is countable, whatever the instances, codes and sizes. -/
theorem countable_classCoNP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) :
    (classCoNP enc size).Countable :=
  (countable_inCoNP enc).mono fun Y hY => show ∃ size, InCoNP enc size Y from ⟨size, hY⟩

/-- Property: the class co-NP contains every problem in P. -/
theorem mem_classCoNP_of_inP {α Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : InP enc size Y) : Y ∈ classCoNP enc size :=
  inCoNP_of_inP hY

/-- Property: a problem of the class co-NP restricts to a problem of the class co-NP on any
family of instances. -/
theorem preimage_mem_classCoNP {α β Γ : Type} (enc : α → List Γ) (size : α → ℕ) (Y : Set α)
    (hY : Y ∈ classCoNP enc size) (f : β → α) :
    f ⁻¹' Y ∈ classCoNP (fun b => enc (f b)) fun b => size (f b) :=
  inNP_comap (Y := Yᶜ) hY f

/-- Property: the class co-NP is closed under polynomial-time reductions. If a function `f` in
FP maps the instances of one problem to those of a problem in the class co-NP over the same
alphabet, positive instances exactly to positive ones, then the first problem is in its class
co-NP. -/
theorem mem_classCoNP_of_reduction {α β Γ : Type} (enc : α → List Γ) (size : α → ℕ)
    (enc' : β → List Γ) (size' : β → ℕ) (Y : Set α) (Z : Set β) (f : α → β)
    (hs : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (enc a).length)
    (hl : ∃ q : Polynomial ℕ, ∀ a, (enc a).length ≤ q.eval (size a))
    (hf : InFP enc enc' f) (hYZ : ∀ a, a ∈ Y ↔ f a ∈ Z) (hZ : Z ∈ classCoNP enc' size') :
    Y ∈ classCoNP enc size :=
  inCoNP_of_reduction hs hl hf hYZ hZ

/-- Property of the source: if a problem to which every problem in NP reduces in polynomial time
(an NP-hard problem, such as an NP-complete one) is in the class co-NP, then over its alphabet
the class co-NP consists exactly of the problems in NP. -/
theorem mem_classCoNP_iff_inNP_of_hard {α β Γ : Type} (enc' : β → List Γ) (size' : β → ℕ)
    (Z : Set β)
    (hhard : ∀ (α : Type) (enc : α → List Γ) (Y : Set α),
      InNP enc (fun a => (enc a).length) Y → ∃ f : α → β, InFP enc enc' f ∧ ∀ a, a ∈ Y ↔ f a ∈ Z)
    (hZ : Z ∈ classCoNP enc' size') (enc : α → List Γ) (size : α → ℕ) (Y : Set α) :
    Y ∈ classCoNP enc size ↔ InNP enc size Y :=
  (inNP_iff_inCoNP_of_hard hhard hZ).symm

end Complexity.ClassCoNP
