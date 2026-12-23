/-
The monomials of the words with one letter in Kashiwara's grand loop.
-/
import Canon.Lemmas.Crystal.Loop.Consequences

/-!
# Pure powers

The monomial of the word `j, j, …, j` of length `c` in `V(λ)` is `f̃_j ^ c v_λ = θ_j^(c) v_λ`, and
the part of `L(λ)` of weight `λ - c α_j` is spanned by it.  On these monomials the operators `ẽ_i`
are explicit, so the statements **A** and **B** of the grand loop hold for them at every height,
without induction.

## Main results

* `LusztigFree.weight_eq_single_or`: a word is a pure power of a given letter, or another letter
  occurs in its weight.
* `mono_replicate`: `m_(j, …, j) = f̃_j ^ c v_λ`.
* `kashiwaraE_mono_replicate`: `ẽ_i m_(j, …, j)` is zero or the monomial of the word with one
  letter less.
* `latticePart_single_le_span`: the part of `L(λ)` of weight `λ - c α_j` is spanned by
  `m_(j, …, j)`.
* `raiseStable_single`, `raiseMonomial_replicate`: the statements **A** and **B** for the
  weights `λ - c α_j`.
-/

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*}

/-- The word `j, j, …, j` of length `c` has weight `c j`. -/
theorem weight_replicate (j : I) (c : ℕ) : weight (List.replicate c j) = Finsupp.single j c := by
  induction c with
  | zero => rw [List.replicate_zero, weight_nil, Finsupp.single_zero]
  | succ c ih => rw [List.replicate_succ, weight_cons, ih, ← Finsupp.single_add, add_comm]

/-- A word is a pure power of the letter `j₀`, or a letter different from `j₀` occurs in its
weight. -/
theorem weight_eq_single_or (w : List I) (j₀ : I) :
    weight w = Finsupp.single j₀ w.length ∨ ∃ j ∈ (weight w).support, j ≠ j₀ := by
  classical
  induction w with
  | nil => exact Or.inl (by rw [weight_nil, List.length_nil, Finsupp.single_zero])
  | cons a w ih =>
    rw [weight_cons]
    rcases ih with h | ⟨j, hj, hne⟩
    · by_cases ha : a = j₀
      · left
        rw [h, ha, ← Finsupp.single_add, List.length_cons, add_comm]
      · right
        refine ⟨a, ?_, ha⟩
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
    · right
      refine ⟨j, ?_, hne⟩
      rw [Finsupp.mem_support_iff] at hj ⊢
      rw [Finsupp.add_apply]
      omega

end LusztigFree

namespace IntegrableModule.RootForm

open scoped Pointwise

open Crystal (regularAtZero)

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The monomial of the word `j, j, …, j` of length `c` is `f̃_j ^ c v_λ`. -/
theorem mono_replicate (j : I) (c : ℕ) :
    mono C n (List.replicate c j) = (kashiwaraF C n j ^ c) (vector C n) := by
  induction c with
  | zero => rw [List.replicate_zero, mono_nil, pow_zero, Module.End.one_apply]
  | succ c ih => rw [List.replicate_succ, mono_cons, ih, pow_succ', Module.End.mul_apply]

/-- `ẽ_i` on the monomial of the word `j, j, …, j` of length `c`: it is zero, unless `i = j` and
`1 ≤ c ≤ n j`, where it is the monomial of the word of length `c - 1`. -/
theorem kashiwaraE_mono_replicate (i j : I) (c : ℕ) :
    kashiwaraE C n i (mono C n (List.replicate c j)) = 0 ∨
      i = j ∧ ∃ k : ℕ, c = k + 1 ∧
        kashiwaraE C n i (mono C n (List.replicate c j)) = mono C n (List.replicate k j) := by
  by_cases hij : i = j
  · subst hij
    cases c with
    | zero =>
      left
      rw [List.replicate_zero, mono_nil, kashiwaraE_vector]
    | succ k =>
      rcases Nat.lt_or_ge k (n i) with hk | hk
      · right
        refine ⟨rfl, k, rfl, ?_⟩
        rw [mono_replicate, mono_replicate, kashiwaraE_kashiwaraF_pow_vector C n i hk]
      · left
        rw [mono_replicate, kashiwaraF_pow_vector,
          dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_succ_of_le hk), map_zero]
  · left
    refine kashiwaraE_eq_zero_of_mem_weightSpace C n i (mono_mem_weightSpace C n _) ?_
    rw [LusztigFree.weight_replicate, Finsupp.single_eq_of_ne hij]

/-- The part of `L(λ)` of weight `λ - c α_j` is spanned by the monomial of the word `j, j, …, j`
of length `c`. -/
theorem latticePart_single_le_span (j : I) (c : ℕ) :
    latticePart C n (Finsupp.single j c) ≤
      Submodule.span regularAtZero {mono C n (List.replicate c j)} := by
  rw [latticePart_eq_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [LusztigFree.eq_replicate_of_weight_eq_single hw]
  exact Set.mem_singleton _

/-- Statement **A** of the grand loop for the weights `λ - c α_j`: the operators `ẽ_i` map
`L(λ)_(c α_j)` into `L(λ)`. -/
theorem raiseStable_single (i j : I) (c : ℕ) :
    ∀ x ∈ latticePart C n (Finsupp.single j c), kashiwaraE C n i x ∈ crystalLattice C n := by
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (latticePart_single_le_span C n j c hx)
  rw [Subalgebra.smul_def, map_smul, ← Subalgebra.smul_def]
  refine Submodule.smul_mem _ a ?_
  rcases kashiwaraE_mono_replicate C n i j c with h | ⟨-, k, -, h⟩
  · rw [h]
    exact zero_mem _
  · rw [h]
    exact mono_mem_crystalLattice C n _

/-- Statement **B** of the grand loop for the pure powers: `ẽ_i m_(j, …, j)` is zero or a
monomial. -/
theorem raiseMonomial_replicate (i j : I) (c : ℕ) :
    kashiwaraE C n i (mono C n (List.replicate c j)) ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨
      ∃ w' : List I, kashiwaraE C n i (mono C n (List.replicate c j)) - mono C n w' ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  rcases kashiwaraE_mono_replicate C n i j c with h | ⟨-, k, -, h⟩
  · left
    rw [h]
    exact zero_mem _
  · right
    refine ⟨List.replicate k j, ?_⟩
    rw [h, sub_self]
    exact zero_mem _

end IntegrableModule.RootForm

end QuantumGroup
