/-
The induction hypothesis of Kashiwara's grand loop for the integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.Loop.Polarization
import Canon.Lemmas.Crystal.Loop.LocalRing
import Mathlib.Data.Finsupp.Weight

/-!
# The induction hypothesis of the grand loop

Kashiwara proves the existence of the crystal bases of all the modules `V(λ)` by one induction on
the height `l` of the weights `λ - ξ`.  This file states the induction hypothesis.

* `QuantumGroup.IntegrableModule.RootForm.mono C n w`: the monomial `f̃_{w₁} ⋯ f̃_{w_r} v_λ` of a word `w`.
* `QuantumGroup.IntegrableModule.RootForm.LoopInv C l`: the statements `A`, `B`, `N`, `O` up to height
  `l`, for all `λ` at once.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I)

/-- The monomial `f̃_{w₁} ⋯ f̃_{w_r} v_λ` of a word `w = [w₁, …, w_r]`. -/
noncomputable def mono (n : I → ℕ) (w : List I) : IntegrableModule.RootForm C n :=
  (w.map (kashiwaraF C n)).prod (vector C n)

@[simp]
theorem mono_nil (n : I → ℕ) : mono C n [] = vector C n := by
  rw [mono, List.map_nil, List.prod_nil, Module.End.one_apply]

@[simp]
theorem mono_cons (n : I → ℕ) (i : I) (w : List I) :
    mono C n (i :: w) = kashiwaraF C n i (mono C n w) := by
  rw [mono, List.map_cons, List.prod_cons, Module.End.mul_apply, mono]

theorem mono_mem_crystalLattice (n : I → ℕ) (w : List I) : mono C n w ∈ crystalLattice C n :=
  monomial_mem_crystalLattice C n w

theorem mono_mem_weightSpace (n : I → ℕ) (w : List I) :
    mono C n w ∈ weightSpace C n (LusztigFree.weight w) :=
  monomial_mem_weightSpace C n w

/-- The height of the weight of a word is its length. -/
theorem degree_weight (w : List I) : (LusztigFree.weight w).degree = w.length := by
  induction w with
  | nil => rw [LusztigFree.weight_nil, map_zero, List.length_nil]
  | cons i w ih =>
    rw [LusztigFree.weight_cons, map_add, ih, Finsupp.degree_single, List.length_cons,
      add_comm]

/-- The induction hypothesis of the grand loop at height `l`, for all the modules `V(λ)` at
once.  With `L = L(λ)`, `L_ξ` its part of weight `λ - ξ`, and `m_w` the monomial of a word `w`:

* `stable` (`A`): `ẽ_i L_ξ ⊆ L` for `|ξ| ≤ l`;
* `raise_mono` (`B`): for `|w| ≤ l`, `ẽ_i m_w` is congruent modulo `q L` to `0` or to a monomial;
* `lower_raise` (`N`): for `|w| ≤ l`, if `ẽ_i m_w ∉ q L` then `f̃_i ẽ_i m_w ≡ m_w` modulo `q L`;
* `form_mem` (`O`, first half): the polarization maps `L_ξ × L_ξ` into `A₀` for `|ξ| ≤ l`;
* `form_mono` (`O`, second half): for two words `w`, `w'` of the same weight and of length at
  most `l` whose monomials are not in `q L`, the value at `q = 0` of `(m_w, m_w')` is `1` if
  `m_w ≡ m_w'` modulo `q L` and `0` otherwise. -/
structure LoopInv (l : ℕ) : Prop where
  stable : ∀ (n : I → ℕ) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ (i : I), ∀ x ∈ crystalLattice C n,
    x ∈ weightSpace C n ξ → kashiwaraE C n i x ∈ crystalLattice C n
  raise_mono : ∀ (n : I → ℕ) (w : List I), w.length ≤ l → ∀ i : I,
    kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨
      ∃ w' : List I, kashiwaraE C n i (mono C n w) - mono C n w' ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  lower_raise : ∀ (n : I → ℕ) (w : List I), w.length ≤ l → ∀ i : I,
    kashiwaraE C n i (mono C n w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      kashiwaraF C n i (kashiwaraE C n i (mono C n w)) - mono C n w ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  form_mem : ∀ (n : I → ℕ) (ξ : I →₀ ℕ), ξ.degree ≤ l → ∀ x ∈ crystalLattice C n,
    x ∈ weightSpace C n ξ → ∀ y ∈ crystalLattice C n, y ∈ weightSpace C n ξ →
      polarization C n x y ∈ Crystal.regularAtZero
  form_mono : ∀ (n : I → ℕ) (w w' : List I), w.length ≤ l →
    LusztigFree.weight w = LusztigFree.weight w' →
    mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
    (mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      Crystal.evalZero (polarization C n (mono C n w) (mono C n w')) = 1) ∧
    (mono C n w - mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      Crystal.evalZero (polarization C n (mono C n w) (mono C n w')) = 0)

variable {C}

end IntegrableModule.RootForm

end QuantumGroup
