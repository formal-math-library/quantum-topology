/-
The state sum of the figure-eight knot as a double sum.
-/
import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.QuantumInvariant.ThreeSlots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The state sum of the figure-eight knot

The figure-eight knot is the closure of the braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands.  In the
state sum of `ColoredJones.normalized` for this word the first strand is open and carries the
label `0`; a state is then given by the labels `a₁`, `a₂` of the two closed strands, the labels
between the crossings are forced, and only the states with `a₁ ≤ a₂` contribute.  So the
polynomial of every colour `N` is a double sum of products of four entries of the braiding
operators.

## Main results

* `YangBaxter.letterMatrix_three_zero`, `YangBaxter.letterMatrix_three_one`: the matrices of
  the letters of a word on three strands.
* `ColoredJones.braidMatrix_figureEight_apply`: the diagonal entries of the operator of the word
  at the labellings with `0` on the first strand.
* `ColoredJones.normalized_figureEight_eq_doubleSum`: the double sum.
-/

open LaurentPolynomial

namespace YangBaxter

variable {k : Type*} [Semiring k] {N : ℕ}

/-- The matrix of a letter `σ₀` or `σ₀⁻¹` on three strands: it acts on the first two tensor
factors and leaves the label of the third strand alone. -/
theorem letterMatrix_three_zero (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (s : Bool)
    (b a : Fin 3 → Fin N) :
    letterMatrix R R' 3 (0, s) b a =
      if b 2 = a 2 then (bif s then R else R') (b 0, b 1) (a 0, a 1) else 0 := by
  have h : (∀ j : Fin 3, j.val ≠ ((0 : Fin (3 - 1)) : ℕ) → j.val ≠ ((0 : Fin (3 - 1)) : ℕ) + 1 →
      b j = a j) ↔ b 2 = a 2 := by
    constructor
    · intro h
      exact h 2 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact absurd rfl h0
      · exact absurd rfl h1
      · exact h
  rw [letterMatrix]
  simp only [h]
  rfl

/-- The matrix of a letter `σ₁` or `σ₁⁻¹` on three strands: it acts on the last two tensor
factors and leaves the label of the first strand alone. -/
theorem letterMatrix_three_one (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (s : Bool)
    (b a : Fin 3 → Fin N) :
    letterMatrix R R' 3 (1, s) b a =
      if b 0 = a 0 then (bif s then R else R') (b 1, b 2) (a 1, a 2) else 0 := by
  have h : (∀ j : Fin 3, j.val ≠ ((1 : Fin (3 - 1)) : ℕ) → j.val ≠ ((1 : Fin (3 - 1)) : ℕ) + 1 →
      b j = a j) ↔ b 0 = a 0 := by
    constructor
    · intro h
      exact h 0 (by decide) (by decide)
    · intro h j h0 h1
      fin_cases j
      · exact h
      · exact absurd rfl h0
      · exact absurd rfl h1
  rw [letterMatrix]
  simp only [h]
  rfl

end YangBaxter

namespace ColoredJones

/-- The diagonal entries of the operator of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` at the labellings with
the label `0` on the first strand: the intermediate states are forced. -/
theorem braidMatrix_figureEight_apply (N : ℕ) (a : Fin 3 → Fin N) (h0 : (a 0).val = 0) :
    braidMatrix N 3 [(0, true), (1, false), (0, true), (1, false)] a a =
      if (a 1).val ≤ (a 2).val then
        fPlus N N (a 1) 0 0 * (fMinus N N 0 (a 2) (a 2) * (fPlus N N 0 (a 1) 0 *
          fMinus N N (a 1) (a 2) ((a 2).val - (a 1).val)))
      else 0 := by
  have hw : braidMatrix N 3 [(0, true), (1, false), (0, true), (1, false)] =
      YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (0, true) *
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, false) *
          (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (0, true) *
            YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, false))) := by
    simp [braidMatrix, YangBaxter.wordMatrix]
  -- the entries of the braiding operators, with the labels as natural numbers
  have rPlus_apply : ∀ c d a b : Fin N, rPlus N (c, d) (a, b) =
      if b.val ≤ c.val ∧ c.val + d.val = a.val + b.val then fPlus N N a b (c.val - b.val)
      else 0 := fun _ _ _ _ => rfl
  have rMinus_apply : ∀ c d a b : Fin N, rMinus N (c, d) (a, b) =
      if c.val ≤ b.val ∧ c.val + d.val = a.val + b.val then fMinus N N a b (b.val - c.val)
      else 0 := fun _ _ _ _ => rfl
  -- the state `(a₁, 0, a₂)` after the first and after the second letter
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : Fin 3 → Fin N, s 0 = a 1 ∧ s 1 = a 0 ∧ s 2 = a 2 :=
    ⟨![a 1, a 0, a 2], rfl, rfl, rfl⟩
  rw [hw, Matrix.mul_apply, Finset.sum_eq_single s]
  rotate_left
  · intro b _ hb
    rw [YangBaxter.letterMatrix_three_zero]
    simp only [cond_true, rPlus_apply]
    by_cases h2 : a 2 = b 2
    swap
    · rw [if_neg h2, zero_mul]
    by_cases h1 : (b 1).val ≤ (a 0).val ∧ (a 0).val + (a 1).val = (b 0).val + (b 1).val
    swap
    · rw [if_pos h2, if_neg h1, zero_mul]
    exfalso
    apply hb
    funext j
    fin_cases j
    · exact (Fin.ext (by omega) : b 0 = a 1).trans hs0.symm
    · exact (Fin.ext (by omega) : b 1 = a 0).trans hs1.symm
    · exact h2.symm.trans hs2.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  rotate_left
  · intro c _ hc
    rw [YangBaxter.letterMatrix_three_one]
    simp only [cond_false, rMinus_apply, hs0, hs1, hs2]
    by_cases h1 : a 1 = c 0
    swap
    · rw [if_neg h1, zero_mul]
    by_cases h2 : (a 0).val ≤ (c 2).val ∧ (a 0).val + (a 2).val = (c 1).val + (c 2).val
    swap
    · rw [if_pos h1, if_neg h2, zero_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro d _
    rw [YangBaxter.letterMatrix_three_zero, YangBaxter.letterMatrix_three_one]
    simp only [cond_false, cond_true, rMinus_apply, rPlus_apply]
    by_cases h3 : c 2 = d 2
    swap
    · rw [if_neg h3, zero_mul]
    by_cases h4 : (d 1).val ≤ (c 0).val ∧ (c 0).val + (c 1).val = (d 0).val + (d 1).val
    swap
    · rw [if_pos h3, if_neg h4, zero_mul]
    by_cases h5 : d 0 = a 0
    swap
    · rw [if_neg h5, mul_zero]
    exfalso
    apply hc
    have h1' : (a 1).val = (c 0).val := congrArg Fin.val h1
    have h5' : (d 0).val = (a 0).val := congrArg Fin.val h5
    funext j
    fin_cases j
    · exact h1.symm.trans hs0.symm
    · exact (Fin.ext (by omega) : c 1 = a 0).trans hs1.symm
    · exact (Fin.ext (by omega) : c 2 = a 2).trans hs2.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  rotate_left
  · intro d _ hd
    rw [YangBaxter.letterMatrix_three_zero, YangBaxter.letterMatrix_three_one]
    simp only [cond_false, cond_true, rMinus_apply, rPlus_apply, hs0, hs1, hs2]
    by_cases h3 : a 2 = d 2
    swap
    · rw [if_neg h3, zero_mul]
    by_cases h4 : (d 1).val ≤ (a 1).val ∧ (a 1).val + (a 0).val = (d 0).val + (d 1).val
    swap
    · rw [if_pos h3, if_neg h4, zero_mul]
    by_cases h5 : d 0 = a 0
    swap
    · rw [if_neg h5, mul_zero]
    exfalso
    apply hd
    have h5' : (d 0).val = (a 0).val := congrArg Fin.val h5
    funext j
    fin_cases j
    · exact h5
    · exact (Fin.ext (by omega) : d 1 = a 1)
    · exact h3.symm
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [YangBaxter.letterMatrix_three_zero, YangBaxter.letterMatrix_three_one,
    YangBaxter.letterMatrix_three_zero, YangBaxter.letterMatrix_three_one]
  simp only [cond_false, cond_true, rMinus_apply, rPlus_apply, hs0, hs1, hs2]
  simp only [h0, if_true, le_refl, Nat.zero_le, and_true, and_self, Nat.sub_self, Nat.sub_zero,
    zero_add, add_zero]
  by_cases h : (a 1).val ≤ (a 2).val
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_zero, mul_zero, mul_zero]

/-- **The state sum of the figure-eight knot**, the closure of the word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on
three strands, for every colour `N`: with the label `0` on the open strand a state is given by
the labels `a₁ ≤ a₂` of the two closed strands, and it contributes the product of the four
entries of the braiding operators at the crossings with the entry of `K⁻¹` on the closed
strands. -/
theorem normalized_figureEight_eq_doubleSum (N : ℕ) :
    normalized N 3 [(0, true), (1, false), (0, true), (1, false)] =
      ∑ a₂ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (a₂ + 1),
        fPlus N N 0 a₁ 0 * fMinus N N 0 a₂ a₂ * fPlus N N a₁ 0 0 *
          fMinus N N a₁ a₂ (a₂ - a₁) *
            T (-(2 * (((N : ℤ) - 1) * 2 - 2 * ((a₁ : ℤ) + a₂)))) := by
  have he : wordExponent ([(0, true), (1, false), (0, true), (1, false)] :
      List (Fin (3 - 1) × Bool)) = 0 := rfl
  rw [normalized_eq_brokenTrace N three_ne_zero, brokenTrace, he, mul_zero, T_zero, one_mul]
  let G : Fin N → Fin N → Fin N → LaurentPolynomial ℤ := fun x y z =>
    if x.val = 0 ∧ y.val ≤ z.val then
      fPlus N N 0 y 0 * fMinus N N 0 z z * fPlus N N y 0 0 * fMinus N N y z (z.val - y.val) *
        T (-(2 * (((N : ℤ) - 1) * 2 - 2 * (((y : ℕ) : ℤ) + (z : ℕ)))))
    else 0
  have hG : ∀ x y z : Fin N, G x y z = if x.val = 0 ∧ y.val ≤ z.val then
      fPlus N N 0 y 0 * fMinus N N 0 z z * fPlus N N y 0 0 * fMinus N N y z (z.val - y.val) *
        T (-(2 * (((N : ℤ) - 1) * 2 - 2 * (((y : ℕ) : ℤ) + (z : ℕ))))) else 0 := fun _ _ _ => rfl
  trans ∑ a : Fin 3 → Fin N, G (a 0) (a 1) (a 2)
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hc : (∀ j : Fin 3, j.val = 0 → (a j).val = 0) ↔ (a 0).val = 0 := by
      constructor
      · intro h
        exact h 0 rfl
      · intro h j hj
        have hj0 : j = 0 := Fin.ext hj
        rw [hj0]
        exact h
    rw [hG]
    by_cases h0 : (a 0).val = 0
    · rw [if_pos (hc.mpr h0), braidMatrix_figureEight_apply N a h0]
      by_cases h12 : (a 1).val ≤ (a 2).val
      · simp only [if_pos h12, if_pos (⟨h0, h12⟩ : (a 0).val = 0 ∧ (a 1).val ≤ (a 2).val)]
        have hexp : -(2 * (((N : ℤ) - 1) * (((3 : ℕ) : ℤ) - 1) -
            2 * ∑ j, (((a j : Fin N) : ℕ) : ℤ))) =
            -(2 * (((N : ℤ) - 1) * 2 - 2 * ((((a 1 : Fin N) : ℕ) : ℤ) + ((a 2 : Fin N) : ℕ)))) := by
          rw [Fin.sum_univ_three, h0]
          push_cast
          ring
        rw [hexp]
        ring
      · simp only [if_neg h12, zero_mul,
          if_neg (fun h : (a 0).val = 0 ∧ (a 1).val ≤ (a 2).val => h12 h.2)]
    · simp only [if_neg (fun h => h0 (hc.mp h)),
        if_neg (fun h : (a 0).val = 0 ∧ (a 1).val ≤ (a 2).val => h0 h.1)]
  rw [QuantumInvariant.sum_fin_three_arrow]
  change ∑ x, ∑ y, ∑ z, G x y z = _
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  -- the label of the open strand is `0`
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)
    (fun x _ hx => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => by
      rw [hG, if_neg]
      intro h
      exact hx (Fin.ext h.1))
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range (fun a₂ => ∑ a₁ ∈ Finset.range (a₂ + 1),
        fPlus N N 0 a₁ 0 * fMinus N N 0 a₂ a₂ * fPlus N N a₁ 0 0 *
          fMinus N N a₁ a₂ (a₂ - a₁) *
            T (-(2 * (((N : ℤ) - 1) * 2 - 2 * ((a₁ : ℤ) + a₂))))) N]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : ∀ f : ℕ → LaurentPolynomial ℤ,
      ∑ a₁ ∈ Finset.range N, (if a₁ ≤ z.val then f a₁ else 0) =
        ∑ a₁ ∈ Finset.range (z.val + 1), f a₁ := by
    intro f
    rw [← Finset.sum_filter]
    congr 1
    ext a₁
    simp only [Finset.mem_filter, Finset.mem_range]
    have := z.isLt
    omega
  rw [← h1, ← Fin.sum_univ_eq_sum_range (fun a₁ => if a₁ ≤ z.val then
      fPlus N N 0 a₁ 0 * fMinus N N 0 z z * fPlus N N a₁ 0 0 * fMinus N N a₁ z (z.val - a₁) *
        T (-(2 * (((N : ℤ) - 1) * 2 - 2 * ((a₁ : ℤ) + (z : ℕ))))) else 0) N]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hG]
  simp only [true_and]

end ColoredJones
