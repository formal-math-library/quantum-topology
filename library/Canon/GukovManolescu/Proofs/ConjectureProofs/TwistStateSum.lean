/-
The coloured Jones polynomials of a three-braid of the knot `5₂` as a double sum.
-/
import Canon.Lemmas.ColoredJones.FigureEightSum
import Canon.Lemmas.ColoredJones.Mirror

/-!
# The state sum of a braid of the knot `5₂`

For the word `σ₀ σ₁³ σ₀ σ₁⁻¹` on three strands, whose closure is a knot `5₂`, the state sum of the
normalised coloured Jones polynomial has one state for every pair of labels `a ≤ b`.

* `ConjectureProofs.GukovManolescu.normalized_twistWord_eq_doubleSum`: the double sum, in
  `Q = T⁴`.
-/

open LaurentPolynomial MelvinMorton ColoredJones

namespace ConjectureProofs.GukovManolescu

/-- The word `σ₀ σ₁³ σ₀ σ₁⁻¹`. -/
def twistWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, true), (1, true), (1, true), (0, true), (1, false)]

/-- The diagonal entries of the operator of the word at the labellings with `0` on the first
strand: all intermediate states are forced. -/
theorem braidMatrix_twistWord_apply (N : ℕ) (a : Fin 3 → Fin N) (h0 : (a 0).val = 0) :
    braidMatrix N 3 twistWord a a =
      if (a 1).val ≤ (a 2).val then
        fPlus N N (a 1) 0 0 * (fPlus N N (a 2) 0 0 * (fPlus N N (a 2) 0 (a 2) *
          (fPlus N N 0 (a 2) 0 * (fPlus N N 0 (a 1) 0 *
            fMinus N N (a 1) (a 2) ((a 2).val - (a 1).val)))))
      else 0 := by
  have hw : braidMatrix N 3 twistWord =
      YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (0, true) *
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, true) *
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, true) *
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, true) *
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (0, true) *
            YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, false))))) := by
    simp [braidMatrix, YangBaxter.wordMatrix, twistWord]
  have rPlus_apply : ∀ c d a b : Fin N, rPlus N (c, d) (a, b) =
      if b.val ≤ c.val ∧ c.val + d.val = a.val + b.val then fPlus N N a b (c.val - b.val)
      else 0 := fun _ _ _ _ => rfl
  have rMinus_apply : ∀ c d a b : Fin N, rMinus N (c, d) (a, b) =
      if c.val ≤ b.val ∧ c.val + d.val = a.val + b.val then fMinus N N a b (b.val - c.val)
      else 0 := fun _ _ _ _ => rfl
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : Fin 3 → Fin N, s 0 = a 1 ∧ s 1 = a 0 ∧ s 2 = a 2 :=
    ⟨![a 1, a 0, a 2], rfl, rfl, rfl⟩
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : Fin 3 → Fin N, t 0 = a 1 ∧ t 1 = a 2 ∧ t 2 = a 0 :=
    ⟨![a 1, a 2, a 0], rfl, rfl, rfl⟩
  set L₀ := YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (0, true) with hL₀
  set L₁ := YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, true) with hL₁
  set L₂ := YangBaxter.letterMatrix (rPlus N) (rMinus N) 3 (1, false) with hL₂
  -- the entries of the three letters
  have e₀ : ∀ c d : Fin 3 → Fin N, L₀ c d = if (c 2).val = (d 2).val then
      (if (d 1).val ≤ (c 0).val ∧ (c 0).val + (c 1).val = (d 0).val + (d 1).val
        then fPlus N N (d 0) (d 1) ((c 0).val - (d 1).val) else 0) else 0 := by
    intro c d
    rw [hL₀, YangBaxter.letterMatrix_three_zero]
    simp [rPlus_apply, Fin.ext_iff]
  have e₁ : ∀ c d : Fin 3 → Fin N, L₁ c d = if (c 0).val = (d 0).val then
      (if (d 2).val ≤ (c 1).val ∧ (c 1).val + (c 2).val = (d 1).val + (d 2).val
        then fPlus N N (d 1) (d 2) ((c 1).val - (d 2).val) else 0) else 0 := by
    intro c d
    rw [hL₁, YangBaxter.letterMatrix_three_one]
    simp [rPlus_apply, Fin.ext_iff]
  have e₂ : ∀ c d : Fin 3 → Fin N, L₂ c d = if (c 0).val = (d 0).val then
      (if (c 1).val ≤ (d 2).val ∧ (c 1).val + (c 2).val = (d 1).val + (d 2).val
        then fMinus N N (d 1) (d 2) ((d 2).val - (c 1).val) else 0) else 0 := by
    intro c d
    rw [hL₂, YangBaxter.letterMatrix_three_one]
    simp [rMinus_apply, Fin.ext_iff]
  have hs0' : (s 0).val = (a 1).val := congrArg Fin.val hs0
  have hs1' : (s 1).val = 0 := by rw [hs1, h0]
  have hs2' : (s 2).val = (a 2).val := congrArg Fin.val hs2
  have ht0' : (t 0).val = (a 1).val := congrArg Fin.val ht0
  have ht1' : (t 1).val = (a 2).val := congrArg Fin.val ht1
  have ht2' : (t 2).val = 0 := by rw [ht2, h0]
  have ext3 : ∀ c d : Fin 3 → Fin N, (c 0).val = (d 0).val → (c 1).val = (d 1).val →
      (c 2).val = (d 2).val → c = d := by
    intro c d u v w
    funext j
    fin_cases j
    · exact Fin.ext u
    · exact Fin.ext v
    · exact Fin.ext w
  -- the last two letters
  have h56 : ∀ y : Fin 3 → Fin N, (y 0).val = (a 1).val → (L₀ * L₂) y a =
      if y = s then L₀ s a * L₂ a a else 0 := by
    intro y hy
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    rotate_left
    · intro x _ hx
      rw [e₀, e₂]
      split_ifs <;> try simp only [zero_mul, mul_zero]
      exfalso
      exact hx (ext3 x a (by omega) (by omega) (by omega))
    · intro h
      exact absurd (Finset.mem_univ _) h
    split_ifs with hys
    · rw [hys]
    · rw [e₀]
      split_ifs <;> try simp only [zero_mul]
      exfalso
      exact hys (ext3 y s (by omega) (by omega) (by omega))
  -- the three middle letters, in front of them the first one
  rw [hw, Matrix.mul_apply, Finset.sum_eq_single s]
  rotate_left
  · intro x _ hx
    rw [e₀]
    by_cases h : (a 2).val = (x 2).val ∧ (x 1).val ≤ (a 0).val ∧
        (a 0).val + (a 1).val = (x 0).val + (x 1).val
    · exact absurd (ext3 x s (by omega) (by omega) (by omega)) hx
    · split_ifs <;> try simp only [zero_mul]
      exfalso
      exact h ⟨by assumption, by omega, by omega⟩
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  rotate_left
  · intro x _ hx
    rw [e₁]
    split_ifs <;> try simp only [zero_mul]
    exfalso
    exact hx (ext3 x t (by omega) (by omega) (by omega))
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single t]
  rotate_left
  · intro x _ hx
    rw [e₁]
    split_ifs <;> try simp only [zero_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro y _
    rw [e₁]
    split_ifs <;> try simp only [zero_mul]
    rw [h56 y (by omega)]
    split_ifs with hys
    · exfalso
      subst hys
      exact hx (ext3 x t (by omega) (by omega) (by omega))
    · rw [mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  rotate_left
  · intro y _ hy
    rw [e₁]
    split_ifs <;> try simp only [zero_mul]
    rw [h56 y (by omega), if_neg hy, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [h56 s hs0', if_pos rfl]
  simp only [e₀, e₁, e₂, hs0', hs1', hs2', ht0', ht1', ht2', h0, le_refl, Nat.zero_le, and_self,
    and_true, if_true, Nat.sub_self, Nat.sub_zero, zero_add, add_zero]
  by_cases h : (a 1).val ≤ (a 2).val
  · simp only [if_pos h]
  · simp only [if_neg h, mul_zero]

/-- The state sum of the word as a double sum over the labels of the two closed strands. -/
theorem normalized_twistWord_eq_sum_f (N : ℕ) :
    normalized N 3 twistWord =
      ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range (b + 1),
        T (((N : ℤ) ^ 2 - 1) * 4) * (fPlus N N a 0 0 * (fPlus N N b 0 0 * (fPlus N N b 0 b *
          (fPlus N N 0 b 0 * (fPlus N N 0 a 0 * fMinus N N a b (b - a)))))) *
          T (-(2 * (((N : ℤ) - 1) * 2 - 2 * ((a : ℤ) + b)))) := by
  have he : wordExponent twistWord = 4 := rfl
  rw [normalized_eq_brokenTrace N three_ne_zero, brokenTrace, he, Finset.mul_sum,
    QuantumInvariant.sum_fin_three_arrow]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
  rotate_left
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
    rw [if_neg, mul_zero]
    intro h
    exact hx (Fin.ext (by simpa using h 0 rfl))
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_comm]
  set F : ℕ → ℕ → LaurentPolynomial ℤ := fun a b =>
    T (((N : ℤ) ^ 2 - 1) * 4) * (fPlus N N a 0 0 * (fPlus N N b 0 0 * (fPlus N N b 0 b *
      (fPlus N N 0 b 0 * (fPlus N N 0 a 0 * fMinus N N a b (b - a)))))) *
      T (-(2 * (((N : ℤ) - 1) * 2 - 2 * ((a : ℤ) + b)))) with hF
  trans ∑ z : Fin N, ∑ y : Fin N, if (y : ℕ) ≤ z then F y z else 0
  · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [if_pos, braidMatrix_twistWord_apply]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_zero, Fin.sum_univ_three, hF]
      split_ifs
      · rw [show (((3 : ℕ) : ℤ) - 1) = 2 by norm_num]
        simp only [Nat.cast_zero, zero_add, mul_assoc]
      · simp
    · simp
    · intro j hj
      rw [Fin.ext (hj.trans rfl) (b := (0 : Fin 3))]
      simp
  rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (b + 1), F a b) N]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ (z : ℕ) then F a z else 0) N,
    ← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A summand at the labels `a ≤ b` in Gaussian binomial coefficients and products at
`Q = T⁴`. -/
theorem twistTerm_eq (a c e : ℕ) :
    T ((((a + c + e + 1 : ℕ) : ℤ) ^ 2 - 1) * 4) *
        (fPlus (a + c + e + 1) (a + c + e + 1) a 0 0 *
        (fPlus (a + c + e + 1) (a + c + e + 1) (a + c) 0 0 *
        (fPlus (a + c + e + 1) (a + c + e + 1) (a + c) 0 (a + c) *
        (fPlus (a + c + e + 1) (a + c + e + 1) 0 (a + c) 0 *
        (fPlus (a + c + e + 1) (a + c + e + 1) 0 a 0 *
          fMinus (a + c + e + 1) (a + c + e + 1) a (a + c) c))))) *
          T (-(2 * ((((a + c + e + 1 : ℕ) : ℤ) - 1) * 2 - 2 * ((a : ℤ) + ((a + c : ℕ) : ℤ))))) =
      (-1) ^ c * (T 4 : LaurentPolynomial ℤ) ^
          ((a + c + e) * (1 + a) + a + (a + 1).choose 2 + (a + c + 1).choose 2) *
        gaussBinom (T 4 : LaurentPolynomial ℤ) (a + c) c *
        gammaProd (T 4 : LaurentPolynomial ℤ) (a + c) e *
        gammaProd (T 4 : LaurentPolynomial ℤ) c e := by
  have hb1 : braceFactorial (((a + c + e : ℕ) : ℤ)) (a + c) =
      (-1) ^ (a + c) * T (-(2 * ((a + c : ℕ) : ℤ) * ((e : ℤ) + (a + c : ℕ)) -
        ((a + c : ℕ) : ℤ) * (((a + c : ℕ) : ℤ) - 1))) *
        gammaProd (T 4 : LaurentPolynomial ℤ) (a + c) e := by
    rw [← braceFactorial_add_natCast]
    congr 1
    push_cast
    ring
  have hb2 : braceFactorial (((a + c + e : ℕ) : ℤ) - a) c =
      (-1) ^ c * T (-(2 * (c : ℤ) * ((e : ℤ) + c) - (c : ℤ) * ((c : ℤ) - 1))) *
        gammaProd (T 4 : LaurentPolynomial ℤ) c e := by
    rw [← braceFactorial_add_natCast]
    congr 1
    push_cast
    ring
  have hf : ∀ n b : ℕ, fPlus (n + 1) (n + 1) b 0 b =
      (-1) ^ b * T (-(((n : ℤ) - 2 * b) * n + b * ((b : ℤ) - 1))) *
        braceFactorial (n : ℤ) b := by
    intro n b
    simp [fPlus, QuantumGroup.qBinomial_self]
  rw [fPlus_apply_zero, fPlus_apply_zero, fPlus_apply_zero, fPlus_apply_zero, hf, fMinus_add_self,
    qBinomial_eq_gaussBinom, hb1, hb2, T_pow]
  have hsign : (-1 : LaurentPolynomial ℤ) ^ (a + c) * (-1) ^ (a + c) * (-1) ^ c = (-1) ^ c := by
    rw [← mul_pow]
    simp
  have collect : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : ℤ) (G Γ1 Γ2 : LaurentPolynomial ℤ),
      T p0 * (T p1 * (T p2 * ((-1) ^ (a + c) * T p3 * ((-1) ^ (a + c) * T p4 * Γ1) *
        (T p5 * (T p6 * (T p7 * (T p8 * G) * ((-1) ^ c * T p9 * Γ2))))))) * T p10 =
      (-1) ^ c * T (p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10) * G * Γ1 * Γ2 := by
    intros
    conv_rhs => rw [← hsign]
    simp only [T_add]
    ring
  rw [collect]
  have h1 := cast_choose_two_mul_two (a + 1)
  have h2 := cast_choose_two_mul_two (a + c + 1)
  congr 3
  congr 1
  congr 1
  push_cast at h1 h2 ⊢
  linear_combination (-2 : ℤ) * h1 + (-2 : ℤ) * h2

/-- **The coloured Jones polynomials of a three-braid of `5₂`**, for the colour `n + 1`. -/
theorem normalized_twistWord_eq_doubleSum (n : ℕ) :
    normalized (n + 1) 3 twistWord =
      ∑ b ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (b + 1),
        (-1) ^ (b - a) * (T 4 : LaurentPolynomial ℤ) ^
            (n * (1 + a) + a + (a + 1).choose 2 + (b + 1).choose 2) *
          gaussBinom (T 4 : LaurentPolynomial ℤ) b (b - a) *
          gammaProd (T 4 : LaurentPolynomial ℤ) b (n - b) *
          gammaProd (T 4 : LaurentPolynomial ℤ) (b - a) (n - b) := by
  rw [normalized_twistWord_eq_sum_f]
  refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by have := Finset.mem_range.mp ha; omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = a + c + e :=
    ⟨n - (a + c), by have := Finset.mem_range.mp hb; omega⟩
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, twistTerm_eq]

end ConjectureProofs.GukovManolescu
