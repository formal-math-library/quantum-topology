/-
Two operators on matrices given by nested commutators with weighted dual pairs of matrix units.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic

/-!
# The bubble and the bridge

Nested commutators with dual pairs of matrix units, summed with weights, act on an off-diagonal
matrix unit as scalars. The bubble has one pair and two terms; the bridge has two pairs joined by
a commutator, and besides the products of the sums of the weights it has one correction term
without summation.

## Main results

* `FiniteTypeBound.sum_bubble`: the scalar of the bubble.
* `FiniteTypeBound.sum_bridge`: the scalar of the bridge.
-/

noncomputable section

namespace FiniteTypeBound

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The commutator of two matrix units. -/
theorem single_lie_single (a b c d : ι) :
    ⁅Matrix.single a b (1 : R), Matrix.single c d (1 : R)⁆
      = (if b = c then Matrix.single a d 1 else 0) - (if d = a then Matrix.single c b 1 else 0) := by
  rw [Ring.lie_def]
  congr 1
  · by_cases h : b = c
    · simp [h]
    · simp [h, Matrix.single_mul_single_of_ne]
  · by_cases h : d = a
    · simp [h]
    · simp [h, Matrix.single_mul_single_of_ne]

omit [DecidableEq ι] in
/-- The commutator is additive on the left, for differences. -/
theorem bracket_sub_left (A B C : Matrix ι ι R) : ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

omit [DecidableEq ι] in
/-- The commutator is additive on the right, for differences. -/
theorem bracket_sub_right (A B C : Matrix ι ι R) : ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

/-- The commutator of a matrix present under a condition, on the left. -/
theorem bracket_ite_left (P : Prop) [Decidable P] (A C : Matrix ι ι R) :
    ⁅if P then A else 0, C⁆ = if P then ⁅A, C⁆ else 0 := by
  split_ifs <;> simp [Ring.lie_def]

/-- The commutator of a matrix present under a condition, on the right. -/
theorem bracket_ite_right (P : Prop) [Decidable P] (A C : Matrix ι ι R) :
    ⁅A, if P then C else 0⁆ = if P then ⁅A, C⁆ else 0 := by
  split_ifs <;> simp [Ring.lie_def]

/-- One weighted dual pair: the bubble. -/
theorem sum_bubble {a b : ι} (hab : a ≠ b) (f : ι × ι → R) :
    ∑ c, f c • ⁅⁅Matrix.single a b (1 : R), Matrix.single c.1 c.2 (1 : R)⁆,
        Matrix.single c.2 c.1 (1 : R)⁆
      = ((∑ q, f (b, q)) + ∑ p, f (p, a)) • Matrix.single a b (1 : R) := by
  simp only [single_lie_single, bracket_sub_left, bracket_ite_left,
    Fintype.sum_prod_type, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, add_smul,
    Finset.sum_smul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mem_univ, if_true, if_neg hab.symm, sub_zero]
  abel

/-- The sum over the second pair of the bridge. -/
theorem sum_bridge_inner (X : Matrix ι ι R) (g : ι × ι → R) (p q : ι) :
    ∑ d, g d • ⁅⁅X, ⁅Matrix.single q p (1 : R), Matrix.single d.1 d.2 (1 : R)⁆⁆,
        Matrix.single d.2 d.1 (1 : R)⁆
      = (∑ l, g (p, l) • ⁅⁅X, Matrix.single q l (1 : R)⁆, Matrix.single l p (1 : R)⁆)
        - ∑ k, g (k, q) • ⁅⁅X, Matrix.single k p (1 : R)⁆, Matrix.single q k (1 : R)⁆ := by
  simp only [single_lie_single, bracket_sub_left, bracket_sub_right,
    bracket_ite_left, bracket_ite_right, Fintype.sum_prod_type,
    smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true]

/-- The first branch of the bridge. -/
theorem sum_bridge_left {a b : ι} (hab : a ≠ b) (g : ι × ι → R) (hg : ∀ p, g (p, p) = 0) (q : ι) :
    (∑ l, g (b, l) • ⁅⁅Matrix.single a q (1 : R), Matrix.single q l (1 : R)⁆,
        Matrix.single l b (1 : R)⁆)
      - ∑ k, g (k, q) • ⁅⁅Matrix.single a q (1 : R), Matrix.single k b (1 : R)⁆,
        Matrix.single q k (1 : R)⁆
      = ((∑ l, g (b, l)) - g (b, a) * (if q = a then 1 else 0)
          + g (b, a) * (if q = b then 1 else 0)) • Matrix.single a b (1 : R) := by
  have h₁ : ∀ l, ⁅⁅Matrix.single a q (1 : R), Matrix.single q l (1 : R)⁆,
      Matrix.single l b (1 : R)⁆ = Matrix.single a b 1
        - (if l = a then ((if q = a then (1 : R) else 0) - if q = b then 1 else 0) •
            Matrix.single a b (1 : R) else 0) := fun l => by
    rw [single_lie_single, if_pos rfl, bracket_sub_left, bracket_ite_left, single_lie_single,
      if_pos rfl, if_neg hab.symm, sub_zero]
    by_cases hl : l = a
    · subst hl
      by_cases hqa : q = l
      · subst hqa
        simp [single_lie_single, hab, hab.symm]
      · by_cases hqb : q = b
        · subst hqb
          simp [single_lie_single, hab.symm]
        · simp [single_lie_single, hqa, hqb, Ne.symm hqb]
    · simp [hl]
  have h₂ : ∀ k, g (k, q) • ⁅⁅Matrix.single a q (1 : R), Matrix.single k b (1 : R)⁆,
      Matrix.single q k (1 : R)⁆ = 0 := fun k => by
    rw [single_lie_single, if_neg hab.symm, sub_zero, bracket_ite_left]
    by_cases hk : q = k
    · subst hk
      rw [hg, zero_smul]
    · rw [if_neg hk, smul_zero]
  simp only [h₁, h₂, Finset.sum_const_zero, sub_zero, smul_sub, Finset.sum_sub_distrib, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, ← Finset.sum_smul]
  module

/-- The second branch of the bridge. -/
theorem sum_bridge_right {a b : ι} (hab : a ≠ b) (g : ι × ι → R) (hg : ∀ p, g (p, p) = 0) (p : ι) :
    (∑ l, g (p, l) • ⁅⁅Matrix.single p b (1 : R), Matrix.single a l (1 : R)⁆,
        Matrix.single l p (1 : R)⁆)
      - ∑ k, g (k, a) • ⁅⁅Matrix.single p b (1 : R), Matrix.single k p (1 : R)⁆,
        Matrix.single a k (1 : R)⁆
      = (-(∑ k, g (k, a)) + g (b, a) * (if p = b then 1 else 0)
          - g (b, a) * (if p = a then 1 else 0)) • Matrix.single a b (1 : R) := by
  have h₁ : ∀ l, g (p, l) • ⁅⁅Matrix.single p b (1 : R), Matrix.single a l (1 : R)⁆,
      Matrix.single l p (1 : R)⁆ = 0 := fun l => by
    rw [single_lie_single, if_neg hab.symm, zero_sub]
    by_cases hl : l = p
    · subst hl
      rw [hg, zero_smul]
    · rw [if_neg hl]
      simp [Ring.lie_def]
  have h₂ : ∀ k, ⁅⁅Matrix.single p b (1 : R), Matrix.single k p (1 : R)⁆,
      Matrix.single a k (1 : R)⁆ = Matrix.single a b 1
        + (if k = b then ((if p = a then (1 : R) else 0) - if p = b then 1 else 0) •
            Matrix.single a b (1 : R) else 0) := fun k => by
    rw [single_lie_single, if_pos rfl, bracket_sub_left, bracket_ite_left,
      single_lie_single k b a k, if_pos rfl, if_neg hab.symm, zero_sub, sub_neg_eq_add, add_comm]
    congr 1
    by_cases hk : k = b
    · subst hk
      rw [if_pos rfl, if_pos rfl, single_lie_single]
      by_cases hpa : p = a
      · subst hpa
        simp [hab, hab.symm]
      · by_cases hpb : p = k
        · subst hpb
          simp [hab.symm]
        · simp [hpa, hpb, Ne.symm hpb]
    · rw [if_neg (Ne.symm hk), if_neg hk]
  simp only [h₁, h₂, Finset.sum_const_zero, zero_sub, smul_add, Finset.sum_add_distrib, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul, ← Finset.sum_smul]
  module

/-- Two weighted dual pairs joined by a commutator: the bridge. -/
theorem sum_bridge {a b : ι} (hab : a ≠ b) (f g : ι × ι → R) (hf : ∀ p, f (p, p) = 0)
    (hg : ∀ p, g (p, p) = 0) :
    ∑ c, ∑ d, (f c * g d) •
        ⁅⁅⁅Matrix.single a b (1 : R), Matrix.single c.1 c.2 (1 : R)⁆,
          ⁅Matrix.single c.2 c.1 (1 : R), Matrix.single d.1 d.2 (1 : R)⁆⁆,
          Matrix.single d.2 d.1 (1 : R)⁆
      = ((∑ q, f (b, q)) * (∑ l, g (b, l)) + (∑ p, f (p, a)) * (∑ k, g (k, a))
          - 2 * (f (b, a) * g (b, a))) • Matrix.single a b (1 : R) := by
  have hXi : ∀ c : ι × ι, ⁅Matrix.single a b (1 : R), Matrix.single c.1 c.2 (1 : R)⁆
      = (if b = c.1 then Matrix.single a c.2 1 else 0)
        - (if c.2 = a then Matrix.single c.1 b 1 else 0) := fun c => single_lie_single a b c.1 c.2
  have step : ∀ c : ι × ι, (∑ d, (f c * g d) •
      ⁅⁅⁅Matrix.single a b (1 : R), Matrix.single c.1 c.2 (1 : R)⁆,
        ⁅Matrix.single c.2 c.1 (1 : R), Matrix.single d.1 d.2 (1 : R)⁆⁆,
        Matrix.single d.2 d.1 (1 : R)⁆)
      = (if b = c.1 then f c • ((∑ l, g (b, l)) - g (b, a) * (if c.2 = a then 1 else 0)
            + g (b, a) * (if c.2 = b then 1 else 0)) • Matrix.single a b (1 : R) else 0)
        - (if c.2 = a then f c • (-(∑ k, g (k, a)) + g (b, a) * (if c.1 = b then 1 else 0)
            - g (b, a) * (if c.1 = a then 1 else 0)) • Matrix.single a b (1 : R) else 0) := by
    rintro ⟨p, q⟩
    simp only [mul_smul, ← Finset.smul_sum]
    rw [sum_bridge_inner, hXi (p, q)]
    simp only [bracket_sub_left, bracket_ite_left, smul_sub, Finset.sum_sub_distrib, smul_ite,
      smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [← sum_bridge_left hab g hg q, ← sum_bridge_right hab g hg p]
    by_cases hp : b = p
    · subst hp
      by_cases hq : q = a
      · subst hq
        simp only [if_true, smul_sub]
        abel
      · simp only [if_true, if_neg hq, sub_zero, smul_sub]
    · by_cases hq : q = a
      · subst hq
        simp only [if_true, if_neg hp, zero_sub, smul_sub]
        abel
      · simp [hp, hq]
  rw [Finset.sum_congr rfl fun c _ => step c]
  simp only [Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    smul_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_neg,
    Finset.sum_neg_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hf]
  ring

end FiniteTypeBound

end
