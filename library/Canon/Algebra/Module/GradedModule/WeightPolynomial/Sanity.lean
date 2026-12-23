/-
Tests for weight polynomials.
-/
import Canon.Algebra.Module.GradedModule.WeightPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Tests for weight polynomials

A pure family has its Poincaré polynomial as weight polynomial; the punctured line has `t² - 1`;
a degree with two weights contributes both; at `t = -1` a weight polynomial is the Euler
characteristic, whatever the finite filtrations are.
-/

namespace WeightPolynomialSanity

open Module
open LaurentPolynomial (T)

variable {K : Type*} [Field K]

/-- The filtration that is zero below the index `c` and everything from `c` on. -/
def pure (V : Type*) [AddCommGroup V] [Module K V] (c : ℕ) : IncreasingFiltration K V where
  toFun k := if c ≤ k then ⊤ else ⊥
  monotone a b h := by
    by_cases hc : c ≤ a
    · simp [hc, hc.trans h]
    · simp [hc]

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- The graded piece of a step is the difference of the dimensions of the step and the one
below. -/
theorem finrank_gr_add {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (F : IncreasingFiltration K U) (k : ℕ) :
    finrank K (F.gr k) + finrank K ((F.below k).comap (F k).subtype) = finrank K (F k) :=
  Submodule.finrank_quotient_add_finrank _

/-- The step below is a part of the step. -/
theorem below_le {U : Type*} [AddCommGroup U] [Module K U]
    (F : IncreasingFiltration K U) (k : ℕ) : F.below k ≤ F k := by
  cases k with
  | zero => exact bot_le
  | succ k => exact F.monotone (Nat.le_succ k)

/-- The dimensions of the graded pieces add up to that of the step. -/
theorem sum_finrank_gr {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (F : IncreasingFiltration K U) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), finrank K (F.gr j) = finrank K (F k) := by
  have e : ∀ k, finrank K ((F.below k).comap (F k).subtype) = finrank K (F.below k) := fun k =>
    LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (below_le F k))
  induction k with
  | zero =>
    have h := finrank_gr_add F 0
    rw [e] at h
    have e0 : finrank K ↥(F.below 0) = 0 := finrank_bot K U
    rw [e0, add_zero] at h
    simpa using h
  | succ k ih =>
    have h := finrank_gr_add F (k + 1)
    rw [e] at h
    rw [Finset.sum_range_succ, ih, ← h]
    exact add_comm _ _

/-- The graded pieces of a pure filtration: everything in index `c`, nothing elsewhere. -/
theorem finrank_gr_pure (U : Type*) [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (c k : ℕ) :
    finrank K ((pure U c : IncreasingFiltration K U).gr k) =
      if k = c then finrank K U else 0 := by
  have hd : ∀ j, finrank K ((pure U c : IncreasingFiltration K U) j) =
      if c ≤ j then finrank K U else 0 := fun j => by
    show finrank K ↥(if c ≤ j then (⊤ : Submodule K U) else ⊥) = _
    by_cases h : c ≤ j
    · rw [if_pos h, if_pos h, finrank_top]
    · rw [if_neg h, if_neg h, finrank_bot]
  have h0 := sum_finrank_gr (pure U c : IncreasingFiltration K U) k
  rw [Finset.sum_range_succ, hd] at h0
  rcases k with _ | k
  · rw [Finset.sum_range_zero, zero_add] at h0
    rw [h0]
    split_ifs <;> omega
  · rw [sum_finrank_gr, hd] at h0
    split_ifs at h0 ⊢ <;> omega

/-- A weight polynomial is a finite sum when the graded pieces vanish outside a box. -/
theorem weightPolynomial_eq_sum (W : ∀ i, IncreasingFiltration K (V i)) (N M : ℕ)
    (h : ∀ i k, N ≤ i ∨ M ≤ k → finrank K ((W i).gr k) = 0) :
    IncreasingFiltration.weightPolynomial W = ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range M,
      ((((i + k : ℕ) : ℤ).negOnePow : ℤ) * (finrank K ((W i).gr k) : ℤ)) • T (k : ℤ) := by
  rw [IncreasingFiltration.weightPolynomial,
    finsum_eq_finsetSum_of_support_subset _ (s := Finset.range N ×ˢ Finset.range M) ?_,
    Finset.sum_product]
  rintro ⟨i, k⟩ hp
  by_contra hc
  refine hp ?_
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, not_and_or,
    not_lt] at hc
  simp [h i k hc]

/-- A pure family, of weight `i` in degree `i`, has its Poincaré polynomial as weight
polynomial. -/
theorem weightPolynomial_pure [∀ i, FiniteDimensional K (V i)] (N : ℕ) (hN : ∀ i, N ≤ i → finrank K (V i) = 0) :
    IncreasingFiltration.weightPolynomial (fun i => (pure (V i) i : IncreasingFiltration K _)) =
      ∑ i ∈ Finset.range N, (finrank K (V i) : ℤ) • T (i : ℤ) := by
  rw [weightPolynomial_eq_sum _ N N fun i k hik => by
    rw [finrank_gr_pure]
    split_ifs with he
    · exact hN i (by omega)
    · rfl]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi fun k _ hk => by simp [finrank_gr_pure, hk]]
  simp [finrank_gr_pure]

/-- Filtrations with the same steps are equal. -/
theorem filtration_ext {U : Type*} [AddCommGroup U] [Module K U]
    {F G : IncreasingFiltration K U} (h : ∀ k, F k = G k) : F = G := by
  obtain ⟨f, hf⟩ := F
  obtain ⟨g, hg⟩ := G
  obtain rfl : f = g := funext h
  rfl

/-- A family of weight `0` in every degree has the Euler characteristic as weight polynomial. -/
theorem weightPolynomial_weight_zero [∀ i, FiniteDimensional K (V i)] (N : ℕ)
    (hN : ∀ i, N ≤ i → finrank K (V i) = 0) :
    IncreasingFiltration.weightPolynomial
        (fun i => (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : IncreasingFiltration K (V i))) =
      ∑ i ∈ Finset.range N, ((-1 : ℤ) ^ i * (finrank K (V i) : ℤ)) • T 0 := by
  rw [show (fun i => (⟨fun _ => ⊤, fun _ _ _ => le_rfl⟩ : IncreasingFiltration K (V i))) =
      fun i => pure (V i) 0 from funext fun i => filtration_ext fun k => by simp [pure],
    weightPolynomial_eq_sum _ N 1 fun i k hik => by
    rw [finrank_gr_pure]
    split_ifs with he
    · exact hN i (by omega)
    · rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finrank_gr_pure, Int.negOnePow_def]

/-- A line in degree `1` of weight `1` has the weight polynomial `t`. -/
theorem weightPolynomial_weight_one
    (W : ∀ i, IncreasingFiltration ℚ (Fin (if i = 1 then 1 else 0) → ℚ))
    (h0 : ∀ i, W i 0 = ⊥) (h1 : ∀ i k, 1 ≤ k → W i k = ⊤) :
    IncreasingFiltration.weightPolynomial W = T 1 := by
  rw [show W = fun i => pure _ 1 from funext fun i => filtration_ext fun k => by
    rcases k with _ | k
    · simp [pure, h0 i]
    · simp [pure, h1 i (k + 1)],
    weightPolynomial_eq_sum _ 2 2 fun i k hik => by
      rw [finrank_gr_pure, Module.finrank_fin_fun]
      split_ifs <;> omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, finrank_gr_pure, Module.finrank_fin_fun]
  simp [Int.negOnePow_def]

/-- At `t = -1` a weight polynomial is the Euler characteristic, for any finite filtrations. -/
theorem eval_neg_one_weightPolynomial [∀ i, FiniteDimensional K (V i)] (W : ∀ i, IncreasingFiltration K (V i)) (N M : ℕ)
    (hN : ∀ i, N ≤ i → ∀ k, finrank K ((W i).gr k) = 0) (hM : ∀ i, W i M = ⊤)
    (hM' : ∀ i k, M < k → finrank K ((W i).gr k) = 0) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (IncreasingFiltration.weightPolynomial W) =
      ∑ i ∈ Finset.range N, (-1) ^ i * (finrank K (V i) : ℤ) := by
  rw [weightPolynomial_eq_sum W N (M + 1) fun i k hik =>
    hik.elim (fun h => hN i h k) (fun h => hM' i k h)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (finrank K (V i) : ℤ) =
      ∑ k ∈ Finset.range (M + 1), (finrank K ((W i).gr k) : ℤ) := by
    rw [← Nat.cast_sum, sum_finrank_gr, hM, finrank_top]
  rw [hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, LaurentPolynomial.eval₂_T, smul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, pow_add]
  have : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [show ∀ x y z : ℤ, x * y * z * y = x * z * (y * y) from fun x y z => by ring, this, mul_one]

/-- The compactly supported cohomology of the punctured line: a line in degrees `1` and `2`. -/
abbrev PuncturedLine (i : ℕ) : Type := Fin (if i = 1 ∨ i = 2 then 1 else 0) → ℚ

/-- Its weights: `0` in degree `1` and `2` in degree `2`. -/
def puncturedWeights (i : ℕ) : IncreasingFiltration ℚ (PuncturedLine i) :=
  pure (PuncturedLine i) (if i = 2 then 2 else 0)

/-- The weight polynomial of the punctured line is `t² - 1`. -/
theorem weightPolynomial_puncturedLine :
    IncreasingFiltration.weightPolynomial puncturedWeights = T 2 - 1 := by
  rw [weightPolynomial_eq_sum _ 3 3 fun i k hik => by
    rw [puncturedWeights, finrank_gr_pure, Module.finrank_fin_fun]
    split_ifs <;> omega]
  have hg : ∀ i k, finrank ℚ ((puncturedWeights i).gr k) =
      if (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 2) then 1 else 0 := fun i k => by
    rw [puncturedWeights, finrank_gr_pure, Module.finrank_fin_fun]
    split_ifs <;> omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg]
  simp [Int.negOnePow_def]
  ring

/-- The punctured line does not have its Poincaré polynomial `t + t²` as weight polynomial. -/
theorem weightPolynomial_puncturedLine_ne :
    IncreasingFiltration.weightPolynomial puncturedWeights ≠ T 1 + T 2 := by
  intro h
  rw [weightPolynomial_puncturedLine] at h
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  simp at this

/-- A line in degree `1` alone. -/
abbrev DegreeOneLine (i : ℕ) : Type := Fin (if i = 1 then 1 else 0) → ℚ

/-- A plane in degree `1` of which a line has weight `0` and the rest weight `2`. -/
noncomputable def twoWeights (i : ℕ) :
    IncreasingFiltration ℚ (DegreeOneLine i × DegreeOneLine i) where
  toFun k := if 2 ≤ k then ⊤ else LinearMap.ker (LinearMap.snd ℚ (DegreeOneLine i) (DegreeOneLine i))
  monotone a b h := by
    by_cases ha : 2 ≤ a
    · simp [ha, ha.trans h]
    · by_cases hb : 2 ≤ b <;> simp [ha, hb]

/-- A degree with two weights contributes both: `-1 - t²`. -/
theorem weightPolynomial_twoWeights :
    IncreasingFiltration.weightPolynomial twoWeights = -1 - T 2 := by
  have hd : ∀ i k, finrank ℚ (twoWeights i k) =
      if i = 1 then (if 2 ≤ k then 2 else 1) else 0 := by
    intro i k
    show finrank ℚ ↥(if 2 ≤ k then (⊤ : Submodule ℚ (DegreeOneLine i × DegreeOneLine i)) else
      LinearMap.ker (LinearMap.snd ℚ _ _)) = _
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.snd ℚ (DegreeOneLine i) (DegreeOneLine i))
    rw [LinearMap.range_eq_top.2 Prod.snd_surjective, finrank_top, Module.finrank_prod,
      Module.finrank_fin_fun] at h
    by_cases hk : 2 ≤ k
    · rw [if_pos hk, if_pos hk, finrank_top, Module.finrank_prod, Module.finrank_fin_fun]
      split_ifs <;> omega
    · rw [if_neg hk, if_neg hk]
      split_ifs at h ⊢ <;> omega
  have hg : ∀ i k, finrank ℚ ((twoWeights i).gr k) =
      if i = 1 ∧ (k = 0 ∨ k = 2) then 1 else 0 := by
    intro i k
    by_cases hi : i = 1
    all_goals
      have h0 := sum_finrank_gr (twoWeights i) k
      rw [Finset.sum_range_succ, hd] at h0
      simp only [hi, if_true, if_false, true_and, false_and] at h0 ⊢
      rcases k with _ | k
      · rw [Finset.sum_range_zero, zero_add] at h0
        simp [h0]
      · rw [sum_finrank_gr, hd] at h0
        simp only [hi, if_true, if_false, Nat.succ_ne_zero, false_or] at h0 ⊢
        rcases k with _ | _ | k <;> simp at h0 ⊢ <;> omega
  rw [weightPolynomial_eq_sum _ 2 3 fun i k hik => by
    rw [hg, if_neg (by omega)]]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hg]
  simp [Int.negOnePow_def]
  ring

end WeightPolynomialSanity
