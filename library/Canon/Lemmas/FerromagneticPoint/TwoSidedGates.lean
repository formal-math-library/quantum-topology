/-
Two independent likelihood ratios that cancel at every scale.
-/
import Canon.Lemmas.FerromagneticPoint.BestGuess
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole

/-!
# Two-sided gates

A domain wall that passes a told line at a given place has a part on either side of the line.  The
two parts see different bonds, so their likelihood ratios are independent.  Each of them may vary a
lot from scale to scale.  But they cancel each other at every scale, up to a constant factor, with a
probability that is hardly smaller than the square of the affinity on one side: both follow one
typical path, in opposite directions.

## Main definitions

* `ComparisonTheorems.RandomBond.IsLikelihoodPath`: the likelihood ratios of more and more data.
* `ComparisonTheorems.RandomBond.nearProb`: the probability that they stay near a given path.
* `ComparisonTheorems.RandomBond.toldRatio`: the likelihood ratio of the relative sign of told spins.

## Main results

* `ComparisonTheorems.RandomBond.IsLikelihoodPath.exists_le_nearProb`: there is a typical path.
* `ComparisonTheorems.RandomBond.IsLikelihoodPath.exists_record`: at some scale the probability to follow
  this path is not small in comparison with the smaller scales.
* `ComparisonTheorems.RandomBond.isLikelihoodPath_toldRatio`: the likelihood ratios in a network.
-/

open Finset Real
open scoped Classical

namespace ComparisonTheorems.RandomBond

variable {A : Type*} [Fintype A] {ω : A → ℝ} {R : A → ℕ → ℝ} {C : ℝ} {J : ℕ}

/-- The numbers `R c 1, R c 2, …` are the likelihood ratios of two hypotheses, when more and more
data are seen, and there is a symmetry of the data that exchanges the hypotheses.  The data `c` have
the law `ω` under the first one. -/
structure IsLikelihoodPath (ω : A → ℝ) (R : A → ℕ → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ ω c
  sum_eq : ∑ c, ω c = 1
  pos : ∀ c i, 0 < R c i
  zero : ∀ c, R c 0 = 1
  turn : ∀ (i : ℕ) (F : (ℕ → ℝ) → ℝ), DependsOn F (Set.Iic i) →
    ∑ c, ω c * (R c i * F (R c)) = ∑ c, ω c * F (R c)⁻¹

/-- The product of the factors `1 + r (i + 1) / r i` over the first `j` steps of a path.  Each is one
more than the growth factor of its step, so the product does not telescope: it is `2 ^ j` for a
positive constant path. -/
noncomputable def growth (j : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ i ∈ range j, (1 + r (i + 1) / r i)

/-- The product depends on the beginning of the path. -/
theorem dependsOn_growth (j : ℕ) : DependsOn (growth j) (Set.Iic j) := fun r s h =>
  prod_congr rfl fun i hi => by
    rw [mem_range] at hi
    rw [h (i + 1) hi, h i hi.le]

/-- Every step multiplies the mean of the product by `2`. -/
theorem IsLikelihoodPath.sum_growth (h : IsLikelihoodPath ω R) (j : ℕ) :
    ∑ c, ω c * growth j (R c) = 2 ^ j := by
  induction j with
  | zero => simp [growth, h.sum_eq]
  | succ j ih =>
    have hF : DependsOn (fun r : ℕ → ℝ => growth j r / r j) (Set.Iic j) := fun r s hrs => by
      simp only [dependsOn_growth j hrs, hrs j (Set.mem_Iic.2 le_rfl)]
    have h₁ := h.turn (j + 1) _ (hF.mono (Set.Iic_subset_Iic.2 j.le_succ))
    rw [← h.turn j _ hF] at h₁
    have h₂ : ∀ c, ω c * growth (j + 1) (R c) = ω c * growth j (R c) +
        ω c * (R c (j + 1) * (growth j (R c) / R c j)) := fun c => by
      rw [growth, prod_range_succ, ← growth]
      ring
    rw [sum_congr rfl fun c _ => h₂ c, sum_add_distrib, h₁, ih, pow_succ, mul_two, ← ih]
    refine congrArg _ (sum_congr rfl fun c _ => ?_)
    rw [mul_div_cancel₀ _ (h.pos c j).ne']

/-- The total variation of the logarithm of a path. -/
noncomputable def variation (j : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range j, |log (r (i + 1)) - log (r i)|

/-- The variation in terms of the products for a path and for its inverse. -/
theorem exp_variation_le {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (j : ℕ) :
    exp (variation j r) ≤ growth j r * growth j r⁻¹ := by
  rw [variation, exp_sum, growth, growth, ← prod_mul_distrib]
  refine prod_le_prod (fun i _ => (exp_pos _).le) fun i _ => ?_
  have h₁ := hr i
  have h₂ := hr (i + 1)
  have h₃ : 0 < r (i + 1) / r i := div_pos h₂ h₁
  have h₄ : 0 < r i / r (i + 1) := div_pos h₁ h₂
  have h₅ : r (i + 1) / r i * (r i / r (i + 1)) = 1 := by field_simp
  rw [← log_div h₂.ne' h₁.ne', Pi.inv_apply, Pi.inv_apply, inv_div_inv]
  rcases abs_choice (log (r (i + 1) / r i)) with h | h <;> rw [h]
  · rw [exp_log h₃]
    nlinarith
  · rw [exp_neg, exp_log h₃, inv_div]
    nlinarith

/-- Under the law half way between the hypotheses the paths have small variation. -/
theorem IsLikelihoodPath.sum_exp_variation_le (h : IsLikelihoodPath ω R) (J : ℕ) :
    ∑ c, ω c * √(R c J) * exp (variation J (R c) / 2) ≤ 2 ^ J := by
  have h₁ : ∀ c, √(R c J) * exp (variation J (R c) / 2) ≤
      (growth J (R c) + R c J * growth J (R c)⁻¹) / 2 := fun c => by
    have hpos : ∀ {r : ℕ → ℝ}, (∀ i, 0 < r i) → 0 < growth J r := fun hr =>
      prod_pos fun i _ => add_pos one_pos (div_pos (hr _) (hr _))
    have h₂ := hpos (h.pos c)
    have h₃ : 0 < growth J (R c)⁻¹ := hpos fun i => inv_pos.2 (h.pos c i)
    have h₄ := h.pos c J
    have h₅ := mul_le_mul_of_nonneg_left (exp_variation_le (h.pos c) J) h₄.le
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_sqrt h₄.le, ← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    nlinarith [sq_nonneg (growth J (R c) - R c J * growth J (R c)⁻¹)]
  have h₂ := h.turn J (fun r => growth J r⁻¹) fun r s hrs =>
    dependsOn_growth J fun i hi => congrArg (·⁻¹) (hrs i hi)
  simp only [inv_inv] at h₂
  calc _ ≤ ∑ c, ω c * ((growth J (R c) + R c J * growth J (R c)⁻¹) / 2) := by
        refine sum_le_sum fun c _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h₁ c) (h.nonneg c)
    _ = (∑ c, ω c * growth J (R c) + ∑ c, ω c * (R c J * growth J (R c)⁻¹)) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun c _ => by ring
    _ = 2 ^ J := by rw [h₂, h.sum_growth]; ring

/-- There are few integer sequences of small variation. -/
theorem card_le_of_sum_abs_le {J : ℕ} {G : Finset (Fin J → ℤ)} (h : ∀ d ∈ G, ∑ i, |d i| ≤ 2 * J) :
    (G.card : ℝ) ≤ 16 ^ J := by
  have h₀ : ∀ M : ℕ, ∑ n ∈ Icc (-M : ℤ) M, (1 / 2 : ℝ) ^ n.natAbs ≤ 4 := fun M => by
    have h₁ : ∑ k ∈ range (M + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
      have : (0 : ℝ) < (1 / 2) ^ (M + 1) := by positivity
      linarith
    have h₂ : Icc (-M : ℤ) M ⊆ (range (M + 1)).image (fun k : ℕ => (k : ℤ)) ∪
        (range (M + 1)).image (fun k : ℕ => -(k : ℤ)) := fun n hn => by
      rw [mem_Icc] at hn
      rw [mem_union, mem_image, mem_image]
      rcases le_total 0 n with h | h
      · exact .inl ⟨n.natAbs, by rw [mem_range]; omega, by omega⟩
      · exact .inr ⟨n.natAbs, by rw [mem_range]; omega, by omega⟩
    have h₃ : ∀ a ∈ (range (M + 1)).image (fun k : ℕ => (k : ℤ)) ∩
        (range (M + 1)).image (fun k : ℕ => -(k : ℤ)), (0 : ℝ) ≤ (1 / 2) ^ a.natAbs := fun a _ => by
      positivity
    calc _ ≤ ∑ n ∈ (range (M + 1)).image (fun k : ℕ => (k : ℤ)) ∪
          (range (M + 1)).image (fun k : ℕ => -(k : ℤ)), (1 / 2 : ℝ) ^ n.natAbs :=
          sum_le_sum_of_subset_of_nonneg h₂ fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ (range (M + 1)).image (fun k : ℕ => (k : ℤ)), (1 / 2 : ℝ) ^ n.natAbs +
          ∑ n ∈ (range (M + 1)).image (fun k : ℕ => -(k : ℤ)), (1 / 2 : ℝ) ^ n.natAbs := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg h₃)
      _ ≤ 2 + 2 := by
          refine add_le_add ?_ ?_ <;> rw [sum_image fun a _ b _ hab => by simpa using hab]
          · simpa using h₁
          · simpa using h₁
      _ = 4 := by norm_num
  have h₁ : G ⊆ Fintype.piFinset fun _ => Icc (-(2 * J : ℕ) : ℤ) (2 * J : ℕ) := fun d hd =>
    Fintype.mem_piFinset.2 fun i => by
      have := (single_le_sum (fun j _ => abs_nonneg (d j)) (mem_univ i)).trans (h d hd)
      rw [mem_Icc]
      push_cast
      exact abs_le.1 this
  have h₂ : ∀ d ∈ G, (1 / 4 : ℝ) ^ J ≤ ∏ i, (1 / 2 : ℝ) ^ (d i).natAbs := fun d hd => by
    have h₃ := h d hd
    have h₄ : ∑ i, (d i).natAbs ≤ 2 * J := by
      zify
      exact h₃
    rw [prod_pow_eq_pow_sum, show (1 / 4 : ℝ) ^ J = (1 / 2) ^ (2 * J) by rw [pow_mul]; norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h₄
  have h₃ : (G.card : ℝ) * (1 / 4) ^ J ≤ 4 ^ J := calc
    _ = ∑ _d ∈ G, (1 / 4 : ℝ) ^ J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ G, ∏ i, (1 / 2 : ℝ) ^ (d i).natAbs := sum_le_sum h₂
    _ ≤ ∑ d ∈ Fintype.piFinset fun _ => Icc (-(2 * J : ℕ) : ℤ) (2 * J : ℕ),
        ∏ i, (1 / 2 : ℝ) ^ (d i).natAbs :=
        sum_le_sum_of_subset_of_nonneg h₁ fun _ _ _ => prod_nonneg fun _ _ => by positivity
    _ = ∏ _i : Fin J, ∑ n ∈ Icc (-(2 * J : ℕ) : ℤ) (2 * J : ℕ), (1 / 2 : ℝ) ^ n.natAbs :=
        (prod_univ_sum (fun _ : Fin J => Icc (-(2 * J : ℕ) : ℤ) (2 * J : ℕ))
          fun _ n => (1 / 2 : ℝ) ^ n.natAbs).symm
    _ ≤ ∏ _i : Fin J, 4 := prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity)
        fun _ _ => h₀ _
    _ = 4 ^ J := by simp
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow] at h₃
  exact h₃.trans_eq (by norm_num)

/-- The probability that the logarithm of the path stays near `ψ` up to the time `j`. -/
noncomputable def nearProb (ω : A → ℝ) (R : A → ℕ → ℝ) (C : ℝ) (ψ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ c with ∀ i ≤ j, |log (R c i) - ψ i| ≤ C, ω c

/-- The inverse path is followed under the other hypothesis. -/
theorem IsLikelihoodPath.nearProb_neg (h : IsLikelihoodPath ω R) (C : ℝ) (ψ : ℕ → ℝ) (j : ℕ) :
    nearProb ω R C (-ψ) j = ∑ c with ∀ i ≤ j, |log (R c i) - ψ i| ≤ C, ω c * R c j := by
  have h₁ := h.turn j (fun r => if ∀ i ≤ j, |log (r i) - ψ i| ≤ C then 1 else 0) fun r s hrs => by
    refine if_congr (forall₂_congr fun i hi => ?_) rfl rfl
    rw [hrs i hi]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h₁
  rw [h₁, nearProb]
  refine sum_congr (filter_congr fun c _ => forall₂_congr fun i _ => ?_) fun _ _ => rfl
  rw [Pi.inv_apply, log_inv, Pi.neg_apply, ← abs_neg]
  ring_nf

/-- **Likely paths.** There is one path near which the likelihood ratios of both hypotheses stay. -/
theorem IsLikelihoodPath.exists_le_nearProb (h : IsLikelihoodPath ω R) (hC : 0 < C) {a : ℝ}
    (ha₀ : 0 < a) (ha : a ≤ ∑ c, ω c * √(R c J)) (hJ : 2 ^ (J + 1) ≤ a * exp (C * J / 2)) :
    ∃ ψ : ℕ → ℝ, ψ 0 = 0 ∧ (a / (2 * 16 ^ J)) ^ 2 * exp (-C / 2) ≤
      nearProb ω R C ψ J * nearProb ω R C (-ψ) J := by
  set q : A → ℝ := fun c => ω c * √(R c J) with hq
  have hq₀ : ∀ c, 0 ≤ q c := fun c => mul_nonneg (h.nonneg c) (sqrt_nonneg _)
  -- paths of small variation
  set S : Finset A := {c | variation J (R c) ≤ C * J} with hS
  have h₁ : a / 2 ≤ ∑ c ∈ S, q c := by
    have h₂ : (∑ c with ¬variation J (R c) ≤ C * J, q c) * exp (C * J / 2) ≤ 2 ^ J := by
      refine le_trans ?_ (h.sum_exp_variation_le J)
      rw [sum_mul, sum_filter]
      refine sum_le_sum fun c _ => ?_
      split_ifs with h₃
      · exact mul_nonneg (hq₀ c) (exp_pos _).le
      · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (hq₀ c)
    have h₃ := sum_filter_add_sum_filter_not univ (fun c => variation J (R c) ≤ C * J) q
    have h₄ : ∑ c with ¬variation J (R c) ≤ C * J, q c ≤ a / 2 := by
      refine le_of_mul_le_mul_right (h₂.trans ?_) (exp_pos (C * J / 2))
      rw [pow_succ] at hJ
      linarith
    linarith
  -- cells
  set D : A → Fin J → ℤ := fun c i => ⌊log (R c (i + 1)) / C⌋ - ⌊log (R c i) / C⌋ with hD
  have h₂ : (#(S.image D) : ℝ) ≤ 16 ^ J := card_le_of_sum_abs_le fun d hd => by
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    have h₃ : ∀ x y : ℝ, (|⌊x⌋ - ⌊y⌋| : ℝ) ≤ |x - y| + 1 := fun x y => by
      have h₄ := Int.floor_le x
      have h₅ := Int.lt_floor_add_one x
      have h₆ := Int.floor_le y
      have h₇ := Int.lt_floor_add_one y
      rw [abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
    have h₄ : ((∑ i, |D c i| : ℤ) : ℝ) ≤
        ∑ i ∈ range J, (|log (R c (i + 1)) - log (R c i)| / C + 1) := by
      push_cast
      rw [← Fin.sum_univ_eq_sum_range fun i => |log (R c (i + 1)) - log (R c i)| / C + 1]
      refine sum_le_sum fun i _ => ?_
      have := h₃ (log (R c (i + 1)) / C) (log (R c i) / C)
      rw [← sub_div, abs_div, abs_of_pos hC] at this
      simpa only [hD, Int.cast_sub] using this
    have h₅ : ∑ i ∈ range J, (|log (R c (i + 1)) - log (R c i)| / C + 1) ≤ 2 * J := by
      rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_one, two_mul]
      gcongr
      rw [div_le_iff₀ hC, mul_comm]
      exact (mem_filter.1 hc).2
    exact_mod_cast h₄.trans h₅
  -- one of them is likely
  have hS₀ : S.Nonempty := by
    by_contra hS₀
    rw [not_nonempty_iff_eq_empty.1 hS₀, sum_empty] at h₁
    linarith
  obtain ⟨d, hd, hd'⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (s := S) (t := S.image D)
    (w := q) (b := a / (2 * 16 ^ J)) (fun c hc => mem_image_of_mem D hc) (hS₀.image D) (by
      refine le_trans ?_ h₁
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
      field_simp)
  obtain ⟨c₀, -, rfl⟩ := mem_image.1 hd
  have h₃ : ∀ c, D c = D c₀ → ∀ i ≤ J, ⌊log (R c i) / C⌋ = ⌊log (R c₀ i) / C⌋ := fun c hc i => by
    induction i with
    | zero => simp [h.zero]
    | succ i ih =>
      intro hi
      have h₄ := congrFun hc ⟨i, hi⟩
      have h₅ := ih (Nat.le_of_succ_le hi)
      simp only [hD] at h₄
      omega
  set ψ : ℕ → ℝ := fun i => C * ⌊log (R c₀ i) / C⌋ with hψ
  have h₄ : ∀ c, D c = D c₀ → ∀ i ≤ J, ψ i ≤ log (R c i) ∧ log (R c i) ≤ ψ i + C := by
    intro c hc i hi
    have h₅ := Int.floor_le (log (R c i) / C)
    have h₆ := Int.lt_floor_add_one (log (R c i) / C)
    rw [le_div_iff₀' hC] at h₅
    rw [div_lt_iff₀' hC] at h₆
    simp only [hψ, ← h₃ c hc i hi]
    constructor <;> linarith
  have h₅ : {c ∈ S | D c = D c₀} ⊆ ({c | ∀ i ≤ J, |log (R c i) - ψ i| ≤ C} : Finset A) :=
    fun c hc => mem_filter.2 ⟨mem_univ _, fun i hi => by
      have := h₄ c (mem_filter.1 hc).2 i hi
      rw [abs_le]
      constructor <;> linarith⟩
  have h₆ : ∀ c, √(R c J) = exp (log (R c J) / 2) := fun c => by
    rw [sqrt_eq_rpow, rpow_def_of_pos (h.pos c J)]
    ring_nf
  refine ⟨ψ, by simp [hψ, h.zero], ?_⟩
  have h₇ : a / (2 * 16 ^ J) * exp (-(ψ J + C) / 2) ≤ nearProb ω R C ψ J := by
    refine (mul_le_mul_of_nonneg_right hd' (exp_pos _).le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun c hc => ?_).trans
      (sum_le_sum_of_subset_of_nonneg h₅ fun c _ _ => h.nonneg c)
    rw [hq, mul_assoc]
    refine mul_le_of_le_one_right (h.nonneg c) ?_
    rw [h₆, ← exp_add, exp_le_one_iff]
    linarith [(h₄ c (mem_filter.1 hc).2 J le_rfl).2]
  have h₈ : a / (2 * 16 ^ J) * exp (ψ J / 2) ≤ nearProb ω R C (-ψ) J := by
    refine (mul_le_mul_of_nonneg_right hd' (exp_pos _).le).trans ?_
    rw [sum_mul, h.nearProb_neg]
    refine (sum_le_sum fun c hc => ?_).trans (sum_le_sum_of_subset_of_nonneg h₅ fun c _ _ =>
      mul_nonneg (h.nonneg c) (h.pos c J).le)
    rw [hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h.nonneg c)
    nth_rw 2 [← sq_sqrt (h.pos c J).le]
    rw [pow_two]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    rw [h₆, exp_le_exp]
    linarith [(h₄ c (mem_filter.1 hc).2 J le_rfl).1]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul h₇ h₈ (by positivity) (sum_nonneg fun c _ => h.nonneg c))
  rw [mul_mul_mul_comm, ← exp_add, pow_two]
  ring_nf

/-- **Record scales.** Suppose that the hypotheses have at least the affinity `δ * ρ ^ J`, and let
`B` be larger than `256 / ρ ^ 2`.  Then there are a path `ψ` and a late time `n` such that the path
is followed on both sides up to an earlier time `j` with at most `B ^ (n - j)` times the probability
of following it up to `n`. -/
theorem IsLikelihoodPath.exists_record {ρ δ B : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hB : 256 < ρ ^ 2 * B) :
    ∃ C > 0, ∀ N : ℕ, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ {A : Type*} [Fintype A] {ω : A → ℝ} {R : A → ℕ → ℝ},
      IsLikelihoodPath ω R → δ * ρ ^ J ≤ ∑ c, ω c * √(R c J) →
      ∃ (n : ℕ) (ψ : ℕ → ℝ), N ≤ n ∧ n ≤ J ∧ ψ 0 = 0 ∧ ∀ j ≤ n,
        nearProb ω R C ψ j * nearProb ω R C (-ψ) j ≤
          B ^ (n - j) * (nearProb ω R C ψ n * nearProb ω R C (-ψ) n) := by
  have hρ₂ : 1 < 4 / ρ := by rw [lt_div_iff₀ hρ]; linarith
  have hB₁ : 1 < B := by
    by_contra! hB₁
    nlinarith [pow_le_one₀ hρ.le hρ₁ (n := 2), sq_nonneg ρ]
  set C : ℝ := 2 * log (4 / ρ) with hC
  have hC₀ : 0 < C := mul_pos two_pos (log_pos hρ₂)
  refine ⟨C, hC₀, fun N => ?_⟩
  have h₁ : 1 < ρ ^ 2 * B / 256 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  obtain ⟨J₁, hJ₁⟩ := pow_unbounded_of_one_lt (2 / δ) (one_lt_two (α := ℝ))
  obtain ⟨J₂, hJ₂⟩ := pow_unbounded_of_one_lt (B ^ N / (δ ^ 2 / 4 * exp (-C / 2))) h₁
  refine ⟨max J₁ J₂, fun J hJ A _ ω R h ha => ?_⟩
  have h₂ : exp (C * J / 2) = (4 / ρ) ^ J := by
    rw [hC, show 2 * log (4 / ρ) * J / 2 = J * log (4 / ρ) by ring, exp_nat_mul,
      exp_log (one_pos.trans hρ₂)]
  obtain ⟨ψ, hψ, h₃⟩ := h.exists_le_nearProb hC₀ (mul_pos hδ (pow_pos hρ J)) ha (by
    rw [h₂, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ.ne', pow_succ,
      show (4 : ℝ) ^ J = 2 ^ J * 2 ^ J by rw [← mul_pow]; norm_num]
    have h₄ := (div_lt_iff₀ hδ).1
      (hJ₁.trans_le (pow_le_pow_right₀ one_le_two (le_of_max_le_left hJ)))
    nlinarith [pow_pos (two_pos (α := ℝ)) J])
  set e : ℕ → ℝ := fun j => nearProb ω R C ψ j * nearProb ω R C (-ψ) j with he
  have h₄ : ∀ ψ j, 0 ≤ nearProb ω R C ψ j ∧ nearProb ω R C ψ j ≤ 1 := fun ψ j =>
    ⟨sum_nonneg fun c _ => h.nonneg c, (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun c _ _ => h.nonneg c).trans_eq h.sum_eq⟩
  obtain ⟨n, hn, hn'⟩ := (range (J + 1)).exists_max_image (fun j => e j * B ^ j) ⟨0, by simp⟩
  rw [mem_range] at hn
  refine ⟨n, ψ, ?_, Nat.le_of_lt_succ hn, hψ, fun j hj => ?_⟩
  · by_contra! hnN
    have h₅ := hn' J (by simp)
    have h₆ : e n * B ^ n ≤ B ^ N := (mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (h₄ _ _).2 (h₄ _ _).1 (h₄ _ _).2)).trans (pow_le_pow_right₀ hB₁.le hnN.le)
    have h₇ := (div_lt_iff₀ (by positivity)).1
      (hJ₂.trans_le (pow_le_pow_right₀ h₁.le (le_of_max_le_right hJ)))
    have h₈ : (ρ ^ 2 * B / 256) ^ J * (δ ^ 2 / 4 * exp (-C / 2)) =
        (δ * ρ ^ J / (2 * 16 ^ J)) ^ 2 * exp (-C / 2) * B ^ J := by
      rw [div_pow, mul_pow, ← pow_mul, mul_comm 2 J, pow_mul,
        show (256 : ℝ) ^ J = (16 ^ J) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    have h₉ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg (zero_le_one.trans hB₁.le) J)
    linarith
  · have h₅ := hn' j (by rw [mem_range]; omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    refine le_of_mul_le_mul_right (h₅.trans_eq ?_) (pow_pos (one_pos.trans hB₁) j)
    rw [pow_add]
    ring

section Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {ends : E → V × V}
  {p : E → ℝ} {K U : Set V} {H : ℕ → Set E}

/-- The likelihood ratio of the two relative signs of `U` and of the other told spins. -/
noncomputable def toldRatio (ends : E → V × V) (p : E → ℝ) (K U : Set V) (c : E → ZMod 2) : ℝ :=
  toldWeight ends p K (c + border ends U) / toldWeight ends p K c

/-- When more and more bonds are seen, the likelihood ratios of the two relative signs form a
path. -/
theorem isLikelihoodPath_toldRatio (h : ∀ e, 0 < p e ∧ p e < 1) (hH : Monotone H) (h₀ : H 0 = ∅) :
    IsLikelihoodPath (noise p) fun c i => toldRatio ends (seen p (H i)) K U c where
  nonneg := noise_nonneg (fun e => (h e).1.le) fun e => (h e).2.le
  sum_eq := sum_noise p
  pos c i := div_pos (toldWeight_pos (seen_mem h _) _) (toldWeight_pos (seen_mem h _) _)
  zero c := by
    have h₁ := dependsOn_toldWeight (ends := ends) (p := p) (H 0) K
    rw [h₀] at h₁
    have h₂ := toldWeight_pos (ends := ends) (K := K) (seen_mem h (H 0)) c
    rw [toldRatio, h₀] at *
    rw [h₁ fun e he => absurd he (Set.notMem_empty e), div_self h₂.ne']
  turn i F hF := by
    set d := (cut ends).comp (vanishing K).subtype with hd
    set r : (E → ZMod 2) → ℕ → ℝ := fun c j => toldRatio ends (seen p (H j)) K U c with hr
    -- the ratios in terms of the bonds that are seen
    have h₁ : ∀ j ≤ i, ∀ c c', (∀ e ∈ H i, c e = c' e) → r c j = r c' j := fun j hj c c' hc => by
      have h₂ := dependsOn_toldWeight (ends := ends) (p := p) (H j) K
      exact congrArg₂ (· / ·) (h₂ fun e he => congrArg (· + _) (hc e (hH hj he)))
        (h₂ fun e he => hc e (hH hj he))
    -- spins that are not told
    have h₂ : ∀ c x, r (c + d x) = r c := fun c x => funext fun j => by
      simp only [hr, toldRatio, hd, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        add_right_comm c _ (border ends U), toldWeight_add x.2]
    -- the other relative sign
    have h₃ : ∀ c, r (c + border ends U) = (r c)⁻¹ := fun c => funext fun j => by
      simp only [hr, toldRatio, border_add_border, Pi.inv_apply, inv_div]
    have key : ∀ F : (ℕ → ℝ) → ℝ, DependsOn F (Set.Iic i) → ∑ c, noise p c * F (r c) =
        (∑ c, toldWeight ends (seen p (H i)) K c * F (r c)) / Fintype.card (vanishing (V := V) K) :=
      fun F hF => (noiseMean_congr (F := fun c => F (r c)) (S := H i)
        (fun c c' hc => hF fun j hj => h₁ j hj c c' hc) fun e he => (if_pos he).symm).trans
          (sum_mul_eq_sum_likelihood _ fun t x => congrArg F (h₂ t x))
    rw [key (fun s => s i * F s) fun s s' hs =>
        congrArg₂ (· * ·) (hs i (Set.mem_Iic.2 le_rfl)) (hF hs),
      key (fun s => F s⁻¹) fun s s' hs => hF fun j hj => congrArg (·⁻¹) (hs j hj)]
    refine congrArg (· / _) ?_
    rw [← Equiv.sum_comp (Equiv.addRight (border ends U))]
    refine sum_congr rfl fun c _ => ?_
    have h₄ := (toldWeight_pos (ends := ends) (K := K) (seen_mem h (H i)) (c + border ends U)).ne'
    rw [Equiv.coe_addRight, h₃, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp only [hr, Pi.inv_apply, toldRatio, inv_div]
    exact mul_div_cancel₀ _ h₄

end Network

end ComparisonTheorems.RandomBond
