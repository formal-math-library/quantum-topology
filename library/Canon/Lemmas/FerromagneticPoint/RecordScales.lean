/-
Record scales of the gates in a told line.
-/
import Canon.Lemmas.FerromagneticPoint.OneSidedGates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Record scales

If no rectangle twice as long as high tells its left side from its right side, then with a little
more noise there are infinitely many record scales: at such a scale the probability of a gate is not
smaller than at the scales before, up to a factor that is a power of the quotient of the scales with
an exponent below `2`.

## Main definitions

* `ComparisonTheorems.RandomBond.radii`: the radii `0, K, K ^ 2, …`.

## Main results

* `ComparisonTheorems.RandomBond.nearProb_lowerRatio_congr`: the probability of a gate is the same in all
  boxes.
* `ComparisonTheorems.RandomBond.exists_record_scale`: there are infinitely many record scales.
-/

open Finset Real
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

/-- The radii `0, K, K ^ 2, …` of half discs. -/
def radii (K i : ℕ) : ℕ :=
  if i = 0 then 0 else K ^ i

/-- The radii increase. -/
theorem radii_mono {K : ℕ} (hK : 0 < K) : Monotone (radii K) := fun i j hij => by
  rcases eq_or_ne i 0 with rfl | hi
  · exact Nat.zero_le _
  · rw [radii, radii, if_neg hi, if_neg (by omega)]
    exact Nat.pow_le_pow_right hK hij

variable {L L' n n' k : ℕ} [NeZero L] [NeZero L'] {q C : ℝ} {s : ℕ → ℕ} {ψ : ℕ → ℝ}

/-- The probability to follow a path does not depend on the size of the box. -/
theorem nearProb_lowerRatio_congr (hq : 0 < q ∧ q < 1) (hs : Monotone s) (hn : s k ≤ n)
    (hL : 2 * n + 3 ≤ L) (hn' : s k ≤ n') (hL' : 2 * n' + 3 ≤ L') :
    nearProb (noise fun _ => q) (lowerRatio L n q s) C ψ k =
      nearProb (noise fun _ => q) (lowerRatio L' n' q s) C ψ k := by
  have h : ∀ (M m : ℕ) [NeZero M], s k ≤ m → 2 * m + 3 ≤ M → m ≤ n + n' →
      nearProb (noise fun _ => q) (lowerRatio M m q s) C ψ k = noiseMean (fun _ => q) fun c =>
        if IsNear C ψ k (rightRatio (2 * (n + n') + 3) 0 (n + n') q s c) then 1 else 0 :=
    fun M m _ hm hM hmn => by
      rw [nearProb, sum_filter]
      refine (sum_congr rfl fun c _ => ?_).trans ((noiseMean_rightDisc hq hM (i := 0)
        (j := n + n') (by omega) (by omega) (by omega) (s := fun i => s (min i k))
        (fun i => (hs (min_le_right i k)).trans hm) fun r =>
          if IsNear C ψ k r then 1 else 0).symm.trans
            (congrArg _ (funext fun c => if_congr (isNear_congr fun i hi => ?_) rfl rfl)))
      · rw [mul_ite, mul_one, mul_zero]
        exact if_congr (isNear_congr fun i hi => by rw [min_eq_left hi, lowerRatio]) rfl rfl
      · rw [min_eq_left hi, rightRatio]
  rw [h L n hn hL (by omega), h L' n' hn' hL' (by omega)]

omit [NeZero L] in
/-- Larger discs. -/
theorem lowerDisc_mono (L n : ℕ) : Monotone (lowerDisc L n) := fun _ _ h =>
  Set.sdiff_subset_sdiff_left (inside_mono fun _ hv => by rw [mem_box] at *; omega)

/-- The likelihood ratios below a gap form a path. -/
theorem isLikelihoodPath_lowerRatio (hq : 0 < q ∧ q < 1) (hs : Monotone s) (hs₀ : s 0 = 0) :
    IsLikelihoodPath (noise fun _ => q) (lowerRatio L n q s) :=
  isLikelihoodPath_toldRatio (H := fun i => lowerDisc L n (s i)) (fun _ => hq)
    ((lowerDisc_mono L n).comp hs) <| Set.eq_empty_of_forall_notMem fun e he => by
      have := he.1.1
      rw [hs₀, mem_box] at this
      omega

/-- **Record scales.** Suppose that no rectangle twice as long as high tells its left side from its
right side.  Then with more noise there are late scales `n` and paths `ψ` such that the probability
`e j` to follow the path on both sides of a told line up to the scale `j` satisfies
`e j ≤ B ^ (n - j) * e n`, where `B` is less than the square of the quotient of the scales. -/
theorem exists_record_scale {q p : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1 / 2)
    (h : ∀ b ≥ 1, ∃ (L : ℕ) (_ : NeZero L), 2 * b + 2 ≤ L ∧ ¬RectTells L q (2 * b) b (1 / 4000))
    (K₀ : ℕ) :
    ∃ K ≥ K₀, ∃ B C : ℝ, 1 ≤ B ∧ B < K ^ 2 ∧ 0 < C ∧ ∀ N, ∃ n ≥ N, ∃ ψ : ℕ → ℝ, ψ 0 = 0 ∧
      ∀ (L m : ℕ) [NeZero L], K ^ n ≤ m → 2 * m + 3 ≤ L →
        0 < nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C ψ n *
          nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C (-ψ) n ∧
        ∀ j ≤ n, nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C ψ j *
            nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C (-ψ) j ≤
          B ^ (n - j) * (nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C ψ n *
            nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C (-ψ) n) := by
  have hp₁ : 0 < p ∧ p < 1 := ⟨hq.trans hqp, by linarith⟩
  obtain ⟨k, hk₀, hk₁, δ, hδ, key⟩ := exists_div_pow_le_sum hq hqp hp
  -- the quotient of the scales
  obtain ⟨K, hK, hK₀, hK₁⟩ := (((tendsto_rpow_atTop (sub_pos.2 hk₁)).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop 16 |>.and ((Filter.eventually_ge_atTop K₀).and
      (Filter.eventually_ge_atTop 1))).exists
  have hK₂ : (0 : ℝ) < K := Nat.cast_pos.2 hK₁
  set ρ : ℝ := (K : ℝ) ^ (-k) with hρ
  have hρ₀ : 0 < ρ := rpow_pos_of_pos hK₂ _
  have hρ₁ : ρ ≤ 1 := rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hK₁) (by linarith)
  have h₁ : 256 < ρ ^ 2 * K ^ 2 := by
    have h₂ : (K : ℝ) ^ (1 - k) = ρ * K := by
      rw [sub_eq_neg_add, rpow_add hK₂, rpow_one]
    rw [Function.comp_apply, h₂] at hK
    nlinarith
  obtain ⟨B, hB, hB'⟩ := exists_between ((div_lt_iff₀' (pow_pos hρ₀ 2)).2 h₁)
  rw [div_lt_iff₀' (pow_pos hρ₀ 2)] at hB
  have hB₁ : 1 ≤ B := by
    by_contra! hB₁
    nlinarith [pow_le_one₀ hρ₀.le hρ₁ (n := 2), pow_pos hρ₀ 2]
  obtain ⟨C, hC, H⟩ := IsLikelihoodPath.exists_record hδ hρ₀ hρ₁ hB
  refine ⟨K, hK₀, B, C, hB₁, hB', hC, fun N => ?_⟩
  obtain ⟨J₀, H⟩ := H N
  set J := J₀ + 1 with hJ
  have hs := radii_mono hK₁
  have hsJ : radii K J = K ^ J := if_neg (by omega)
  have hJ₁ : 1 ≤ K ^ J := Nat.one_le_pow _ _ hK₁
  have h₂ := isLikelihoodPath_lowerRatio (L := 2 * K ^ J + 3) (n := K ^ J) hp₁ hs rfl
  obtain ⟨n, ψ, hn, hnJ, hψ, h₃⟩ := H J (by omega) h₂ (by
    refine le_trans (le_of_eq ?_) (key (2 * K ^ J + 3) (K ^ J) (radii K) J (by rw [hsJ]; omega)
      hsJ.le le_rfl (hsJ ▸ h _ hJ₁))
    rw [hsJ, Nat.cast_pow, hρ, rpow_neg hK₂.le, inv_pow, ← rpow_natCast, ← rpow_natCast,
      ← rpow_mul hK₂.le, ← rpow_mul hK₂.le, mul_comm k, div_eq_mul_inv])
  refine ⟨n, hn, ψ, hψ, fun L m _ hm hL => ?_⟩
  have hnm : radii K n ≤ m := by
    rw [radii]
    split_ifs
    exacts [Nat.zero_le _, hm]
  have h₄ : ∀ φ, ∀ j ≤ n, nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C φ j =
      nearProb (noise fun _ => p) (lowerRatio (2 * K ^ J + 3) (K ^ J) p (radii K)) C φ j :=
    fun φ j hj => nearProb_lowerRatio_congr hp₁ hs ((hs hj).trans hnm) hL
      ((hs (hj.trans hnJ)).trans hsJ.le) le_rfl
  have h₅ := fun j (hj : j ≤ n) => by
    have := h₃ j hj
    rwa [← h₄ _ j hj, ← h₄ _ j hj, ← h₄ _ n le_rfl, ← h₄ _ n le_rfl] at this
  refine ⟨?_, h₅⟩
  have h₆ := h₅ 0 (Nat.zero_le n)
  have h₇ : ∀ φ : ℕ → ℝ, φ 0 = 0 →
      nearProb (noise fun _ => p) (lowerRatio L m p (radii K)) C φ 0 = 1 := fun φ hφ => by
    have h₈ := isLikelihoodPath_lowerRatio (L := L) (n := m) hp₁ hs rfl
    rw [nearProb, filter_true_of_mem fun c _ i hi => by
      rw [Nat.le_zero.1 hi, h₈.zero, log_one, hφ, sub_zero, abs_zero]
      exact hC.le, h₈.sum_eq]
  rw [h₇ _ hψ, h₇ _ (by rw [Pi.neg_apply, hψ, neg_zero]), mul_one] at h₆
  exact pos_of_mul_pos_right (one_pos.trans_le h₆) (by positivity)

end ComparisonTheorems.RandomBond
