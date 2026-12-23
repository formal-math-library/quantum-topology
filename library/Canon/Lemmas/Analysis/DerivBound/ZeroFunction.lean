/-
Smooth functions with bounded derivatives that are small only near a given set.
-/
import Canon.Lemmas.Analysis.DerivBound
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Functions that are small only near a set

For each set in a Euclidean space there is a smooth function, with bounded derivatives of all
orders, that vanishes on this set and is bounded below outside each uniform neighbourhood.

## Main result

* `exists_contDiff_lt_imp_infDist_lt`
-/

open ContinuousLinearMap MeasureTheory Metric Set
open scoped ContDiff Convolution

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convolutions with smooth functions of compact support have bounded derivatives. -/
private theorem derivBoundOn_convolution [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] ℝ →L[ℝ] W) {g : E → V}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {f : E → ℝ} (hf : Continuous f)
    (hf1 : ∀ x, ‖f x‖ ≤ 1) (N : ℕ) : DerivBoundOn N (fun _ => 1) (g ⋆[L, μ] f) univ := by
  induction N generalizing V W with
  | zero =>
    refine .of_norm_le ⟨∫ t, ‖L‖ * ‖g t‖ ∂μ, fun x _ => ?_⟩
    rw [mul_one]
    exact norm_integral_le_of_norm_le
      ((hg.continuous.integrable_of_hasCompactSupport hgc).norm.const_mul _)
      (.of_forall fun t => (L.le_opNorm₂ _ _).trans
        (mul_le_of_le_one_right (by positivity) (hf1 _)))
  | succ N ih =>
    have h2 : fderiv ℝ (g ⋆[L, μ] f) = fderiv ℝ g ⋆[L.precompL E, μ] f := funext fun x =>
      (hgc.hasFDerivAt_convolution_left L (hg.of_le (by simp)) hf.locallyIntegrable x).fderiv
    exact .of_fderiv ((ih L hg hgc).mono_order (Nat.zero_le N)).exists_norm_le
      (h2 ▸ ih (L.precompL E) (hg.fderiv_right (by simp)) (hgc.fderiv ℝ))

variable {S : Set E}

/-- Smooth functions that vanish on a set, with the value one off a neighbourhood. -/
private theorem exists_contDiff_eq_one {ε : ℝ} (hε : 0 < ε) : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    (∀ N, DerivBoundOn N (fun _ => 1) f univ) ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ S, f x = 0) ∧
      ∀ x, ε ≤ infDist x S → f x = 1 := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let φ : ContDiffBump (0 : E) := ⟨ε / 6, ε / 3, by positivity, by linarith⟩
  let μ : Measure E := Measure.addHaar
  let f (x : E) : ℝ := max 0 (min 1 (3 * infDist x S / ε - 1))
  have hf : Continuous f := by
    have := continuous_infDist_pt S
    fun_prop
  have hf0 (x : E) : 0 ≤ f x := le_max_left _ _
  have hf1 (x : E) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hf0 x)]
    exact max_le zero_le_one (min_le_left _ _)
  have h1 (x : E) (hx : infDist x S ≤ ε / 3) : f x = 0 := by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rw [sub_nonpos, div_le_one hε]
    linarith
  have h2 (x : E) (hx : 2 * ε / 3 ≤ infDist x S) : f x = 1 := by
    have h3 : 1 ≤ 3 * infDist x S / ε - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hε]
      linarith
    simp only [f, min_eq_left h3, max_eq_right zero_le_one]
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] f, φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hf.locallyIntegrable, derivBoundOn_convolution _ φ.contDiff_normed
      φ.hasCompactSupport_normed hf hf1, fun x => integral_nonneg fun t =>
        mul_nonneg (φ.nonneg_normed t) (hf0 _), fun x hx => ?_, fun x hx => ?_⟩
  · have h3 : f x = 0 := h1 x (by rw [infDist_zero_of_mem hx]; positivity)
    rw [φ.normed_convolution_eq_right fun y hy => ?_, h3]
    rw [h3]
    exact h1 y ((infDist_le_dist_of_mem hx).trans (le_of_lt (mem_ball.1 hy)))
  · have h3 : f x = 1 := h2 x (by linarith)
    rw [φ.normed_convolution_eq_right fun y hy => ?_, h3]
    rw [h3]
    have h4 : dist y x < ε / 3 := hy
    have h5 := infDist_le_infDist_add_dist (s := S) (x := x) (y := y)
    rw [dist_comm] at h5
    exact h2 y (by linarith)

variable (S) in
/-- **Functions that are small only near a set** and vanish on it. -/
theorem exists_contDiff_lt_imp_infDist_lt : ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧
    (∀ N, DerivBoundOn N (fun _ => 1) f univ) ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∈ S, f x = 0) ∧
      ∀ η > 0, ∃ δ > 0, ∀ x, f x < δ → infDist x S < η := by
  choose χ hχ hχb hχ0 hχS hχ1 using fun k : ℕ =>
    exists_contDiff_eq_one (S := S) (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose C hC using fun k n => (hχb k n).exists_bound n le_rfl
  simp only [mul_one, mem_univ, forall_true_left] at hC
  let w (k : ℕ) : ℝ := (1 / 2) ^ k / (1 + ∑ n ∈ Finset.range (k + 1), |C k n|)
  let D (n : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range n, |C k n|
  have hs (k : ℕ) : 1 ≤ 1 + ∑ n ∈ Finset.range (k + 1), |C k n| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hw (k : ℕ) : 0 < w k := div_pos (by positivity) (zero_lt_one.trans_le (hs k))
  have h1 (n k : ℕ) (x : E) :
      ‖iteratedFDeriv ℝ n (fun x => w k • χ k x) x‖ ≤ D n * (1 / 2) ^ k := by
    rw [iteratedFDeriv_const_smul_apply' ((hχ k).contDiffAt.of_le (mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg (hw k).le]
    refine (mul_le_mul_of_nonneg_left ((hC k n x).trans (le_abs_self _)) (hw k).le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (zero_lt_one.trans_le (hs k)), mul_comm (D n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hD : 1 ≤ D n := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    obtain h | h := lt_or_ge k n
    · refine (le_mul_of_one_le_right (by positivity) (hs k)).trans' ?_
      exact (Finset.single_le_sum (f := fun k => |C k n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 h)).trans (le_add_of_nonneg_left zero_le_one)
    · refine (le_mul_of_one_le_left (zero_le_one.trans (hs k)) hD).trans' ?_
      exact (Finset.single_le_sum (f := fun n => |C k n|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one)
  have h2 (n : ℕ) : HasSum (fun k => D n * (1 / 2 : ℝ) ^ k) (D n * 2) :=
    hasSum_geometric_two.mul_left _
  have h3 (k : ℕ) : ContDiff ℝ ∞ fun x => w k • χ k x := (hχ k).const_smul _
  have h4 (x : E) : Summable fun k => w k • χ k x := .of_norm_bounded (h2 0).summable fun k => by
    simpa using h1 0 k x
  refine ⟨fun x => ∑' k, w k • χ k x, contDiff_tsum (v := fun n k => D n * (1 / 2) ^ k) h3
    (fun n _ => (h2 n).summable) fun n k x _ => h1 n k x,
    fun N => ⟨fun n _ => ⟨D n * 2, fun x _ => ?_⟩⟩,
    fun x => tsum_nonneg fun k => mul_nonneg (hw k).le (hχ0 k x), fun x hx => ?_, fun η hη => ?_⟩
  · rw [mul_one, iteratedFDeriv_tsum (N := ⊤) h3 (fun n _ => (h2 n).summable)
      (fun n k x _ => h1 n k x) le_top]
    exact tsum_of_norm_bounded (h2 n) fun k => h1 n k x
  · simp [hχS _ x hx]
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
    refine ⟨w k, hw k, fun x hx => not_le.1 fun h => hx.not_ge ?_⟩
    refine ((h4 x).le_tsum k fun j _ => mul_nonneg (hw j).le (hχ0 j x)).trans' ?_
    rw [hχ1 k x (hk.le.trans h), smul_eq_mul, mul_one]
