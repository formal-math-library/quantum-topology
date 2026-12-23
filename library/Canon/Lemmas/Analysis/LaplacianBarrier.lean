/-
Local comparison for the Laplacian with a barrier.
-/
import Canon.Lemmas.Analysis.LaplacianGradient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Local comparison with a barrier

Let `m ≥ 0` be a function on a Euclidean space. A barrier for `m - Δ` is a bounded function `b` for
which `m b - Δ b` is bounded below. It need not exist where `m` vanishes on large sets. With a
barrier a function on a ball is at the centre bounded by its image and by an exponentially small
multiple of its size on the ball.

## Main results

* `LaplacianDecay.laplacian_mul`: the Laplacian of a product of functions.
* `LaplacianDecay.exists_le_of_barrier`: the comparison.
-/

open Filter InnerProductSpace Laplacian Metric Module Set
open scoped ContDiff Topology

noncomputable section

namespace LaplacianDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of a product of functions. -/
theorem laplacian_mul {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    Δ (fun y => f y * g y) x = f x * Δ g x + g x * Δ f x + 2 * ∑ i,
      fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ g x (stdOrthonormalBasis ℝ E i) := by
  have h1 (f : E → ℝ) (hf : ContDiff ℝ 2 f) (y : E) : HasFDerivAt f (fderiv ℝ f y) y :=
    (hf.differentiable two_ne_zero y).hasFDerivAt
  have h2 (f : E → ℝ) (hf : ContDiff ℝ 2 f) (y : E) :
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y).hasFDerivAt
  have h3 : fderiv ℝ (fun y => f y * g y) = fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    funext fun y => ((h1 f hf y).fun_mul (h1 g hg y)).fderiv
  have h4 := ((h1 f hf x).fun_smul (h2 g hg x)).fun_add ((h1 g hg x).fun_smul (h2 f hf x))
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), laplacian_eq_sum (stdOrthonormalBasis ℝ E) g,
    laplacian_eq_sum (stdOrthonormalBasis ℝ E) f, h3, h4.fderiv, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- A function that grows exponentially and is close to an eigenfunction of the Laplacian. -/
private theorem exists_weight (x₀ : E) {c : ℝ} (hc : 0 ≤ c) : ∃ φ : E → ℝ, ContDiff ℝ 2 φ ∧
    φ x₀ = finrank ℝ E + 1 ∧ ∀ x, 0 < φ x ∧ ‖fderiv ℝ φ x‖ ≤ c * φ x ∧ Δ φ x ≤ c ^ 2 * φ x ∧
      Real.exp (c * ‖x - x₀‖ / (finrank ℝ E + 1)) ≤ 2 * φ x := by
  let e := stdOrthonormalBasis ℝ E
  let l (i : Fin (finrank ℝ E)) (x : E) : ℝ := c * inner ℝ (e i) (x - x₀)
  have hl (i : Fin (finrank ℝ E)) (x : E) : HasFDerivAt (l i) (c • innerSL ℝ (e i)) x :=
    (((innerSL ℝ (e i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀))).const_mul c
  have h1 (x : E) : HasFDerivAt (fun x => ∑ i, Real.cosh (l i x) + 1)
      (∑ i, Real.sinh (l i x) • c • innerSL ℝ (e i)) x :=
    (HasFDerivAt.fun_sum fun i _ => (hl i x).cosh).add_const 1
  have h2 (x : E) : HasFDerivAt (fun x => ∑ i, Real.sinh (l i x) • c • innerSL ℝ (e i))
      (∑ i, (Real.cosh (l i x) • c • innerSL ℝ (e i)).smulRight (c • innerSL ℝ (e i))) x :=
    HasFDerivAt.fun_sum fun i _ =>
      HasFDerivAt.smul_const (F := E →L[ℝ] ℝ) (hl i x).sinh (c • innerSL ℝ (e i))
  have h3 : fderiv ℝ (fun x => ∑ i, Real.cosh (l i x) + 1) =
      fun x => ∑ i, Real.sinh (l i x) • c • innerSL ℝ (e i) := funext fun x => (h1 x).fderiv
  have h0 (x : E) : 0 ≤ ∑ i, Real.cosh (l i x) := Finset.sum_nonneg fun i _ => (Real.cosh_pos _).le
  refine ⟨fun x => ∑ i, Real.cosh (l i x) + 1, ?_, by simp [l], fun x =>
    ⟨add_pos_of_nonneg_of_pos (h0 x) one_pos, ?_, ?_, ?_⟩⟩
  · exact (ContDiff.sum fun i _ => Real.contDiff_cosh.comp (contDiff_const.mul
      ((innerSL ℝ (e i)).contDiff.comp (contDiff_id.sub contDiff_const)))).add contDiff_const
  · rw [(h1 x).fderiv, mul_add, Finset.mul_sum]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans (le_add_of_nonneg_right (by positivity))
    rw [norm_smul, norm_smul, innerSL_apply_norm, e.norm_eq_one, mul_one, Real.norm_of_nonneg hc,
      mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [Real.norm_eq_abs, Real.abs_sinh, ← Real.cosh_abs]
    exact (Real.sinh_lt_cosh _).le
  · rw [laplacian_eq_sum e, h3, (h2 x).fderiv]
    have h4 : ∑ j, (∑ i, (Real.cosh (l i x) • c • innerSL ℝ (e i)).smulRight (c • innerSL ℝ (e i)))
        (e j) (e j) = c ^ 2 * ∑ i, Real.cosh (l i x) := by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coe_innerSL_apply,
        OrthonormalBasis.inner_eq_ite, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, inner_self_eq_norm_sq_to_K,
        OrthonormalBasis.norm_eq_one, RCLike.ofReal_real_eq_id, id_eq, one_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sq_nonneg c)
  · obtain h4 | h4 := (norm_nonneg (x - x₀)).eq_or_lt
    · rw [← h4, mul_zero, zero_div, Real.exp_zero]
      linarith [h0 x]
    obtain ⟨i, hi⟩ : ∃ i, ‖x - x₀‖ / (finrank ℝ E + 1) ≤ |inner ℝ (e i) (x - x₀)| := by
      by_contra! hlt
      have h5 : ‖∑ i, inner ℝ (e i) (x - x₀) • e i‖ ≤
          ∑ _i : Fin (finrank ℝ E), ‖x - x₀‖ / (finrank ℝ E + 1) :=
        norm_sum_le_of_le _ fun i _ => by
          rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs]
          exact (hlt i).le
      rw [e.sum_repr', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_assoc', le_div_iff₀ (by positivity)] at h5
      linarith
    have h5 : Real.exp (c * ‖x - x₀‖ / (finrank ℝ E + 1)) ≤ 2 * Real.cosh (l i x) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
      refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_abs_le (l i x))
      rw [mul_div_assoc, abs_mul, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hi hc
    linarith [Finset.single_le_sum (fun i _ => (Real.cosh_pos (l i x)).le) (Finset.mem_univ i)]

variable (E) in
/-- **Local comparison**: for an operator `m - Δ` with a barrier, functions on a ball are at the
centre bounded by their images and an exponentially small multiple of their size. -/
theorem exists_le_of_barrier (B : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {b m u : E → ℝ} {x₀ : E}
    {R M η : ℝ}, ContDiff ℝ 2 b → (∀ x, 1 ≤ b x ∧ b x ≤ B ∧ ‖fderiv ℝ b x‖ ≤ B) →
      (∀ x, 0 ≤ m x ∧ 1 ≤ m x * b x - Δ b x) → 0 < R → 0 ≤ M → 0 ≤ η →
        (∀ x ∈ closedBall x₀ R, ContDiffAt ℝ 2 u x ∧ u x ≤ M) →
          (∀ x ∈ ball x₀ R, 0 < u x → m x * u x ≤ Δ u x + η) →
            u x₀ ≤ C * (η + M * Real.exp (-(c * R))) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨k, hk, hk1, hkB⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧ (k ^ 2 + 2 * n * k) * |B| ≤ 1 := by
    obtain ⟨k, hk, hkB⟩ := exists_pos_mul_lt one_pos ((1 + 2 * n) * |B|)
    have h1 : 0 < min 1 k := lt_min one_pos hk
    refine ⟨min 1 k, h1, min_le_left _ _, le_trans ?_ hkB.le⟩
    have h2 := pow_le_of_le_one h1.le (min_le_left 1 k) two_ne_zero
    have h3 : min 1 k ^ 2 + 2 * n * min 1 k ≤ (1 + 2 * n) * k := by
      have h4 := mul_le_mul_of_nonneg_left (min_le_right 1 k) (by positivity : 0 ≤ 1 + 2 * n)
      linarith
    exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg B)).trans_eq (mul_right_comm _ _ _)
  refine ⟨k / (n + 1), 2 * (n + 1) * |B|, by positivity, by positivity,
    fun {b m u x₀ R M η} hb hbB hm hR hM hη hu huΔ => ?_⟩
  obtain ⟨φ, hφ, hφ0, hφx⟩ := exists_weight x₀ hk.le
  by_contra! hlt
  obtain ⟨ε, hε, hεC⟩ := exists_pos_mul_lt (sub_pos.2 hlt) (2 * (n + 1) * |B|)
  set T := 2 * M * Real.exp (-(k / (n + 1) * R)) with hT
  have hT0 : 0 ≤ T := by positivity
  let f (x : E) : ℝ := η + ε + T * φ x
  have hf : ContDiff ℝ 2 f := contDiff_const.add (contDiff_const.mul hφ)
  have hv : ContDiff ℝ 2 fun x => f x * b x := hf.mul hb
  have hf0 (x : E) : 0 < f x := by
    have h1 := (hφx x).1
    positivity
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩
    (f := fun x => u x - f x * b x) fun x hx =>
      ((hu x hx).1.continuousAt.sub hv.continuous.continuousAt).continuousWithinAt
  have h1 : 0 < u y - f y * b y := by
    refine lt_of_lt_of_le (sub_pos.2 ?_) (hmax (mem_closedBall_self hR.le))
    have h2 : f x₀ * b x₀ ≤ f x₀ * |B| :=
      mul_le_mul_of_nonneg_left ((hbB x₀).2.1.trans (le_abs_self B)) (hf0 x₀).le
    have h3 : f x₀ ≤ 2 * (n + 1) * (η + ε + M * Real.exp (-(k / (n + 1) * R))) := by
      have h4 : 0 ≤ (2 * n + 1) * (η + ε) := by positivity
      simp only [f, hφ0, hT]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg B)
    linarith
  have hfB (x : E) : f x ≤ f x * b x := le_mul_of_one_le_right (hf0 x).le (hbB x).1
  obtain hy1 | hy1 := (mem_closedBall_iff_norm.1 hy).eq_or_lt
  · have h2 := (hφx y).2.2.2
    rw [hy1, mul_div_right_comm] at h2
    have h3 : M ≤ T * φ y := by
      have h4 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ M * Real.exp (-(k / (n + 1) * R)))
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4
      exact h4.trans_eq (by rw [hT]; ring)
    have h4 : M ≤ f y := h3.trans (le_add_of_nonneg_left (by positivity))
    linarith [hfB y, (hu y hy).2]
  have h2 : IsLocalMax (u - fun x => f x * b x) y := hmax.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hy1)) ball_subset_closedBall)
  replace h2 := h2.laplacian_nonpos ((hu y hy).1.sub hv.contDiffAt)
  have h3 : Δ f y = T * Δ φ y := by
    refine (contDiffAt_const.laplacian_add (hφ.contDiffAt.const_smul T)).trans ?_
    rw [laplacian_const, Pi.zero_apply, zero_add]
    exact laplacian_smul T hφ.contDiffAt
  have h4 : fderiv ℝ f y = T • fderiv ℝ φ y :=
    (((hφ.differentiable two_ne_zero y).hasFDerivAt.const_mul T).const_add (η + ε)).fderiv
  rw [(hu y hy).1.laplacian_sub hv.contDiffAt, laplacian_mul hf hb, h3, h4] at h2
  obtain ⟨h5, h6, h7, -⟩ := hφx y
  have h8 : ∑ i, (T • fderiv ℝ φ y) (stdOrthonormalBasis ℝ E i) *
      fderiv ℝ b y (stdOrthonormalBasis ℝ E i) ≤ n * (T * φ y * k * |B|) := by
    have h9 (g : E → ℝ) (i : Fin (finrank ℝ E)) :
        |fderiv ℝ g y (stdOrthonormalBasis ℝ E i)| ≤ ‖fderiv ℝ g y‖ :=
      ((fderiv ℝ g y).le_opNorm _).trans_eq (by rw [OrthonormalBasis.norm_eq_one, mul_one])
    refine (Finset.sum_le_card_nsmul _ _ (T * φ y * k * |B|) fun i _ => ?_).trans_eq (by simp [n])
    refine (le_abs_self _).trans ?_
    rw [smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hT0]
    refine mul_le_mul ?_ ((h9 b i).trans ((hbB y).2.2.trans (le_abs_self B))) (abs_nonneg _)
      (by positivity)
    exact (mul_le_mul_of_nonneg_left ((h9 φ i).trans h6) hT0).trans_eq (by ring)
  have h9 := huΔ y (mem_ball_iff_norm.2 hy1) (by linarith [hf0 y, hfB y])
  have h10 := mul_le_mul_of_nonneg_left (hm y).2 (hf0 y).le
  have h11 := mul_nonneg (hm y).1 h1.le
  have h12 : b y * (T * Δ φ y) ≤ |B| * (T * (k ^ 2 * φ y)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hT0)
      (zero_le_one.trans (hbB y).1)).trans (mul_le_mul_of_nonneg_right
        ((hbB y).2.1.trans (le_abs_self B)) (by positivity))
  have h13 := mul_le_mul_of_nonneg_left hkB (by positivity : 0 ≤ T * φ y)
  have h14 : f y = η + ε + T * φ y := rfl
  linarith

end LaplacianDecay
