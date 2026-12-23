/-
Solutions of linear equations which grow slowly decay if the right side does.
-/
import Canon.Lemmas.Analysis.ExponentialIntegrable
import Canon.Lemmas.Analysis.SemilinearFlow.Duhamel
import Canon.Lemmas.Analysis.SemilinearFlow.SecondOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Rate
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.TimeIntegral

/-!
# Solutions which grow slowly

Let `T` be a symmetric operator with discrete spectrum.  On the complement of its kernel a solution
of `v' = s T v + f`, whose coefficients grow at most linearly in both directions of the time, decays
exponentially in every order, if `f` does.  The same is true for the equation `v'' = T² v + f`,
which is a system of two such equations.

## Main results

* `SemilinearFlow.norm_le_exp_of_growth`: the bound for diagonal operators.
* `SemilinearFlow.exists_norm_embed_le_of_growth`, `SemilinearFlow.exists_norm_embed_le_exp`: the
  equation of first order.
* `SemilinearFlow.exists_norm_embed_le_sq`, `SemilinearFlow.exists_norm_embed_le_exp_sq`: the
  equation of second order.
* `SemilinearFlow.exists_tendsto_embed`: the limits of paths whose velocity decays.
* `SemilinearFlow.exists_norm_embed_sub_le_exp`: the rate of convergence.
-/

open Filter Set Topology UniformSpace Module MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

/-- Solutions without slow coordinates, whose coordinates grow slowly, decay if the right side
does. -/
theorem norm_le_exp_of_growth {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {μ δ C : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ) (hδμ : 2 * δ ≤ μ)
    {f v : ℝ → H} (hf : Continuous f) (h : IsSolution b lam f v)
    (h0 : ∀ k, |lam k| < μ → ∀ t, ⟪b k, v t⟫ = 0)
    (hg : ∀ k, ∃ B, ∀ t, |⟪b k, v t⟫| ≤ B * (1 + |t|))
    (hC : ∀ t, ‖f t‖ ≤ C * Real.exp (-δ * |t|)) (t : ℝ) :
    ‖v t‖ ≤ 4 / μ * C * Real.exp (-δ * |t|) := by
  classical
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  choose B hB using hg
  refine norm_le_of_sum_sq_le (b := b) (by positivity) fun F => ?_
  rw [← norm_sq_sum_smul (b := b), ← cut_apply]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  set A := ∑ k ∈ F, B k
  have hw (s : ℝ) : ‖cut b F (v s)‖ ≤ A * (1 + |s|) := by
    rw [cut_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, b.orthonormal.1 k, mul_one]
    exact hB k s
  have hcut (s : ℝ) : ‖cut b F (f s)‖ ≤ C * Real.exp (-δ * |s|) := by
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) (hC s)
    rw [cut_apply, norm_sq_sum_smul]
    exact sum_inner_sq_le F (f s)
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hw 0)
  have hsol : IsSolution b lam (fun s => cut b F (f s)) fun s => cut b F (v s) := fun k s => by
    simp only [inner_cut]
    split_ifs with hk
    · exact h k s
    · simpa using hasDerivAt_const s (0 : ℝ)
  have h1 (r : ℝ) (hr : 0 ≤ r) : ‖cut b F (v t)‖ ≤
      2 * A * ((1 + |t|) * Real.exp (-μ * r) + r ^ (1 : ℝ) * Real.exp (-μ * r)) +
        4 / μ * C * Real.exp (-δ * |t|) := by
    have h2 := norm_le_window (by fun_prop) hsol (μ := μ) (t := t) (C := 0) hr fun G hG => by
      rw [cut_apply, Finset.sum_eq_zero fun k hk => by
        rw [inner_cut, h0 k (hG k hk), ite_self, zero_smul], norm_zero]
    have h3 : ∫ s in (t - r)..(t + r), Real.exp (-μ * |s - t|) * ‖cut b F (f s)‖ ≤
        ∫ s in (t - r)..(t + r), C * Real.exp (-δ * |t|) * Real.exp (-(μ / 2) * |s - t|) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
      refine (mul_le_mul_of_nonneg_left (hcut s) (Real.exp_nonneg _)).trans ?_
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0
      have h4 : |t| - |s| ≤ |s - t| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub t s
      nlinarith [abs_nonneg (s - t)]
    have h4 := mul_le_mul_of_nonneg_left (integral_exp_neg_mul_abs_le (half_pos hμ) hr t)
      (by positivity : 0 ≤ C * Real.exp (-δ * |t|))
    have h5 : 2 / (μ / 2) = 4 / μ := by
      field_simp
      norm_num
    rw [intervalIntegral.integral_const_mul] at h3
    rw [h5] at h4
    have h6 (s : ℝ) (hs : |s| ≤ |t| + r) : ‖cut b F (v s)‖ ≤ A * (1 + |t| + r) :=
      (hw s).trans (mul_le_mul_of_nonneg_left (by linarith) hA)
    have h7 := mul_le_mul_of_nonneg_left (add_le_add
      (h6 (t - r) ((abs_sub t r).trans_eq (by rw [abs_of_nonneg hr])))
      (h6 (t + r) ((abs_add_le t r).trans_eq (by rw [abs_of_nonneg hr]))))
      (Real.exp_nonneg (-μ * r))
    rw [Real.rpow_one]
    linarith
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 μ hμ).const_mul (1 + |t|)).add
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 μ hμ)
  simp only [Real.rpow_zero, one_mul, mul_zero, add_zero] at h2
  have h3 := (h2.const_mul (2 * A)).add_const (4 / μ * C * Real.exp (-δ * |t|))
  rw [mul_zero, zero_add] at h3
  exact ge_of_tendsto h3 ((eventually_ge_atTop 0).mono h1)

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T}

/-- **Equations of first order**: solutions orthogonal to the kernel, whose coefficients grow
slowly, are bounded by the right side in each order. -/
theorem exists_norm_embed_le_of_growth (hT : SolvableOperator T) : ∃ μ > 0, ∀ {s : ℝ} {f v : ℝ → S}
    {n : ℕ}, s ≠ 0 → Continuous (fun t => hT.embed n (f t)) →
    (∀ t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (f t + s • T (v t))) t) →
    (∀ t z, T z = 0 → ⟪z, v t⟫ = 0) → (∀ z, ∃ B, ∀ t, |⟪z, v t⟫| ≤ B * (1 + |t|)) →
    ∀ {δ C : ℝ}, 0 ≤ δ → 2 * δ ≤ |s| * μ →
    (∀ t, ‖hT.embed n (f t)‖ ≤ C * Real.exp (-δ * |t|)) →
    ∀ t, ‖hT.embed n (v t)‖ ≤ 4 / (|s| * μ) * C * Real.exp (-δ * |t|) := by
  obtain ⟨ι, b, ev, lam, hb, heig, hfin, -⟩ := exists_scaleBasis hT
  obtain ⟨μ, hμ, hgap⟩ := exists_gap (lam := fun k => if lam k = 0 then 1 else lam k) (fun k => by
    split_ifs with h
    exacts [one_ne_zero, h]) fun N => by
      obtain ⟨F, hF⟩ := hfin (max N 1)
      refine ⟨F, fun k hk => ?_⟩
      have h1 := hF k hk
      rw [if_neg fun h => by
        rw [h, abs_zero] at h1
        linarith [le_max_right N 1]]
      exact (le_max_left _ _).trans h1
  refine ⟨μ, hμ, fun {s f v n} hs hf hv hk hg {δ C} hδ hδμ hC => ?_⟩
  have hin (k : ι) (x : S) : ⟪b k, hT.embed n x⟫ = ⟪(hT.shiftEquiv ^ n) (ev k), x⟫ := by
    rw [← hb, hT.embed_apply, Completion.inner_coe, hT.inner_shiftEquiv_pow]
  have hT' (k : ι) : T ((hT.shiftEquiv ^ n) (ev k)) = lam k • (hT.shiftEquiv ^ n) (ev k) := by
    rw [hT.apply_shiftEquiv_pow, heig, map_smul]
  have hs0 := abs_pos.2 hs
  refine norm_le_exp_of_growth (b := b) (lam := fun k => -(s * lam k)) (by positivity) hδ hδμ hf
    (fun k t => ?_) (fun k hk' t => ?_) (fun k => ?_) hC
  · refine ((hasDerivAt_const t (b k)).inner ℝ (hv t)).congr_deriv ?_
    rw [inner_zero_left, add_zero, map_add, map_smul, inner_add_right, real_inner_smul_right,
      hin k (T _), ← hT.isSymmetric, hT', real_inner_smul_left, hin k (v t)]
    ring
  · rw [hin]
    refine hk t _ ?_
    have h1 := hgap k
    split_ifs at h1 with h
    · rw [hT', h, zero_smul]
    · rw [abs_neg, abs_mul] at hk'
      exact absurd (lt_of_mul_lt_mul_left hk' hs0.le) h1.not_gt
  · simpa only [hin] using hg _

/-- **Equations of first order**: a solution orthogonal to the kernel, whose coefficients grow
slowly, decays exponentially in every order if the right side does. -/
theorem exists_norm_embed_le_exp {s : ℝ} (hs : s ≠ 0) {f v : ℝ → S}
    (hf : ∀ n, Continuous fun t => hT.embed n (f t))
    (hv : ∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (f t + s • T (v t))) t)
    (hk : ∀ t z, T z = 0 → ⟪z, v t⟫ = 0) (hg : ∀ z, ∃ B, ∀ t, |⟪z, v t⟫| ≤ B * (1 + |t|)) {δ : ℝ}
    (hδ : 0 < δ) (hC : ∀ n, ∃ C, ∀ t, ‖hT.embed n (f t)‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ μ > 0, ∀ n, ∃ C, ∀ t, ‖hT.embed n (v t)‖ ≤ C * Real.exp (-μ * |t|) := by
  obtain ⟨μ, hμ, h1⟩ := exists_norm_embed_le_of_growth hT
  have hs0 := abs_pos.2 hs
  refine ⟨min δ (|s| * μ / 2), lt_min hδ (by positivity), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hC n
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨_, h1 hs (hf n) (hv n) hk hg (le_min hδ.le (by positivity))
    (by linarith [min_le_right δ (|s| * μ / 2)]) fun t => (hC t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC0)⟩
  nlinarith [min_le_left δ (|s| * μ / 2), abs_nonneg t]

/-- If a function and its second derivative grow slowly, so does the first. -/
private theorem abs_deriv_le_of_growth {y y' y'' : ℝ → ℝ} (h1 : ∀ t, HasDerivAt y (y' t) t)
    (h2 : ∀ t, HasDerivAt y' (y'' t) t) {B D : ℝ} (hB : ∀ t, |y t| ≤ B * (1 + |t|))
    (hD : ∀ t, |y'' t| ≤ D * (1 + |t|)) (t : ℝ) : |y' t| ≤ (3 * B + 2 * D) * (1 + |t|) := by
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  obtain ⟨c, hc, h3⟩ := exists_hasDerivAt_eq_slope y y' (lt_add_one t)
    (fun s _ => (h1 s).continuousAt.continuousWithinAt) fun s _ => h1 s
  obtain ⟨d, hd, h4⟩ := exists_hasDerivAt_eq_slope y' y'' hc.1
    (fun s _ => (h2 s).continuousAt.continuousWithinAt) fun s _ => h2 s
  rw [add_sub_cancel_left, div_one] at h3
  rw [eq_div_iff (sub_pos.2 hc.1).ne'] at h4
  have h5 {s : ℝ} (hs : t ≤ s) (hs' : s ≤ t + 1) : 1 + |s| ≤ 2 * (1 + |t|) := by
    have h6 : |s| ≤ |t| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    linarith [abs_nonneg t]
  have h6 : |y' t| ≤ |y (t + 1)| + |y t| + |y'' d| := by
    have h7 : y' t = y (t + 1) - y t - y'' d * (c - t) := by linarith
    have h8 : |y'' d * (c - t)| ≤ |y'' d| := by
      rw [abs_mul, abs_of_pos (sub_pos.2 hc.1)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hc.2])
    rw [h7]
    linarith [abs_sub (y (t + 1) - y t) (y'' d * (c - t)), abs_sub (y (t + 1)) (y t)]
  have h7 := (hB (t + 1)).trans (mul_le_mul_of_nonneg_left (h5 (by linarith) le_rfl) hB0)
  have h8 := (hD d).trans (mul_le_mul_of_nonneg_left (h5 hd.1.le (by linarith [hd.2, hc.2])) hD0)
  linarith [hB t]

/-- **Equations of second order**: solutions orthogonal to the kernel, whose coefficients grow
slowly, are bounded by the right side in each order, and so are their velocities `w`. -/
theorem exists_norm_embed_le_sq (hT : SolvableOperator T) : ∃ μ > 0, ∀ n, ∃ C, 0 ≤ C ∧
    ∀ {f v w : ℝ → S}, Continuous (fun t => hT.embed (n + 1) (f t)) →
      (∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (w t)) t) →
      (∀ n t, HasDerivAt (fun r => hT.embed n (w r)) (hT.embed n (f t + T (T (v t)))) t) →
      (∀ t z, T z = 0 → ⟪z, v t⟫ = 0) → (∀ z, ∃ B, ∀ t, |⟪z, v t⟫| ≤ B * (1 + |t|)) →
      ∀ {δ B : ℝ}, 0 ≤ δ → 2 * δ ≤ μ →
        (∀ t, ‖hT.embed (n + 1) (f t)‖ ≤ B * Real.exp (-δ * |t|)) →
        ∀ t, ‖hT.embed (n + 1) (v t)‖ ≤ C * B * Real.exp (-δ * |t|) ∧
          ‖hT.embed n (w t)‖ ≤ C * B * Real.exp (-δ * |t|) := by
  obtain ⟨μ, hμ, h1⟩ := exists_norm_embed_le_of_growth hT
  refine ⟨μ, hμ, fun n => ?_⟩
  set L := SolvableOperator.scaleMap (hT.isScaleBounded_self n)
  set K := ‖hT.inclusion‖
  set N := 4 / μ
  have hN : 0 < N := by positivity
  refine ⟨N * N + (K * N + ‖L‖ * (N * N)), by positivity, fun {f v w} hf hv hw hk hg {δ B} hδ hδμ
    hB => ?_⟩
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  have hin {x : ℝ → S} {x' : S} {t : ℝ}
      (h : HasDerivAt (fun r => hT.embed 0 (x r)) (hT.embed 0 x') t) (z : S) :
      HasDerivAt (fun r => ⟪z, x r⟫) ⟪z, x'⟫ t := by
    have h1 := (hasDerivAt_const t (z : Completion S)).inner ℝ h
    simpa only [hT.embed_zero, Completion.inner_coe, inner_zero_left, add_zero] using h1
  have hT' (n : ℕ) (t : ℝ) :
      HasDerivAt (fun r => hT.embed n (T (v r))) (hT.embed n (T (w t))) t := by
    have h1 := (SolvableOperator.scaleMap (hT.isScaleBounded_self n)).hasFDerivAt.comp_hasDerivAt t
      (hv (n + 1) t)
    simpa only [Function.comp_def, SolvableOperator.scaleMap_embed] using h1
  have hp (n : ℕ) (t : ℝ) : HasDerivAt (fun r => hT.embed n (w r + T (v r)))
      (hT.embed n (f t + (1 : ℝ) • T (w t + T (v t)))) t := by
    simp only [map_add (hT.embed n) (w _)]
    refine ((hw n t).add (hT' n t)).congr_deriv ?_
    rw [← map_add, one_smul, map_add T]
    congr 1
    abel
  have he (t : ℝ) : Real.exp (-δ * |t|) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
  have h2 := h1 one_ne_zero hf (hp (n + 1)) (fun t z hz => by
    rw [inner_add_right, ← hT.isSymmetric, hz, inner_zero_left, add_zero]
    have h1 := hin (hv 0 t) z
    simp only [hk _ z hz] at h1
    exact h1.unique (hasDerivAt_const t 0)) (fun z => by
      obtain ⟨D, hD⟩ := hg z
      obtain ⟨D', hD'⟩ := hg (T (T z))
      obtain ⟨D₁, hD₁⟩ := hg (T z)
      set M := ‖hT.inclusion ^ (n + 1)‖
      refine ⟨3 * D + 2 * (‖z‖ * (M * B) + D') + D₁, fun t => ?_⟩
      have h1 := abs_deriv_le_of_growth (fun t => hin (hv 0 t) z) (fun t => hin (hw 0 t) z) hD
        (D := ‖z‖ * (M * B) + D') (fun t => ?_) t
      · rw [inner_add_right, ← hT.isSymmetric]
        linarith [abs_add_le ⟪z, w t⟫ ⟪T z, v t⟫, hD₁ t]
      · rw [inner_add_right, ← hT.isSymmetric, ← hT.isSymmetric, add_mul]
        refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) (hD' t))
        have h2 : ‖f t‖ ≤ M * B := by
          rw [← Completion.norm_coe, ← inclusion_pow_embed_self hT (n + 1)]
          refine ContinuousLinearMap.le_opNorm_of_le _ ((hB t).trans ?_)
          exact mul_le_of_le_one_right hB0 (he t)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (norm_nonneg z)
        exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])) hδ
    (by simpa using hδμ) hB
  have h3 := h1 (s := -1) (f := fun t => w t + T (v t)) (n := n + 1) (by norm_num)
    (continuous_iff_continuousAt.2 fun t => (hp (n + 1) t).continuousAt) (fun t => by
      rw [neg_one_smul, add_neg_cancel_right]
      exact hv (n + 1) t) hk hg hδ (by simpa using hδμ) h2
  simp only [abs_one, abs_neg, one_mul] at h2 h3
  intro t
  have h4 : ‖hT.embed n (w t + T (v t))‖ ≤ K * (N * B * Real.exp (-δ * |t|)) := by
    rw [← hT.inclusion_embed]
    exact ContinuousLinearMap.le_opNorm_of_le _ (h2 t)
  have h5 : ‖hT.embed n (T (v t))‖ ≤ ‖L‖ * (N * (N * B) * Real.exp (-δ * |t|)) := by
    rw [← SolvableOperator.scaleMap_embed (hT.isScaleBounded_self n)]
    exact L.le_opNorm_of_le (h3 t)
  have h6 : ‖hT.embed n (w t)‖ ≤ ‖hT.embed n (w t + T (v t))‖ + ‖hT.embed n (T (v t))‖ := by
    rw [← add_sub_cancel_right (w t) (T (v t)), map_sub, add_sub_cancel_right]
    exact norm_sub_le _ _
  have h7 : 0 ≤ (K * N + ‖L‖ * (N * N)) * B * Real.exp (-δ * |t|) := by positivity
  have h8 : 0 ≤ N * N * B * Real.exp (-δ * |t|) := by positivity
  constructor <;> linarith [h3 t]

/-- **Equations of second order**: a solution orthogonal to the kernel, whose coefficients grow
slowly, decays exponentially in every order if the right side does. -/
theorem exists_norm_embed_le_exp_sq {f v w : ℝ → S} (hf : ∀ n, Continuous fun t => hT.embed n (f t))
    (hv : ∀ n t, HasDerivAt (fun r => hT.embed n (v r)) (hT.embed n (w t)) t)
    (hw : ∀ n t, HasDerivAt (fun r => hT.embed n (w r)) (hT.embed n (f t + T (T (v t)))) t)
    (hk : ∀ t z, T z = 0 → ⟪z, v t⟫ = 0) (hg : ∀ z, ∃ B, ∀ t, |⟪z, v t⟫| ≤ B * (1 + |t|)) {δ : ℝ}
    (hδ : 0 < δ) (hC : ∀ n, ∃ C, ∀ t, ‖hT.embed n (f t)‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ μ > 0, ∀ n, ∃ C, ∀ t, ‖hT.embed n (v t)‖ ≤ C * Real.exp (-μ * |t|) ∧
      ‖hT.embed n (w t)‖ ≤ C * Real.exp (-μ * |t|) := by
  obtain ⟨μ, hμ, h1⟩ := exists_norm_embed_le_sq hT
  refine ⟨min δ (μ / 2), lt_min hδ (half_pos hμ), fun n => ?_⟩
  obtain ⟨C, hC0, h2⟩ := h1 n
  obtain ⟨B, hB⟩ := hC (n + 1)
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 0)
  have h3 := h2 (hf (n + 1)) hv hw hk hg (δ := min δ (μ / 2)) (B := B)
    (le_min hδ.le (half_pos hμ).le) (by linarith [min_le_right δ (μ / 2)]) fun t => by
      refine (hB t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB0)
      nlinarith [min_le_left δ (μ / 2), abs_nonneg t]
  refine ⟨max ‖hT.inclusion‖ 1 * (C * B), fun t => ⟨?_, (h3 t).2.trans ?_⟩⟩
  · rw [← hT.inclusion_embed, mul_assoc]
    exact (ContinuousLinearMap.le_opNorm_of_le _ (h3 t).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [mul_assoc (max _ _)]
    exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)

/-- **Paths whose velocity decays** exponentially in every order converge at both ends. -/
theorem exists_tendsto_embed (hc : FurtherProofs.InstantonKnot.HasSmoothCore hT) {p w : ℝ → S}
    (hw : ∀ n, Continuous fun t => hT.embed n (w t))
    (hp : ∀ n t, HasDerivAt (fun r => hT.embed n (p r)) (hT.embed n (w t)) t) {μ : ℝ} (hμ : 0 < μ)
    (hC : ∀ n, ∃ C, ∀ t, ‖hT.embed n (w t)‖ ≤ C * Real.exp (-μ * |t|)) : ∃ x x', ∀ n,
      Tendsto (fun t => hT.embed n (p t)) atBot (𝓝 (hT.embed n x)) ∧
        Tendsto (fun t => hT.embed n (p t)) atTop (𝓝 (hT.embed n x')) := by
  have hi (n : ℕ) : Integrable fun t => hT.embed n (w t) := by
    obtain ⟨C, hC⟩ := hC n
    exact ((integrable_exp_neg_abs_time hμ).const_mul C).mono' (hw n).aestronglyMeasurable
      (ae_of_all _ hC)
  have key {l : Filter ℝ} [l.NeBot] {L : ℕ → Completion S}
      (h : ∀ n, Tendsto (fun t => hT.embed n (p t)) l (𝓝 (L n))) :
      ∃ x, ∀ n, Tendsto (fun t => hT.embed n (p t)) l (𝓝 (hT.embed n x)) := by
    have h1 (n : ℕ) : (hT.inclusion ^ n) (L n) = L 0 := by
      have h2 := ((hT.inclusion ^ n).continuous.tendsto _).comp (h n)
      simp only [Function.comp_def, inclusion_pow_embed_self] at h2
      exact tendsto_nhds_unique h2 (h 0)
    obtain ⟨x, hx⟩ := hc (L 0) fun n => ⟨L n, h1 n⟩
    refine ⟨x, fun n => ?_⟩
    rw [hT.injective_inclusion_pow n (((inclusion_pow_embed_self hT n x).trans hx).trans
      (h1 n).symm)]
    exact h n
  obtain ⟨x, hx⟩ := key fun n => tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun t _ => hp n t) (hi n).integrableOn
  obtain ⟨x', hx'⟩ := key fun n => tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun t _ => hp n t) (hi n).integrableOn
  exact ⟨x, x', fun n => ⟨hx n, hx' n⟩⟩

/-- **The rate of convergence**: a path which converges in every order does so exponentially, if its
velocity decays exponentially in order zero. -/
theorem exists_norm_embed_sub_le_exp {p w : ℝ → S} {x x' : S}
    (hp : ∀ t, HasDerivAt (fun r => hT.embed 0 (p r)) (hT.embed 0 (w t)) t) {μ C : ℝ} (hμ : 0 < μ)
    (hC : ∀ t, ‖w t‖ ≤ C * Real.exp (-μ * |t|)) (hc : ∀ n, Continuous fun t => hT.embed n (p t))
    (h : ∀ n, Tendsto (fun t => hT.embed n (p t)) atBot (𝓝 (hT.embed n x)) ∧
      Tendsto (fun t => hT.embed n (p t)) atTop (𝓝 (hT.embed n x'))) :
    ∃ ν > 0, ∀ n, ∃ C, ∀ t,
      (t ≤ 0 → ‖hT.embed n (p t) - hT.embed n x‖ ≤ C * Real.exp (-ν * |t|)) ∧
        (0 ≤ t → ‖hT.embed n (p t) - hT.embed n x'‖ ≤ C * Real.exp (-ν * |t|)) := by
  have h0 (x : S) : ‖hT.embed 0 x‖ = ‖x‖ := by rw [hT.embed_zero, Completion.norm_coe]
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine ⟨μ / 2, half_pos hμ, fun n => ?_⟩
  obtain ⟨K, hK, hpK⟩ := FurtherProofs.MonopoleKnot.exists_isCompact_of_tendsto (hc (2 * n))
    (h (2 * n)).1 (h (2 * n)).2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hpK 0))
  have key (y : S) : ∃ D, ∀ t, ‖hT.embed 0 (p t) - hT.embed 0 y‖ ≤ C / μ * Real.exp (-μ * |t|) →
      ‖hT.embed n (p t) - hT.embed n y‖ ≤ D * Real.exp (-(μ / 2) * |t|) := by
    refine ⟨√(C / μ * (M + ‖hT.embed (2 * n) y‖)), fun t ht => ?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
      ← map_sub, ← Real.exp_nat_mul]
    rw [← map_sub, h0] at ht
    have h1 : ‖hT.embed (2 * n) (p t - y)‖ ≤ M + ‖hT.embed (2 * n) y‖ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add_left (hM _ (hpK t)) _)
    refine (FurtherProofs.InstantonKnot.norm_embed_sq_le n _).trans
      ((mul_le_mul ht h1 (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [show ((2 : ℕ) : ℝ) * (-(μ / 2) * |t|) = -μ * |t| by push_cast; ring]
    ring
  obtain ⟨D, hD⟩ := key x
  obtain ⟨D', hD'⟩ := key x'
  refine ⟨max D D', fun t => ⟨fun ht => (hD t ?_).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.exp_nonneg _)), fun ht => (hD' t ?_).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_nonneg _))⟩⟩
  · have h1 := FurtherProofs.MonopoleKnot.norm_sub_le_exp (f := fun t => hT.embed 0 (p (-t))) hμ
      (fun t => (hp (-t)).scomp t (hasDerivAt_neg t)) (fun t ht => by
        have h2 := hC (-t)
        rw [abs_neg, abs_of_nonneg ht, ← h0] at h2
        simpa using h2) ((h 0).1.comp tendsto_neg_atTop_atBot) (neg_nonneg.2 ht)
    rwa [neg_neg, ← abs_of_nonpos ht] at h1
  · have h1 := FurtherProofs.MonopoleKnot.norm_sub_le_exp hμ hp (fun t ht => by
      have h2 := hC t
      rwa [abs_of_nonneg ht, ← h0] at h2) (h 0).2 ht
    rwa [abs_of_nonneg ht]

end SemilinearFlow
