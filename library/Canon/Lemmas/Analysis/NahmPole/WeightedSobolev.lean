/-
Density of test functions in the weighted Sobolev classes of first order at a pole.
-/
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate
import Canon.Lemmas.Analysis.NahmPole.SmoothApproximation

/-!
# Test functions in the weighted classes of first order

On `t > 0` let `u` vanish outside a compact set and have weak derivatives `g o`, with
`t ^ (s - 1) u` and `t ^ s g o` square integrable.  The cut-off at `t ≈ 1 / n` changes `g o` by
`(∂χ) u`, bounded by a multiple of `t⁻¹ u` and supported in `t ≤ 2 / n`, so the cut-off functions
converge in both norms; on their compact supports in `t > 0` all weights are bounded and
mollification gives smooth functions with compact support in `t > 0`.

## Main definitions

* `NahmPole.weighted t s u`: the function `t ^ s u` on `t > 0`, extended by zero.

## Main results

* `NahmPole.exists_seq_tendsto_weighted`: test functions are dense.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The function `t ^ s u` on `t > 0`, extended by zero. -/
def weighted (t : E →L[ℝ] ℝ) (s : ℝ) (u : E → F) : E → F :=
  {x | 0 < t x}.indicator fun x => t x ^ s • u x

/-- Weighting is additive. -/
theorem weighted_sub (t : E →L[ℝ] ℝ) (s : ℝ) (u w : E → F) :
    weighted t s (fun x => u x - w x) = fun x => weighted t s u x - weighted t s w x := by
  funext x
  by_cases hx : 0 < t x <;> simp [weighted, hx, smul_sub]

/-- The norm of a weighted value. -/
theorem norm_weighted {t : E →L[ℝ] ℝ} (s : ℝ) (u : E → F) {x : E} (hx : 0 < t x) :
    ‖weighted t s u x‖ = t x ^ s * ‖u x‖ := by
  simp [weighted, hx, norm_smul, abs_of_pos (Real.rpow_pos_of_pos hx s)]

/-- Outside `t > 0` weighted functions vanish. -/
theorem weighted_of_not_pos {t : E →L[ℝ] ℝ} (s : ℝ) (u : E → F) {x : E} (hx : ¬0 < t x) :
    weighted t s u x = 0 :=
  indicator_of_notMem (show x ∉ {x | 0 < t x} from hx) _

/-- Weighted functions vanish with the function. -/
theorem weighted_eq_zero (t : E →L[ℝ] ℝ) (s : ℝ) {u : E → F} {x : E} (hx : u x = 0) :
    weighted t s u x = 0 := by
  by_cases h : 0 < t x
  · simp [weighted, h, hx]
  · exact weighted_of_not_pos s u h

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Square integrability of a weighted function is measurability and finiteness of the integral
of weighted squares over `t > 0`. -/
theorem memLp_weighted (t : E →L[ℝ] ℝ) (s : ℝ) {u : E → F}
    (hm : AEStronglyMeasurable u (μ.restrict {x | 0 < t x}))
    (hi : IntegrableOn (fun x => t x ^ (2 * s) * ‖u x‖ ^ 2) {x | 0 < t x} μ) :
    MemLp (weighted t s u) 2 μ := by
  have hS : MeasurableSet {x | 0 < t x} := (isOpen_lt continuous_const t.continuous).measurableSet
  have hw : AEStronglyMeasurable (weighted t s u) μ :=
    (aestronglyMeasurable_indicator_iff hS).2 (((t.continuous.continuousOn.rpow_const
      fun x hx => Or.inl (ne_of_gt hx)).aestronglyMeasurable hS).smul hm)
  refine (memLp_two_iff_integrable_sq_norm hw).2 ((integrable_indicator_iff hS).2 hi |>.congr
    (ae_of_all _ fun x => ?_))
  by_cases hx : 0 < t x
  · simp only [indicator_of_mem (show x ∈ {x | 0 < t x} from hx), norm_weighted s u hx, mul_pow]
    rw [← Real.rpow_natCast (t x ^ s) 2, ← Real.rpow_mul hx.le, mul_comm s]
    norm_num
  · simp [weighted_of_not_pos s u hx, indicator_of_notMem (show x ∉ {x | 0 < t x} from hx)]

/-- A weighted function has a square integrable restriction to each compact set in `t > 0`,
also after multiplication by a continuous function that vanishes outside. -/
theorem memLp_smul_of_weighted {t : E →L[ℝ] ℝ} {s : ℝ} {u : E → F}
    (hu : MemLp (weighted t s u) 2 μ) {φ : E → ℝ} (hφ : Continuous φ) {L : Set E}
    (hL : IsCompact L) (hLt : ∀ x ∈ L, 0 < t x) (h0 : ∀ x ∉ L, φ x • u x = 0) :
    MemLp (fun x => φ x • u x) 2 μ := by
  have hc : ContinuousOn (fun x => φ x * t x ^ (-s)) L :=
    hφ.continuousOn.mul (t.continuous.continuousOn.rpow_const fun x hx => Or.inl (hLt x hx).ne')
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hc
  have heq : (fun x => φ x • u x) =
      fun x => L.indicator (fun x => φ x * t x ^ (-s)) x • weighted t s u x := by
    funext x
    by_cases hx : x ∈ L
    · simp [indicator_of_mem hx, weighted, hLt x hx, smul_smul, mul_assoc,
        ← Real.rpow_add (hLt x hx)]
    · simp [indicator_of_notMem hx, h0 x hx]
  rw [heq]
  refine hu.of_le_mul (c := |M|) (((aestronglyMeasurable_indicator_iff hL.measurableSet).2
    (hc.aestronglyMeasurable hL.measurableSet)).smul hu.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hx : x ∈ L
  · simpa [indicator_of_mem hx] using (hM x hx).trans (le_abs_self M)
  · simp [indicator_of_notMem hx]

/-- On a compact set in `t > 0` all weights are bounded. -/
theorem exists_weighted_bound {t : E →L[ℝ] ℝ} {L : Set E} (hL : IsCompact L)
    (hLt : ∀ x ∈ L, 0 < t x) (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : E → F, MemLp p 2 μ → (∀ x ∉ L, p x = 0) →
      MemLp (weighted t s p) 2 μ ∧ ∫ x, ‖weighted t s p x‖ ^ 2 ∂μ ≤ M * ∫ x, ‖p x‖ ^ 2 ∂μ := by
  have hc : ContinuousOn (fun x => t x ^ s) L :=
    t.continuous.continuousOn.rpow_const fun x hx => Or.inl (hLt x hx).ne'
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hc
  refine ⟨M ^ 2, sq_nonneg _, fun p hp hp0 => ?_⟩
  have heq : weighted t s p = fun x => L.indicator (fun x => t x ^ s) x • p x := by
    funext x
    by_cases hx : x ∈ L
    · simp [indicator_of_mem hx, weighted, hLt x hx]
    · simp [weighted_eq_zero t s (hp0 x hx), hp0 x hx]
  have hle : ∀ x, ‖weighted t s p x‖ ≤ |M| * ‖p x‖ := fun x => by
    rw [heq, norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hx : x ∈ L
    · simpa [indicator_of_mem hx] using (hM x hx).trans (le_abs_self M)
    · simp [indicator_of_notMem hx]
  have hmem : MemLp (weighted t s p) 2 μ := by
    refine hp.of_le_mul ?_ (ae_of_all _ hle)
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff hL.measurableSet).2
      (hc.aestronglyMeasurable hL.measurableSet)).smul hp.aestronglyMeasurable
  refine ⟨hmem, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono hmem.norm.integrable_sq (hp.norm.integrable_sq.const_mul _) fun x => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (hle x) 2).trans_eq (by rw [mul_pow, sq_abs])

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Multiplication by a smooth function with support in `t > 0` turns weak derivatives on `t > 0`
into weak derivatives on the whole space. -/
theorem hasWeakDeriv_smul_cutoff {t : E →L[ℝ] ℝ} {u g : E → F} {w : E}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχS : tsupport χ ⊆ {x | 0 < t x})
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {x | 0 < t x} →
      ∫ x, ⟪fderiv ℝ ψ x w, u x⟫ ∂μ = -∫ x, ⟪ψ x, g x⟫ ∂μ)
    (hu : MemLp (fun x => χ x • u x) 2 μ) (hdu : MemLp (fun x => fderiv ℝ χ x w • u x) 2 μ)
    (hg : MemLp (fun x => χ x • g x) 2 μ) :
    DiracSystem.HasWeakDeriv μ (fun x => χ x • u x) w
      fun x => χ x • g x + fderiv ℝ χ x w • u x := by
  intro ψ hψ hs
  have hd : ∀ x, fderiv ℝ (fun y => χ y • ψ y) x w =
      χ x • fderiv ℝ ψ x w + fderiv ℝ χ x w • ψ x := fun x => by
    rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    simp
  have i1 := DiracSystem.integrable_inner_test
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hs.fderiv_apply ℝ w) hu
  have i2 := DiracSystem.integrable_inner_test hψ.continuous hs hdu
  have i3 := DiracSystem.integrable_inner_test hψ.continuous hs hg
  have key := h (fun x => χ x • ψ x) (hχ.smul hψ) hs.smul_left
    ((tsupport_smul_subset_left χ ψ).trans hχS)
  simp only [hd, inner_add_left, real_inner_smul_left] at key
  simp only [real_inner_smul_right, inner_add_right] at i1 i2 i3 ⊢
  rw [integral_add i1 i2] at key
  rw [integral_add i3 i2]
  linarith

/-- **Density.**  A function on `t > 0` that vanishes outside a compact subset of an open set `W`
and has weak derivatives there, both with finite weighted norms, is the limit in these norms of
smooth functions with compact support in `W ∩ {t > 0}`. -/
theorem exists_seq_tendsto_weighted {κ : Type*} [Finite κ] (t : E →L[ℝ] ℝ) (w : κ → E) (s : ℝ)
    {K₀ W : Set E} (hK₀ : IsCompact K₀) (hW : IsOpen W) (hK₀W : K₀ ⊆ W)
    {u : E → F} {g : κ → E → F} (hu : MemLp (weighted t (s - 1) u) 2 μ)
    (hg : ∀ o, MemLp (weighted t s (g o)) 2 μ) (hu0 : ∀ x ∉ K₀, u x = 0)
    (hg0 : ∀ o, ∀ x ∉ K₀, g o x = 0)
    (hd : ∀ o, ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {x | 0 < t x} →
      ∫ x, ⟪fderiv ℝ ψ x (w o), u x⟫ ∂μ = -∫ x, ⟪ψ x, g o x⟫ ∂μ) :
    ∃ φ : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ W ∩ {x | 0 < t x}) ∧
      Tendsto (fun n => ∫ x, ‖weighted t (s - 1) (fun y => φ n y - u y) x‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      ∀ o, Tendsto (fun n => ∫ x, ‖weighted t s (fun y => fderiv ℝ (φ n) y (w o) - g o y) x‖ ^ 2
        ∂μ) atTop (𝓝 0) := by
  have := Fintype.ofFinite κ
  set S := {x : E | 0 < t x}
  have hS : IsOpen S := isOpen_lt continuous_const t.continuous
  obtain ⟨L, hL0, hL, hLz⟩ := exists_bound_deriv_smoothTransition
  have hn1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  set χ := poleCutoff t
  have hχ : ∀ n, ContDiff ℝ ∞ (χ n) := fun n => contDiff_poleCutoff t n
  have hχS : ∀ n, tsupport (χ n) ⊆ {x | 1 / ((n : ℝ) + 1) ≤ t x} := fun n => by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const t.continuous)
    rw [mem_ofPred_eq, div_le_iff₀ (hn1 n)]
    by_contra hle
    exact hy (Real.smoothTransition.zero_of_nonpos (by nlinarith [not_le.1 hle]))
  have hχS' : ∀ n, tsupport (χ n) ⊆ S := fun n x hx =>
    lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by have := hn1 n; positivity) (hχS n hx)
  have hone : ∀ x, 0 < t x → ∀ᶠ n in atTop, χ n x = 1 ∧ ∀ v', fderiv ℝ (χ n) x v' = 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / t x)
    rw [div_lt_iff₀ hx] at hk
    filter_upwards [eventually_ge_atTop k] with n hn
    have h1 : 1 ≤ ((n : ℝ) + 1) * t x - 1 := by nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    refine ⟨Real.smoothTransition.one_of_one_le h1, fun v' => ?_⟩
    simp only [χ, fderiv_poleCutoff, hLz _ (Or.inr h1), zero_mul]
  have hdχ : ∀ n x v', 0 < t x → |fderiv ℝ (χ n) x v'| ≤ 2 * L * |t v'| * (t x)⁻¹ := by
    intro n x v' hx
    simp only [χ, fderiv_poleCutoff]
    by_cases h1 : 1 ≤ ((n : ℝ) + 1) * t x - 1
    · rw [hLz _ (Or.inr h1), zero_mul, abs_zero]; positivity
    · have h2 : (n : ℝ) + 1 ≤ 2 * (t x)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith [not_le.1 h1]
      rw [abs_mul, abs_mul, abs_of_pos (hn1 n)]
      calc _ ≤ L * (2 * (t x)⁻¹ * |t v'|) :=
            mul_le_mul (hL _) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by positivity) hL0
        _ = _ := by ring
  set C := fun n : ℕ => K₀ ∩ {x | 1 / ((n : ℝ) + 1) ≤ t x}
  have hC : ∀ n, IsCompact (C n) := fun n =>
    hK₀.inter_right (isClosed_le continuous_const t.continuous)
  have hCS : ∀ n, ∀ x ∈ C n, 0 < t x := fun n x hx =>
    lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by have := hn1 n; positivity) hx.2
  have hoff : ∀ n x, x ∉ C n → x ∉ K₀ ∨ (χ n x = 0 ∧ ∀ v', fderiv ℝ (χ n) x v' = 0) := by
    intro n x hx
    by_cases hK : x ∈ K₀
    · have hns : x ∉ tsupport (χ n) := fun h => hx ⟨hK, hχS n h⟩
      exact Or.inr ⟨image_eq_zero_of_notMem_tsupport hns,
        fun v' => by simp [fderiv_of_notMem_tsupport ℝ hns]⟩
    · exact Or.inl hK
  have hcd : ∀ n v', Continuous fun x => fderiv ℝ (χ n) x v' := fun n v' =>
    ((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const
  set U := fun n x => χ n x • u x
  set G := fun o n x => χ n x • g o x + fderiv ℝ (χ n) x (w o) • u x
  have mU : ∀ n, MemLp (U n) 2 μ := fun n => memLp_smul_of_weighted hu (hχ n).continuous (hC n)
    (hCS n) fun x hx => (hoff n x hx).elim (fun h => by simp [hu0 x h]) fun h => by simp [h.1]
  have mdU : ∀ o n, MemLp (fun x => fderiv ℝ (χ n) x (w o) • u x) 2 μ := fun o n =>
    memLp_smul_of_weighted hu (hcd n _) (hC n)
    (hCS n) fun x hx => (hoff n x hx).elim (fun h => by simp [hu0 x h]) fun h => by simp [h.2]
  have mg : ∀ o n, MemLp (fun x => χ n x • g o x) 2 μ := fun o n =>
    memLp_smul_of_weighted (hg o) (hχ n).continuous (hC n)
    (hCS n) fun x hx => (hoff n x hx).elim (fun h => by simp [hg0 o x h]) fun h => by simp [h.1]
  have hU0 : ∀ n, ∀ x ∉ C n, U n x = 0 := fun n x hx =>
    (hoff n x hx).elim (fun h => by simp [U, hu0 x h]) fun h => by simp [U, h.1]
  have hG0 : ∀ o n, ∀ x ∉ C n, G o n x = 0 := fun o n x hx => (hoff n x hx).elim
    (fun h => by simp [G, hu0 x h, hg0 o x h]) fun h => by simp [G, h.1, h.2]
  have wU : ∀ n, MemLp (weighted t (s - 1) fun y => U n y - u y) 2 μ := fun n => by
    obtain ⟨M, -, h⟩ := exists_weighted_bound (μ := μ) (F := F) (hC n) (hCS n) (s - 1)
    rw [weighted_sub]
    exact (h _ (mU n) (hU0 n)).1.sub hu
  have wG : ∀ o n, MemLp (weighted t s fun y => G o n y - g o y) 2 μ := fun o n => by
    obtain ⟨M, -, h⟩ := exists_weighted_bound (μ := μ) (F := F) (hC n) (hCS n) s
    rw [weighted_sub]
    exact (h _ ((mg o n).add (mdU o n)) (hG0 o n)).1.sub (hg o)
  -- the cut-off functions converge in the weighted norms
  have lU : Tendsto (fun n => ∫ x, ‖weighted t (s - 1) (fun y => U n y - u y) x‖ ^ 2 ∂μ) atTop
      (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖weighted t (s - 1) u x‖ ^ 2)
      (fun n => ?_) hu.norm.integrable_sq (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (wU n).norm.integrable_sq.aestronglyMeasurable
    · rw [norm_pow, norm_norm]
      by_cases hx : 0 < t x
      · rw [norm_weighted _ _ hx, norm_weighted _ _ hx,
          show U n x - u x = (χ n x - 1) • u x by rw [sub_smul, one_smul]]
        rw [norm_smul]
        gcongr
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> simp only [χ, poleCutoff] <;>
          linarith [Real.smoothTransition.nonneg (((n : ℝ) + 1) * t x - 1),
            Real.smoothTransition.le_one (((n : ℝ) + 1) * t x - 1)]
      · simp [weighted_of_not_pos _ _ hx]
    · by_cases hx : 0 < t x
      · refine tendsto_nhds_of_eventually_eq ((hone x hx).mono fun n hn => ?_)
        simp [norm_weighted _ _ hx, U, hn.1]
      · simp [weighted_of_not_pos _ _ hx]
  have lG : ∀ o, Tendsto (fun n => ∫ x, ‖weighted t s (fun y => G o n y - g o y) x‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    intro o
    set M := 2 * L * |t (w o)|
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖weighted t s (g o) x‖ ^ 2 + 2 * M ^ 2 * ‖weighted t (s - 1) u x‖ ^ 2)
      (fun n => ?_) ((((hg o).norm.integrable_sq).const_mul 2).add
        ((hu.norm.integrable_sq).const_mul _)) (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (wG o n).norm.integrable_sq.aestronglyMeasurable
    · rw [norm_pow, norm_norm]
      by_cases hx : 0 < t x
      · simp only [norm_weighted _ _ hx]
        have e : t x ^ (s - 1) = t x ^ s * (t x)⁻¹ := Real.rpow_sub_one hx.ne' s ▸ div_eq_mul_inv _ _
        have h1 : ‖G o n x - g o x‖ ≤ ‖g o x‖ + M * (t x)⁻¹ * ‖u x‖ := by
          rw [show G o n x - g o x = (χ n x - 1) • g o x + fderiv ℝ (χ n) x (w o) • u x by
            simp only [G, sub_smul, one_smul]; abel]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
          · refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ?_)
            constructor <;> simp only [χ, poleCutoff] <;>
              linarith [Real.smoothTransition.nonneg (((n : ℝ) + 1) * t x - 1),
                Real.smoothTransition.le_one (((n : ℝ) + 1) * t x - 1)]
          · exact mul_le_mul_of_nonneg_right (hdχ n x _ hx) (norm_nonneg _)
        rw [e]
        have hp := (Real.rpow_pos_of_pos hx s).le
        calc (t x ^ s * ‖G o n x - g o x‖) ^ 2
            ≤ (t x ^ s * (‖g o x‖ + M * (t x)⁻¹ * ‖u x‖)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hp) 2
          _ = (t x ^ s * ‖g o x‖ + M * (t x ^ s * (t x)⁻¹ * ‖u x‖)) ^ 2 := by ring
          _ ≤ 2 * ((t x ^ s * ‖g o x‖) ^ 2 + (M * (t x ^ s * (t x)⁻¹ * ‖u x‖)) ^ 2) := add_sq_le
          _ = _ := by ring
      · simp [weighted_of_not_pos _ _ hx]
    · by_cases hx : 0 < t x
      · refine tendsto_nhds_of_eventually_eq ((hone x hx).mono fun n hn => ?_)
        simp [norm_weighted _ _ hx, G, hn.1, hn.2]
      · simp [weighted_of_not_pos _ _ hx]
  -- each of them is approximated by test functions, with the weights bounded
  have happ : ∀ n, ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ W ∩ S ∧
      MemLp (weighted t (s - 1) fun y => φ y - U n y) 2 μ ∧
      (∀ o, MemLp (weighted t s fun y => fderiv ℝ φ y (w o) - G o n y) 2 μ) ∧
      ∫ x, ‖weighted t (s - 1) (fun y => φ y - U n y) x‖ ^ 2 ∂μ ≤ 1 / ((n : ℝ) + 1) ∧
      ∀ o, ∫ x, ‖weighted t s (fun y => fderiv ℝ φ y (w o) - G o n y) x‖ ^ 2 ∂μ ≤
        1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨r, hr, hrW⟩ := (hC n).exists_cthickening_subset_open (hW.inter hS)
      fun x hx => ⟨hK₀W hx.1, hCS n x hx⟩
    set C' := cthickening r (C n)
    have hC' : IsCompact C' := (hC n).cthickening
    obtain ⟨φ, hφ, hφC, hφu, hφg⟩ := exists_smooth_approx (μ := μ) hr (mU n) (hU0 n)
      (fun o => (mg o n).add (mdU o n))
      fun o => hasWeakDeriv_smul_cutoff (hχ n) (hχS' n) (hd o) (mU n) (mdU o n) (mg o n)
    have hb := exists_weighted_bound (μ := μ) (F := F) (t := t) hC' fun x hx => (hrW hx).2
    obtain ⟨M₁, hM₁, hb₁⟩ := hb (s - 1)
    obtain ⟨M₂, hM₂, hb₂⟩ := hb s
    have hφs : ∀ k, HasCompactSupport (φ k) := fun k =>
      HasCompactSupport.of_support_subset_isCompact hC'
        ((subset_tsupport _).trans (hφC k))
    have hz : ∀ k, ∀ x ∉ C', φ k x = 0 ∧ ∀ v', fderiv ℝ (φ k) x v' = 0 := fun k x hx =>
      ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hφC k h),
        fun v' => by simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hφC k h)]⟩
    have hsub : C n ⊆ C' := self_subset_cthickening _
    have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by have := hn1 n; positivity
    have e1 : ∀ᶠ k in atTop,
        M₁ * ∫ x, ‖φ k x - U n x‖ ^ 2 ∂μ < 1 / ((n : ℝ) + 1) := by
      simpa using (hφu.const_mul M₁).eventually (eventually_lt_nhds (by simpa using hδ))
    have e2 : ∀ᶠ k in atTop, ∀ o,
        M₂ * ∫ x, ‖fderiv ℝ (φ k) x (w o) - G o n x‖ ^ 2 ∂μ < 1 / ((n : ℝ) + 1) :=
      eventually_all.2 fun o => by
        simpa using ((hφg o).const_mul M₂).eventually (eventually_lt_nhds (by simpa using hδ))
    obtain ⟨k, hk1, hk2⟩ := (e1.and e2).exists
    have p₁ := hb₁ (fun y => φ k y - U n y)
      (((hφ k).continuous.memLp_of_hasCompactSupport (hφs k)).sub (mU n)) fun x hx => by
        simp [(hz k x hx).1, hU0 n x fun h => hx (hsub h)]
    have p₂ := fun o => hb₂ (fun y => fderiv ℝ (φ k) y (w o) - G o n y)
      ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hφs k).fderiv_apply ℝ _) |>.sub ((mg o n).add (mdU o n))) fun x hx => by
        simp [(hz k x hx).2, hG0 o n x fun h => hx (hsub h)]
    exact ⟨φ k, hφ k, hφs k, (hφC k).trans hrW, p₁.1, fun o => (p₂ o).1, p₁.2.trans hk1.le,
      fun o => (p₂ o).2.trans (hk2 o).le⟩
  choose φ hφ hφs hφW hφwU hφwG hφU hφG using happ
  have htri : ∀ (r : ℝ) (p q v' : E → F), MemLp (weighted t r fun y => p y - q y) 2 μ →
      MemLp (weighted t r fun y => q y - v' y) 2 μ →
      ∫ x, ‖weighted t r (fun y => p y - v' y) x‖ ^ 2 ∂μ ≤
        2 * (∫ x, ‖weighted t r (fun y => p y - q y) x‖ ^ 2 ∂μ) +
          2 * ∫ x, ‖weighted t r (fun y => q y - v' y) x‖ ^ 2 ∂μ := by
    intro r p q v' h1 h2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (h1.norm.integrable_sq.const_mul _) (h2.norm.integrable_sq.const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
      ((h1.norm.integrable_sq.const_mul _).add (h2.norm.integrable_sq.const_mul _))
      (ae_of_all _ fun x => ?_)
    have e : weighted t r (fun y => p y - v' y) x =
        weighted t r (fun y => p y - q y) x + weighted t r (fun y => q y - v' y) x := by
      simp [weighted_sub]
    simp only [e]
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le).trans_eq ?_
    simp [mul_add]
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  refine ⟨φ, hφ, hφs, hφW, ?_, fun o => ?_⟩
  · exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
      (fun n => (htri _ _ _ _ (hφwU n) (wU n)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (hφU n) two_pos.le) _))
      (by simpa using h0.add (lU.const_mul 2))
  · exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
      (fun n => (htri _ _ _ _ (hφwG n o) (wG o n)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (hφG n o) two_pos.le) _))
      (by simpa using h0.add ((lG o).const_mul 2))

end NahmPole
