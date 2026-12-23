/-
The quadratic form of a diagonal operator along paths of unit vectors.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.MaximalRegularity

/-!
# Paths of unit vectors

Let `φ` be a path of unit vectors which follows the downward gradient of the quadratic form
`μ = ⟪φ, D φ⟫` of a diagonal operator `D`, up to an error `E`.  Away from the eigenvalues of `D` the
form decreases if the error is small.  So it climbs by little if the square of the error has a small
integral.

## Main results

* `SemilinearFlow.hasDerivAt_rayleigh`: the derivative of `μ`.
* `SemilinearFlow.exists_inner_le_add`: the bound for `μ`.
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (norm_le_of_sum_sq_le sum_inner_sq_le)
open FurtherProofs.InstantonKnot (IsDiagonal countable_of_eigenvalues eq_of_forall_inner_basis)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

section Derivative

variable {φ ψ E : ℝ → H} (hψ : Continuous ψ) (hφψ : ∀ t, IsDiagonal b lam (φ t) (ψ t))
  (hφ : ∀ t, ‖φ t‖ = 1)
  (h : ∀ t, HasDerivAt φ (⟪φ t, ψ t + E t⟫ • φ t - (ψ t + E t)) t)

include hψ hφψ hφ h

/-- **The derivative of the quadratic form.** -/
theorem hasDerivAt_rayleigh (t : ℝ) : HasDerivAt (fun t => ⟪φ t, ψ t⟫)
    (-2 * ‖ψ t - ⟪φ t, ψ t⟫ • φ t‖ ^ 2 - 2 * ⟪ψ t - ⟪φ t, ψ t⟫ • φ t, E t⟫) t := by
  refine (hasDerivAt_inner_of_isDiagonal h hψ hφψ t).congr_deriv ?_
  rw [norm_sub_sq_real, norm_smul, hφ, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (φ t) (ψ t)]
  ring

end Derivative

/-- A vector away from the eigenvalues. -/
theorem mul_norm_le_norm_sub_smul {x p : H} (hx : IsDiagonal b lam x p) {μ d : ℝ} (hd : 0 ≤ d)
    (h : ∀ k, d ≤ |lam k - μ|) : d * ‖x‖ ≤ ‖p - μ • x‖ := by
  rw [← Real.norm_of_nonneg hd, ← norm_smul]
  refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun F =>
    (Finset.sum_le_sum fun k _ => ?_).trans (sum_inner_sq_le (b := b) F (p - μ • x))
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hx k, ← sub_mul, mul_pow,
    mul_pow, ← sq_abs (lam k - μ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd (h k) 2) (sq_nonneg _)

variable (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)

include hfin

/-- The eigenvalues are isolated. -/
theorem exists_le_abs_sub (l : ℝ) : ∃ κ > 0, ∀ k, lam k ≠ l → κ ≤ |lam k - l| := by
  obtain ⟨F, hF⟩ := hfin (|l| + 1)
  have h1 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ k ∈ F, lam k ≠ l → κ ≤ |lam k - l| :=
    (Finset.eventually_all F).2 fun k _ => by
      by_cases hk : lam k = l
      · exact .of_forall fun _ h => absurd hk h
      · filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (abs_pos.2 (sub_ne_zero.2 hk)))]
          with κ hκ _ using hκ
  have h2 : ∀ᶠ κ in 𝓝[>] (0 : ℝ), κ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  obtain ⟨κ, h1, h2, h3⟩ := (h1.and (h2.and eventually_mem_nhdsWithin)).exists
  refine ⟨κ, h3, fun k hk => ?_⟩
  by_cases hkF : k ∈ F
  · exact h1 k hkF hk
  · have h4 := hF k hkF
    have h5 := abs_sub_abs_le_abs_sub (lam k) l
    linarith

/-- A function which is zero near the eigenvalues and one off them, up to a small set. -/
private theorem exists_weight [Nonempty ι] {a c B : ℝ} (hB : B < c - a) :
    ∃ (ε : ℝ) (h : ℝ → ℝ), 0 < ε ∧ Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      (∀ x, h x ≠ 0 → ∀ k, 2 * ε ≤ |lam k - x|) ∧ B < ∫ x in a..c, h x := by
  let h (ε x : ℝ) : ℝ := min 1 (max 0 (Metric.infDist x (range lam) / ε - 2))
  have hc (ε : ℝ) : Continuous (h ε) := by fun_prop
  have h01 (ε x : ℝ) : 0 ≤ h ε x ∧ h ε x ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have h1 : Tendsto (fun ε => ∫ x in a..c, h ε x) (𝓝[>] 0) (𝓝 (∫ _ in a..c, (1 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun ε => (hc ε).aestronglyMeasurable)
      (.of_forall fun ε => ae_of_all _ fun x _ => ?_) (continuous_const.intervalIntegrable _ _) ?_
    · rw [Real.norm_of_nonneg (h01 ε x).1]
      exact (h01 ε x).2
    · have := countable_of_eigenvalues hfin
      filter_upwards [(countable_range lam).ae_notMem volume] with x hx _
      obtain ⟨κ, hκ, hκx⟩ := exists_le_abs_sub hfin x
      have h2 : κ ≤ Metric.infDist x (range lam) := by
        refine (Metric.le_infDist (range_nonempty lam)).2 ?_
        rintro _ ⟨k, rfl⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact hκx k fun h => hx ⟨k, h⟩
      refine tendsto_const_nhds.congr' ?_
      have h3 : 0 < κ / 3 := by positivity
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h3)] with ε h4 h5
      have h6 : 3 ≤ Metric.infDist x (range lam) / ε := by
        rw [le_div_iff₀ h4]
        linarith [mem_Iic.1 h5]
      exact (min_eq_left (le_max_of_le_right (by linarith))).symm
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
  obtain ⟨ε, h2, h3⟩ := ((h1.eventually_const_lt hB).and eventually_mem_nhdsWithin).exists
  refine ⟨ε, h ε, h3, hc ε, h01 ε, fun x hx k => le_of_not_gt fun hk => hx ?_, h2⟩
  have h4 : Metric.infDist x (range lam) / ε ≤ 2 := by
    have h5 := Metric.infDist_le_dist_of_mem (x := x) (mem_range_self (f := lam) k)
    rw [Real.dist_eq, abs_sub_comm] at h5
    rw [div_le_iff₀ h3]
    exact h5.trans hk.le
  simp only [h]
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- **The form does not climb through gaps** of the eigenvalues. -/
theorem exists_inner_le_add (B L : ℝ) :
    ∃ ε > 0, ∀ (φ ψ E : ℝ → H) (g : ℝ → ℝ) (s t : ℝ), s ≤ t → Continuous g → Continuous E →
      Differentiable ℝ ψ → (∀ τ, IsDiagonal b lam (φ τ) (ψ τ)) → (∀ τ, ‖φ τ‖ = 1) →
      (∀ τ, HasDerivAt φ (⟪φ τ, ψ τ + E τ⟫ • φ τ - (ψ τ + E τ)) τ) →
      (∀ τ ∈ Icc s t, ‖E τ‖ ≤ g τ + ε) → ∫ τ in s..t, g τ ^ 2 ≤ B → ⟪φ s, ψ s⟫ ≤ L →
        ⟪φ t, ψ t⟫ ≤ L + B + 1 := by
  obtain hι | hι := isEmpty_or_nonempty ι
  · refine ⟨1, one_pos, fun φ ψ E g s t _ _ _ _ _ hφ => ?_⟩
    have h1 : φ s = 0 := eq_of_forall_inner_basis (b := b) fun k => hι.elim k
    have h2 := hφ s
    rw [h1, norm_zero] at h2
    exact absurd h2 zero_ne_one
  obtain ⟨ε, h, hε, hh, h01, hgap, hB⟩ := exists_weight hfin (a := L) (c := L + B + 1) (B := B)
    (by linarith)
  refine ⟨ε, hε, fun φ ψ E g s t hst hg hE hψ hφψ hφ hd hEg hgB hL => ?_⟩
  have hi {g : ℝ → ℝ} (hg : Continuous g) (r s : ℝ) : IntervalIntegrable g volume r s :=
    hg.intervalIntegrable _ _
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hψc := hψ.continuous
  have h1 := hasDerivAt_rayleigh hψc hφψ hφ hd
  set μ : ℝ → ℝ := fun t => ⟪φ t, ψ t⟫
  have hμ : Continuous μ := by fun_prop
  have h2 (t : ℝ) : HasDerivAt (fun t => ∫ x in L..μ t, h x) (h (μ t) *
      (-2 * ‖ψ t - μ t • φ t‖ ^ 2 - 2 * ⟪ψ t - μ t • φ t, E t⟫)) t :=
    (hh.integral_hasStrictDerivAt L (μ t)).hasDerivAt.comp t (h1 t)
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun t _ => h2 t)
    (hi (by fun_prop) _ _)
  have h4 : ∫ τ in s..t, h (μ τ) * (-2 * ‖ψ τ - μ τ • φ τ‖ ^ 2 - 2 * ⟪ψ τ - μ τ • φ τ, E τ⟫) ≤
      B := by
    refine (intervalIntegral.integral_mono_on hst (hi (by fun_prop) _ _) (hi (by fun_prop) _ _)
      fun τ hτ => ?_).trans hgB
    obtain h0 | h0 := eq_or_ne (h (μ τ)) 0
    · rw [h0, zero_mul]
      exact sq_nonneg _
    have h5 := mul_norm_le_norm_sub_smul (hφψ τ) (by positivity) (hgap _ h0)
    rw [hφ, mul_one] at h5
    have h6 := (abs_le.1 (abs_real_inner_le_norm (ψ τ - μ τ • φ τ) (E τ))).1
    have h7 := mul_le_mul_of_nonneg_left (hEg τ hτ) (norm_nonneg (ψ τ - μ τ • φ τ))
    have h8 := mul_le_mul_of_nonneg_left h5 (norm_nonneg (ψ τ - μ τ • φ τ))
    refine (mul_le_mul_of_nonneg_left (b := -2 * ‖ψ τ - μ τ • φ τ‖ ^ 2 - 2 * ⟪ψ τ - μ τ • φ τ, E τ⟫)
      (c := g τ ^ 2) ?_ (h01 _).1).trans (mul_le_of_le_one_left (sq_nonneg _) (h01 _).2)
    linarith [sq_nonneg (‖ψ τ - μ τ • φ τ‖ - g τ)]
  by_contra! h5
  have h6 {a c : ℝ} (hac : a ≤ c) : 0 ≤ ∫ x in a..c, h x :=
    intervalIntegral.integral_nonneg hac fun x _ => (h01 x).1
  have h7 := intervalIntegral.integral_add_adjacent_intervals (hi hh L (L + B + 1))
    (hi hh _ (μ t))
  have h8 := intervalIntegral.integral_symm (f := h) (μ := volume) L (μ s)
  linarith [h6 h5.le, h6 hL]

end SemilinearFlow
