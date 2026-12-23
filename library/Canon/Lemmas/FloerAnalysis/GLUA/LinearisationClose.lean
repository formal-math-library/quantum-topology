/-
Closeness of linearisations of one quasilinear operator at nearby sections.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap

/-!
# Linearisations at nearby sections

The linearisation of a quasilinear operator `∂_s + a(·, ξ) ∂_t + b(·, ξ)` at a section involves the
time derivative of that section, which is only in `L^p`.  So two linearisations are close in
operator norm on a set where the coefficients agree, the sections are uniformly close and their
time derivatives are close in `L^p`; the last term is paid with the supremum of the variation.
-/

open MeasureTheory Filter Set
open scoped ENNReal

namespace FloerAnalysis.GLUA

section Coefficients

open FloerAnalysis.GLUB

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {J : Jets μ p V W}
  {c c' : GLUB.Coefficients μ p V}

/-- On the set `A`, where the coefficient families agree, the linearisations at `x₀` and `x₁` are
close in operator norm: `ε` bounds the distance of the sections and `e` that of their time
derivatives, which is paid with the supremum of the variation. -/
theorem norm_deriv_sub_deriv_le {x₀ x₁ : W} (hx₀ : c.InBall J x₀) (hx₁ : c'.InBall J x₁)
    (hr : c'.radius ≤ c.radius) {A : Set Ω}
    (hagree : ∀ᵐ ω ∂μ, ω ∈ A → c.a ω = c'.a ω ∧ c.Da ω = c'.Da ω ∧ c.Db ω = c'.Db ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hsup : ∀ᵐ ω ∂μ, ω ∈ A → ‖J.val x₀ ω - J.val x₁ ω‖ ≤ ε)
    {e : Lp V p μ} (he : ∀ᵐ ω ∂μ, ω ∈ A → ‖J.dt x₀ ω - J.dt x₁ ω‖ ≤ ‖e ω‖)
    (h : W) {u : Lp V p μ}
    (hu : ∀ᵐ ω ∂μ, ‖u ω‖ ≤
      A.indicator (fun ω => ‖c.deriv J hx₀ h ω - c'.deriv J hx₁ h ω‖) ω) :
    ‖u‖ ≤ c.bound * (ε * ‖J.dt‖ + ε * J.supConst * ‖J.dt x₀‖ + ε * ‖J.val‖ +
      J.supConst * ‖e‖) * ‖h‖ := by
  have hC := c.bound_nonneg
  have hK := J.supConst_nonneg
  refine (Lp_norm_le_sum_of_ae_le
    (c := ![c.bound * ε, c.bound * ε * (J.supConst * ‖h‖), c.bound * ε,
      c.bound * (J.supConst * ‖h‖)])
    (g := ![J.dt h, J.dt x₀, J.val h, e]) ?_ ?_).trans ?_
  · intro i
    fin_cases i <;> simp <;> positivity
  · filter_upwards [hu, c.coeFn_deriv J hx₀ h, c'.coeFn_deriv J hx₁ h, hx₀, hx₁, hagree, hsup, he,
      J.ae_norm_val_le h, c.ae_hasFDeriv_a, c.ae_bound, c.ae_lipschitz] with
      ω huω e₀ e₁ m₀ m₁ hag hse hde hh hA hbd hLip
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    refine huω.trans ?_
    by_cases hω : ω ∈ A
    · obtain ⟨q₁, q₂, q₃⟩ := hag hω
      rw [indicator_of_mem hω, e₀, e₁]
      simp only [GLUB.Coefficients.derivFun]
      rw [← q₁, ← q₂, ← q₃]
      refine (norm_quasilinearDeriv_sub_le (convex_closedBall _ _) hA (fun z hz => (hbd z hz).2.1)
        (fun z hz z' hz' => (hLip z hz z' hz').1) (fun z hz z' hz' => (hLip z hz z' hz').2) m₀
        (Metric.closedBall_subset_closedBall hr m₁) _ _ _ _ _).trans ?_
      calc c.bound * (‖J.val x₀ ω - J.val x₁ ω‖ * ‖J.dt h ω‖ +
            ‖J.val x₀ ω - J.val x₁ ω‖ * ‖J.val h ω‖ * (‖J.dt x₀ ω‖ + 1) +
            ‖J.val h ω‖ * ‖J.dt x₀ ω - J.dt x₁ ω‖)
          = c.bound * (‖J.val x₀ ω - J.val x₁ ω‖ * ‖J.dt h ω‖ +
            ‖J.val x₀ ω - J.val x₁ ω‖ * ‖J.val h ω‖ * ‖J.dt x₀ ω‖ +
            ‖J.val x₀ ω - J.val x₁ ω‖ * ‖J.val h ω‖ +
            ‖J.val h ω‖ * ‖J.dt x₀ ω - J.dt x₁ ω‖) := by ring
        _ ≤ c.bound * (ε * ‖J.dt h ω‖ + ε * (J.supConst * ‖h‖) * ‖J.dt x₀ ω‖ +
            ε * ‖J.val h ω‖ + J.supConst * ‖h‖ * ‖e ω‖) := by
            have := hse hω
            have := hde hω
            gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hω]
      positivity
  · simp only [Fin.sum_univ_four, Matrix.cons_val]
    have h₁ := mul_le_mul_of_nonneg_left (J.dt.le_opNorm h) (mul_nonneg hC hε)
    have h₂ := mul_le_mul_of_nonneg_left (J.val.le_opNorm h) (mul_nonneg hC hε)
    linear_combination h₁ + h₂

end Coefficients

end FloerAnalysis.GLUA
