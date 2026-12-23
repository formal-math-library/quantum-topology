/-
The commutator of a linearised quasilinear operator with a cut-off.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.LinearisationClose

/-!
# Cutting off under a linearisation

Multiplying the jet of an increment by a cut-off `χ` with derivative `χ'` in the second variable
commutes with the linearisation of a quasilinear expression up to a term in `χ'`.  With the
closeness of the linearisations at two sections whose coefficients agree where `χ` does not
vanish, this bounds the error that an insertion or a restriction by a cut-off of small slope makes
in gluing.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace FloerAnalysis.GLUA

open GLUB

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The linearisation at `w`, applied to the cut off increment `δ'`, is close to the cut off
linearisation at `w₀` applied to `δ`: the slope of the cut-off is at most `η`, and where it does
not vanish the coefficients agree, the values of `w` and `w₀` are `ε`-close and their derivatives
in the second variable differ by at most `e`. -/
theorem norm_deriv_cut_sub_le (J : Jets μ p V W) (c c₀ : GLUB.Coefficients μ p V) {w w₀ δ δ' : W}
    (hw : c.InBall J w) (hw₀ : c₀.InBall J w₀) (hr : c₀.radius ≤ c.radius) {χ χ' : Ω → ℝ}
    (hχm : AEStronglyMeasurable χ μ) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hχ : ∀ᵐ ω ∂μ, |χ ω| ≤ 1 ∧ |χ' ω| ≤ η)
    (hcut : ∀ᵐ ω ∂μ, J.val δ' ω = χ ω • J.val δ ω ∧ J.ds δ' ω = χ ω • J.ds δ ω ∧
      J.dt δ' ω = χ ω • J.dt δ ω + χ' ω • J.val δ ω)
    (hagree : ∀ᵐ ω ∂μ, χ ω ≠ 0 → c.a ω = c₀.a ω ∧ c.Da ω = c₀.Da ω ∧ c.Db ω = c₀.Db ω ∧
      ‖J.val w ω - J.val w₀ ω‖ ≤ ε)
    {e : Lp V p μ} (he : ∀ᵐ ω ∂μ, χ ω ≠ 0 → ‖J.dt w ω - J.dt w₀ ω‖ ≤ ‖e ω‖)
    {g : Lp V p μ} (hg : g =ᵐ[μ] fun ω => χ ω • c₀.derivFun J w₀ δ ω) :
    ‖c.deriv J hw δ' - g‖ ≤ c.bound * (η * ‖J.val‖ + (ε * ‖J.dt‖ + ε * J.supConst * ‖J.dt w‖ +
      ε * ‖J.val‖ + J.supConst * ‖e‖)) * ‖δ‖ := by
  have hC := c.bound_nonneg
  have hm : MemLp (fun ω => χ ω • (c.deriv J hw δ ω - c₀.deriv J hw₀ δ ω)) p μ := by
    refine (((Lp.memLp (c.deriv J hw δ)).sub (Lp.memLp (c₀.deriv J hw₀ δ))).of_le
      (hχm.smul ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))) ?_)
    filter_upwards [hχ] with ω hω
    rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) hω.1
  have hu : ∀ᵐ ω ∂μ, ‖hm.toLp _ ω‖ ≤ {ω | χ ω ≠ 0}.indicator
      (fun ω => ‖c.deriv J hw δ ω - c₀.deriv J hw₀ δ ω‖) ω := by
    filter_upwards [hm.coeFn_toLp, hχ] with ω h₁ h₂
    rw [h₁]
    rcases eq_or_ne (χ ω) 0 with h | h
    · simp [h]
    · rw [indicator_of_mem (show ω ∈ {ω | χ ω ≠ 0} from h), norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) h₂.1
  have h₂ := norm_deriv_sub_deriv_le hw hw₀ hr
    (hagree.mono fun ω h hω => ⟨(h hω).1, (h hω).2.1, (h hω).2.2.1⟩) hε
    (hagree.mono fun ω h hω => (h hω).2.2.2) he δ hu
  have h₁ : ‖c.deriv J hw δ' - g - hm.toLp _‖ ≤ c.bound * η * ‖J.val δ‖ := by
    refine (Lp_norm_le_sum_of_ae_le (c := fun _ : Fin 1 => c.bound * η)
      (g := fun _ => J.val δ) (fun _ => mul_nonneg hC hη) ?_).trans (by simp)
    filter_upwards [Lp.coeFn_sub (c.deriv J hw δ' - g) (hm.toLp _),
      Lp.coeFn_sub (c.deriv J hw δ') g, hm.coeFn_toLp, c.coeFn_deriv J hw δ',
      c.coeFn_deriv J hw δ, c₀.coeFn_deriv J hw₀ δ, hg, hcut, hχ, hw, c.ae_bound] with
      ω e₁ e₂ e₃ e₄ e₅ e₆ e₇ hδ hχω hx hbd
    obtain ⟨hv, hs, ht⟩ := hδ
    simp only [e₁, Pi.sub_apply, e₂, e₃, e₄, e₅, e₆, e₇, GLUB.Coefficients.derivFun, hv, hs, ht,
      Fin.sum_univ_one]
    have hsplit : quasilinearDeriv (c.a ω) (c.Da ω) (c.Db ω) (J.val w ω) (J.dt w ω)
        (χ ω • J.val δ ω) (χ ω • J.ds δ ω) (χ ω • J.dt δ ω + χ' ω • J.val δ ω) =
        χ ω • quasilinearDeriv (c.a ω) (c.Da ω) (c.Db ω) (J.val w ω) (J.dt w ω)
          (J.val δ ω) (J.ds δ ω) (J.dt δ ω) + χ' ω • c.a ω (J.val w ω) (J.val δ ω) := by
      simp only [quasilinearDeriv, map_add, map_smul, smul_apply, smul_add]
      abel
    rw [hsplit, smul_sub, show ∀ a b v₀ : V, a + b - v₀ - (a - v₀) = b by intros; abel, norm_smul,
      Real.norm_eq_abs]
    refine (mul_le_mul hχω.2 (ContinuousLinearMap.le_of_opNorm_le _ (hbd _ hx).1 _)
      (norm_nonneg _) hη).trans_eq (by ring)
  calc ‖c.deriv J hw δ' - g‖ ≤ ‖c.deriv J hw δ' - g - hm.toLp _‖ + ‖hm.toLp _‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ c.bound * η * (‖J.val‖ * ‖δ‖) + c.bound * (ε * ‖J.dt‖ + ε * J.supConst * ‖J.dt w‖ +
          ε * ‖J.val‖ + J.supConst * ‖e‖) * ‖δ‖ :=
        add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (J.val.le_opNorm δ) (mul_nonneg hC hη))) h₂
    _ = _ := by ring

end FloerAnalysis.GLUA
