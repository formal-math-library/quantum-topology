/-
The spliced equation and the spliced approximate zero of two joined pieces.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.JetSpace

/-!
# Splicing two pieces

Two pieces are spliced at the neck length `T` by moving the first back and the second on in time
by `T`: the coefficients are those of the first up to the time zero and those of the second after
it, and the spliced section is the sum of the two zeros cut off near time zero.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ}

omit [Fact (1 ≤ p)] in
/-- The bounds of both families of coefficients, on the smaller of the two balls. -/
private theorem splice_bounds (c₁ c₂ : GLUB.Coefficients μ p V) (hμ : IsTimeInvariant μ) (T : ℝ) :
    ∀ᵐ q ∂μ, ∀ z ∈ closedBall (0 : V) (min c₁.radius c₂.radius),
      (HasFDerivWithinAt (splicedField c₁.a c₂.a T q) (splicedField c₁.Da c₂.Da T q z)
        (closedBall 0 (min c₁.radius c₂.radius)) z ∧
      HasFDerivWithinAt (splicedField c₁.b c₂.b T q) (splicedField c₁.Db c₂.Db T q z)
        (closedBall 0 (min c₁.radius c₂.radius)) z) ∧
      (‖splicedField c₁.a c₂.a T q z‖ ≤ max c₁.bound c₂.bound ∧
        ‖splicedField c₁.Da c₂.Da T q z‖ ≤ max c₁.bound c₂.bound ∧
        ‖splicedField c₁.Db c₂.Db T q z‖ ≤ max c₁.bound c₂.bound) ∧
      ∀ z' ∈ closedBall (0 : V) (min c₁.radius c₂.radius),
        ‖splicedField c₁.Da c₂.Da T q z - splicedField c₁.Da c₂.Da T q z'‖ ≤
          max c₁.bound c₂.bound * ‖z - z'‖ ∧
        ‖splicedField c₁.Db c₂.Db T q z - splicedField c₁.Db c₂.Db T q z'‖ ≤
          max c₁.bound c₂.bound * ‖z - z'‖ := by
  have key : ∀ (c : GLUB.Coefficients μ p V) (r C : ℝ), r ≤ c.radius → c.bound ≤ C →
      ∀ᵐ q ∂μ, ∀ z ∈ closedBall (0 : V) r,
        (HasFDerivWithinAt (c.a q) (c.Da q z) (closedBall 0 r) z ∧
          HasFDerivWithinAt (c.b q) (c.Db q z) (closedBall 0 r) z) ∧
        (‖c.a q z‖ ≤ C ∧ ‖c.Da q z‖ ≤ C ∧ ‖c.Db q z‖ ≤ C) ∧
        ∀ z' ∈ closedBall (0 : V) r, ‖c.Da q z - c.Da q z'‖ ≤ C * ‖z - z'‖ ∧
          ‖c.Db q z - c.Db q z'‖ ≤ C * ‖z - z'‖ := fun c r C hr hC => by
    have hsub := closedBall_subset_closedBall (x := (0 : V)) hr
    filter_upwards [c.ae_hasFDeriv_a, c.ae_hasFDeriv_b, c.ae_bound, c.ae_lipschitz]
      with q ha hb hn hl z hz
    obtain ⟨n₁, n₂, n₃⟩ := hn z (hsub hz)
    refine ⟨⟨(ha z (hsub hz)).mono hsub, (hb z (hsub hz)).mono hsub⟩,
      ⟨n₁.trans hC, n₂.trans hC, n₃.trans hC⟩, fun z' hz' => ?_⟩
    obtain ⟨l₁, l₂⟩ := hl z (hsub hz) z' (hsub hz')
    exact ⟨l₁.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _)),
      l₂.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩
  filter_upwards [(hμ T).quasiMeasurePreserving.ae
      (key c₁ _ _ (min_le_left _ _) (le_max_left c₁.bound c₂.bound)),
    (hμ (-T)).quasiMeasurePreserving.ae
      (key c₂ _ _ (min_le_right c₁.radius _) (le_max_right c₁.bound c₂.bound))] with q h h'
  unfold splicedField
  split_ifs <;> assumption

/-- The coefficients spliced at the neck length `T`. -/
def spliceCoefficients (hμ : IsTimeInvariant μ) (c₁ c₂ : GLUB.Coefficients μ p V) (T : ℝ) :
    GLUB.Coefficients μ p V where
  a := splicedField c₁.a c₂.a T
  b := splicedField c₁.b c₂.b T
  Da := splicedField c₁.Da c₂.Da T
  Db := splicedField c₁.Db c₂.Db T
  radius := min c₁.radius c₂.radius
  bound := max c₁.bound c₂.bound
  radius_pos := lt_min c₁.radius_pos c₂.radius_pos
  bound_nonneg := c₁.bound_nonneg.trans (le_max_left _ _)
  ae_hasFDeriv_a := (splice_bounds c₁ c₂ hμ T).mono fun _ h z hz => (h z hz).1.1
  ae_hasFDeriv_b := (splice_bounds c₁ c₂ hμ T).mono fun _ h z hz => (h z hz).1.2
  ae_bound := (splice_bounds c₁ c₂ hμ T).mono fun _ h z hz => (h z hz).2.1
  ae_lipschitz := (splice_bounds c₁ c₂ hμ T).mono fun _ h z hz => (h z hz).2.2
  aestronglyMeasurable_comp x hx hball := by
    have h₁ := fun (y : S × ℝ → V) (hy : AEStronglyMeasurable y μ)
        (hyb : ∀ᵐ q ∂μ, y q ∈ closedBall (0 : V) (min c₁.radius c₂.radius)) =>
      c₁.aestronglyMeasurable_comp y hy
        (hyb.mono fun _ h => closedBall_subset_closedBall (min_le_left _ _) h)
    have h₂ := fun (y : S × ℝ → V) (hy : AEStronglyMeasurable y μ)
        (hyb : ∀ᵐ q ∂μ, y q ∈ closedBall (0 : V) (min c₁.radius c₂.radius)) =>
      c₂.aestronglyMeasurable_comp y hy
        (hyb.mono fun _ h => closedBall_subset_closedBall (min_le_right _ _) h)
    exact ⟨aestronglyMeasurable_splicedField hμ hx hball T (fun y hy hb => (h₁ y hy hb).1)
        fun y hy hb => (h₂ y hy hb).1,
      aestronglyMeasurable_splicedField hμ hx hball T (fun y hy hb => (h₁ y hy hb).2.1)
        fun y hy hb => (h₂ y hy hb).2.1,
      aestronglyMeasurable_splicedField hμ hx hball T (fun y hy hb => (h₁ y hy hb).2.2.1)
        fun y hy hb => (h₂ y hy hb).2.2.1,
      aestronglyMeasurable_splicedField hμ hx hball T (fun y hy hb => (h₁ y hy hb).2.2.2)
        fun y hy hb => (h₂ y hy hb).2.2.2⟩
  memLp_b_zero := by
    refine MemLp.mono' ((c₁.memLp_b_zero.comp_measurePreserving (hμ T)).norm.add
      (c₂.memLp_b_zero.comp_measurePreserving (hμ (-T))).norm) ?_ (.of_forall fun q => ?_)
    · exact aestronglyMeasurable_splicedField hμ aestronglyMeasurable_zero
        (s := closedBall (0 : V) (min c₁.radius c₂.radius))
        (.of_forall fun _ => mem_closedBall_self (le_min c₁.radius_pos.le c₂.radius_pos.le)) T
        (fun y hy hb => (c₁.aestronglyMeasurable_comp y hy
          (hb.mono fun _ h => closedBall_subset_closedBall (min_le_left _ _) h)).2.1)
        fun y hy hb => (c₂.aestronglyMeasurable_comp y hy
          (hb.mono fun _ h => closedBall_subset_closedBall (min_le_right _ _) h)).2.1
    · simp only [Pi.add_apply, Function.comp_apply, splicedField]
      split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)

/-- The derivative of the smooth transition is bounded. -/
theorem exists_bound_deriv_smoothTransition : ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hcont := Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont.abs.continuousOn
    (s := Icc (0 : ℝ) 1)).bddAbove
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have h : Real.smoothTransition =ᶠ[nhds t] fun _ => Real.smoothTransition t := by
      rcases ht with ht | ht
      · filter_upwards [Iio_mem_nhds ht] with u hu
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt (mem_Iio.1 hu)),
          Real.smoothTransition.zero_of_nonpos ht.le]
      · filter_upwards [Ioi_mem_nhds ht] with u hu
        rw [Real.smoothTransition.one_of_one_le (le_of_lt (mem_Ioi.1 hu)),
          Real.smoothTransition.one_of_one_le ht.le]
    rw [h.deriv_eq, deriv_const, abs_zero]
    exact le_max_right _ _

theorem isCutoff_leftCutoff : IsCutoff leftCutoff := by
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)),
    fun t => ?_, ?_⟩
  · have h₀ := Real.smoothTransition.nonneg (t + 2)
    have h₁ := Real.smoothTransition.le_one (t + 2)
    rw [leftCutoff, abs_le]
    constructor <;> linarith
  · obtain ⟨C, hC⟩ := exists_bound_deriv_smoothTransition
    refine ⟨C, fun t => ?_⟩
    rw [show leftCutoff = fun t => 1 - Real.smoothTransition (t + 2) from rfl, deriv_const_sub,
      deriv_comp_add_const, abs_neg]
    exact hC _

theorem isCutoff_rightCutoff : IsCutoff rightCutoff := by
  refine ⟨Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const), fun t => ?_, ?_⟩
  · rw [rightCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · obtain ⟨C, hC⟩ := exists_bound_deriv_smoothTransition
    exact ⟨C, fun t => by
      rw [show rightCutoff = fun t => Real.smoothTransition (t - 1) from rfl, deriv_comp_sub_const]
      exact hC _⟩

variable {hW : IsJetSpace W hμ K}

/-- The spliced section: the two zeros moved apart by `T`, cut off and added. -/
def splicedSection (P₁ P₂ : Piece hW) (T : ℝ) : W :=
  hW.cut isCutoff_leftCutoff (hW.shift T P₁.sol) +
    hW.cut isCutoff_rightCutoff (hW.shift (-T) P₂.sol)

theorem leftCutoff_eq_zero {t : ℝ} (ht : -1 ≤ t) : leftCutoff t = 0 := by
  rw [leftCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem rightCutoff_eq_zero {t : ℝ} (ht : t ≤ 1) : rightCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- At almost every point the spliced section is one of the two cut-off zeros, the other one
being zero there. -/
theorem coeFn_splicedSection (P₁ P₂ : Piece hW) (T : ℝ) :
    ∀ᵐ q ∂μ, (splicedSection P₁ P₂ T : Lp (V × V × V) p μ) q =
      cutField leftCutoff q ((P₁.sol : Lp (V × V × V) p μ) (timeShift T q)) +
        cutField rightCutoff q ((P₂.sol : Lp (V × V × V) p μ) (timeShift (-T) q)) := by
  filter_upwards [Lp.coeFn_add (hW.cut isCutoff_leftCutoff (hW.shift T P₁.sol) : Lp (V × V × V) p μ)
      (hW.cut isCutoff_rightCutoff (hW.shift (-T) P₂.sol) : Lp (V × V × V) p μ),
    hW.coeFn_cut isCutoff_leftCutoff (hW.shift T P₁.sol),
    hW.coeFn_cut isCutoff_rightCutoff (hW.shift (-T) P₂.sol),
    coeFn_translation (hμ := hμ) T (P₁.sol : Lp (V × V × V) p μ),
    coeFn_translation (hμ := hμ) (-T) (P₂.sol : Lp (V × V × V) p μ)] with q h h₁ h₂ t₁ t₂
  rw [splicedSection, Submodule.coe_add, h, Pi.add_apply, h₁, h₂, hW.coe_shift, hW.coe_shift,
    t₁, t₂]

/-- The spliced section lies in the ball of the spliced coefficients. -/
theorem inBall_splicedSection (P₁ P₂ : Piece hW) {R : ℝ} (hJ : IsJoined P₁ P₂ R) (T : ℝ) :
    (spliceCoefficients hμ P₁.coeff P₂.coeff T).InBall hW.jets (splicedSection P₁ P₂ T) := by
  filter_upwards [coeFn_splicedSection P₁ P₂ T, hW.coeFn_jets (splicedSection P₁ P₂ T),
    (hμ T).quasiMeasurePreserving.ae P₁.ae_norm_sol_le,
    (hμ (-T)).quasiMeasurePreserving.ae P₂.ae_norm_sol_le] with q h hv h₁ h₂
  rw [mem_closedBall_zero_iff, hv.1, h, cutField_apply, cutField_apply]
  show ‖leftCutoff q.2 • _ + rightCutoff q.2 • _‖ ≤ min P₁.coeff.radius P₂.coeff.radius
  have hr := P₁.coeff.radius_pos
  rw [← hJ.radius_eq, min_self]
  rw [← hJ.radius_eq] at h₂
  rcases le_total q.2 0 with hq | hq
  · rw [rightCutoff_eq_zero (hq.trans zero_le_one), zero_smul, add_zero, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (isCutoff_leftCutoff.abs_le_one _)).trans
      (h₁.trans (by linarith))
  · rw [leftCutoff_eq_zero (by linarith), zero_smul, zero_add, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (isCutoff_rightCutoff.abs_le_one _)).trans
      (h₂.trans (by linarith))

end FloerAnalysis.GLUA
