/-
The local picture of a map of the plane of parameters along the first axis, at and away from
its folds.
-/
import Canon.Lemmas.Analysis.FoldOffset

/-!
# The local picture along the first axis

One statement, `Skein.exists_fold_box`, collects what is needed about a smooth map `P` of the
plane of parameters into the plane near a point of the first axis: where its Jacobian
determinant does not vanish it is injective; where the Jacobian determinant has a simple zero
along the axis (a fold), a point of the axis and a point off the axis with the same image have
independent velocities (`Skein.exists_forall_planeDet_ne_zero_of_fold`); and in both cases `P`
is injective on flat pairs of points and nondegenerate along flat directions.
-/

open Set Diagram
open scoped Topology

noncomputable section

namespace Skein

/-- **The local picture of a map of the plane of parameters along the first axis.**  Let `P` be
a twice continuously differentiable map of the plane of parameters into the plane near the point
`(σ₁, 0)` of the first axis, whose restriction to the axis has nonzero velocity there, and
suppose that the Jacobian determinant of `P`, if it vanishes at the point, has nonzero
derivative along the axis.  Then for every bound `K` there are a size `ρ` and a slope `κ` such
that on the square of size `ρ` about the point:

* `P` is twice continuously differentiable;
* a point of the axis and a point at a height `h > 0` with the same image have independent
  images of the velocities `(1, 0)` and `(a, c)`, if `|c| ≤ K h |a|` and `a ≠ 0`;
* two points whose heights differ by at most `κ` times the difference of their first
  coordinates have different images, unless they are equal;
* the derivative of `P` kills no vector `(a, c)` with `a ≠ 0`, `|c| ≤ κ |a|`, and neither does
  the derivative of the Jacobian determinant at its zeros. -/
theorem exists_fold_box {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {σ₁ : ℝ}
    (hP : ContDiffAt ℝ 2 P (σ₁, 0)) (hv : fderiv ℝ P (σ₁, 0) (1, 0) ≠ 0)
    (hT : paramJac P (σ₁, 0) = 0 → fderiv ℝ (paramJac P) (σ₁, 0) (1, 0) ≠ 0) (K : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧
      (∀ q : ℝ × ℝ, |q.1 - σ₁| < ρ → |q.2| < ρ → ContDiffAt ℝ 2 P q) ∧
      (∀ σ σ' h a c : ℝ, |σ - σ₁| < ρ → |σ' - σ₁| < ρ → 0 < h → h < ρ → a ≠ 0 →
        |c| ≤ K * h * |a| → P (σ, 0) = P (σ', h) →
        planeDet (fderiv ℝ P (σ, 0) (1, 0)) (fderiv ℝ P (σ', h) (a, c)) ≠ 0) ∧
      (∀ q q' : ℝ × ℝ, |q.1 - σ₁| < ρ → |q.2| < ρ → |q'.1 - σ₁| < ρ → |q'.2| < ρ →
        |q.2 - q'.2| ≤ κ * |q.1 - q'.1| → P q = P q' → q = q') ∧
      ∀ q : ℝ × ℝ, |q.1 - σ₁| < ρ → |q.2| < ρ → ∀ a c : ℝ, a ≠ 0 → |c| ≤ κ * |a| →
        fderiv ℝ P q (a, c) ≠ 0 ∧ (paramJac P q = 0 → fderiv ℝ (paramJac P) q (a, c) ≠ 0) := by
  have hstrict : HasStrictFDerivAt P (fderiv ℝ P (σ₁, 0)) (σ₁, 0) :=
    hP.hasStrictFDerivAt (by norm_num)
  -- smoothness near the point
  obtain ⟨ρ₀, hρ₀, h₀⟩ := Metric.eventually_nhds_iff.1 (hP.eventually (by norm_num))
  -- flat pairs
  obtain ⟨ρ₁, hρ₁, κ₁, hκ₁, h₁⟩ := exists_pos_forall_eq_of_flat hstrict hv
  -- flat directions
  obtain ⟨ρ₂, hρ₂, κ₂, hκ₂, h₂⟩ :=
    exists_pos_forall_fderiv_ne_zero_of_flat (hP.of_le (by norm_num)) hv
  -- the axis and the points above it
  obtain ⟨ρ₃, hρ₃, h₃⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ σ' h a c : ℝ, |σ - σ₁| < ρ → |σ' - σ₁| < ρ →
      0 < h → h < ρ → a ≠ 0 → |c| ≤ K * h * |a| → P (σ, 0) = P (σ', h) →
      planeDet (fderiv ℝ P (σ, 0) (1, 0)) (fderiv ℝ P (σ', h) (a, c)) ≠ 0 := by
    by_cases h0 : paramJac P (σ₁, 0) = 0
    · exact exists_forall_planeDet_ne_zero_of_fold hP hv h0 (hT h0) K
    · obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_eq_of_paramJac_ne_zero hstrict h0
      refine ⟨ρ, hρ, fun σ σ' h' a c hσ hσ' hh hhρ _ _ heq => ?_⟩
      have := h (σ, 0) (σ', h') (dist_prod_zero_lt_iff.2 ⟨hσ, by simpa using hρ⟩)
        (dist_prod_zero_lt_iff.2 ⟨hσ', by rw [abs_of_pos hh]; exact hhρ⟩) heq
      exact absurd (congrArg Prod.snd this).symm hh.ne'
  -- the zeros of the Jacobian determinant
  obtain ⟨ρ₄, hρ₄, κ₄, hκ₄, h₄⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ q : ℝ × ℝ,
      dist q (σ₁, 0) < ρ → ∀ a c : ℝ, a ≠ 0 → |c| ≤ κ * |a| → paramJac P q = 0 →
      fderiv ℝ (paramJac P) q (a, c) ≠ 0 := by
    by_cases h0 : paramJac P (σ₁, 0) = 0
    · obtain ⟨ρ, hρ, κ, hκ, h⟩ :=
        exists_pos_forall_fderiv_ne_zero_of_flat (contDiffAt_paramJac hP) (hT h0)
      exact ⟨ρ, hρ, κ, hκ, fun q hq a c ha hc _ => h q hq a c ha hc⟩
    · have hcont : ContinuousAt (paramJac P) (σ₁, 0) := (contDiffAt_paramJac hP).continuousAt
      obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne h0)
      exact ⟨ρ, hρ, 1, one_pos, fun q hq a c _ _ hq0 => absurd hq0 (h hq)⟩
  refine ⟨min (min ρ₀ ρ₁) (min ρ₂ (min ρ₃ ρ₄)), by positivity, min κ₁ (min κ₂ κ₄), by positivity,
    fun q hq1 hq2 => ?_, fun σ σ' h a c hσ hσ' hh hhρ ha hc heq => ?_,
    fun q q' hq1 hq2 hq1' hq2' hflat heq => ?_, fun q hq1 hq2 a c ha hc => ⟨?_, ?_⟩⟩
  · exact h₀ (dist_prod_zero_lt_iff.2 ⟨hq1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      hq2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
  · have hle : min (min ρ₀ ρ₁) (min ρ₂ (min ρ₃ ρ₄)) ≤ ρ₃ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact h₃ σ σ' h a c (hσ.trans_le hle) (hσ'.trans_le hle) hh (hhρ.trans_le hle) ha hc heq
  · have hle : min (min ρ₀ ρ₁) (min ρ₂ (min ρ₃ ρ₄)) ≤ ρ₁ :=
      (min_le_left _ _).trans (min_le_right _ _)
    refine h₁ q q' (dist_prod_zero_lt_iff.2 ⟨hq1.trans_le hle, hq2.trans_le hle⟩)
      (dist_prod_zero_lt_iff.2 ⟨hq1'.trans_le hle, hq2'.trans_le hle⟩) (hflat.trans ?_) heq
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
  · have hle : min (min ρ₀ ρ₁) (min ρ₂ (min ρ₃ ρ₄)) ≤ ρ₂ :=
      (min_le_right _ _).trans (min_le_left _ _)
    refine h₂ q (dist_prod_zero_lt_iff.2 ⟨hq1.trans_le hle, hq2.trans_le hle⟩) a c ha
      (hc.trans ?_)
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (abs_nonneg _)
  · have hle : min (min ρ₀ ρ₁) (min ρ₂ (min ρ₃ ρ₄)) ≤ ρ₄ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine h₄ q (dist_prod_zero_lt_iff.2 ⟨hq1.trans_le hle, hq2.trans_le hle⟩) a c ha
      (hc.trans ?_)
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (abs_nonneg _)

end Skein
