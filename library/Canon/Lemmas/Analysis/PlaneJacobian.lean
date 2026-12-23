/-
The Jacobian determinant of a map of the plane of parameters into the plane, and local
injectivity and nondegeneracy of strictly differentiable maps of the plane of parameters.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Reidemeister.PlaneLines
import Canon.Lemmas.Reidemeister.CrossingBox
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The Jacobian determinant of a map of the plane of parameters

A map `P` of the plane of parameters `ℝ × ℝ` into the coordinate plane has the Jacobian
determinant `Skein.paramJac P`, the determinant of its two partial derivatives.  This file
collects the local facts about such maps which are used along the first axis of the plane of
parameters: a quantitative form of strict differentiability, injectivity on pairs of points
whose difference is not contracted by the derivative, in particular on pairs which are flat
(their second coordinates differ little compared to the first ones) and on all pairs near a
point where the Jacobian determinant does not vanish, and the fact that a derivative which does
not kill the first coordinate vector kills no flat vector nearby.

## Main results

* `Skein.paramJac`, `Skein.contDiffAt_paramJac`: the Jacobian determinant.
* `Skein.exists_pos_forall_norm_sub_le_of_hasStrictFDerivAt`: strict differentiability on the
  pairs of points of a ball.
* `Skein.exists_pos_forall_eq_of_flat`: injectivity on flat pairs.
* `Skein.exists_pos_forall_eq_of_paramJac_ne_zero`: injectivity near a point with nonzero
  Jacobian determinant.
* `Skein.exists_pos_forall_fderiv_ne_zero_of_flat`: nondegeneracy along flat directions.
-/

open Set Diagram
open scoped Topology

noncomputable section

namespace Skein

/-- The Jacobian determinant of a map of the plane of parameters into the plane: the determinant
of its two partial derivatives. -/
def paramJac (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : ℝ :=
  planeDet (fderiv ℝ P q (1, 0)) (fderiv ℝ P q (0, 1))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A strictly differentiable map is approximated by its derivative, up to any given factor of
the distance, on the pairs of points of a small ball. -/
theorem exists_pos_forall_norm_sub_le_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → V} {f' : X →L[ℝ] V} {x : X} (hf : HasStrictFDerivAt f f' x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y y', dist y x < ρ → dist y' x < ρ →
      ‖f y - f y' - f' (y - y')‖ ≤ ε * ‖y - y'‖ := by
  have h := hf.isLittleO.def hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ρ, hρ, fun y y' hy hy' => ?_⟩
  exact hball (show dist (y, y') (x, x) < ρ from by rw [Prod.dist_eq]; exact max_lt hy hy')

/-- A strictly differentiable map is injective on the pairs of points of a small ball whose
difference is not contracted too much by the derivative. -/
theorem exists_pos_forall_eq_of_hasStrictFDerivAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → V} {f' : X →L[ℝ] V} {x : X} (hf : HasStrictFDerivAt f f' x)
    {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y y', dist y x < ρ → dist y' x < ρ → c * ‖y - y'‖ ≤ ‖f' (y - y')‖ →
      f y = f y' → y = y' := by
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_norm_sub_le_of_hasStrictFDerivAt hf (half_pos hc)
  refine ⟨ρ, hρ, fun y y' hy hy' hle heq => ?_⟩
  have h1 := h y y' hy hy'
  rw [heq, sub_self, zero_sub, norm_neg] at h1
  have h2 : ‖y - y'‖ ≤ 0 := by nlinarith [norm_nonneg (y - y')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)

/-- A linear map of the plane of parameters is the combination of its values at the two
coordinate vectors. -/
theorem clm_prod_apply (L : ℝ × ℝ →L[ℝ] V) (x y : ℝ) :
    L (x, y) = x • L (1, 0) + y • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The points of the plane of parameters at distance less than `ρ` from a point of the first
axis: the points of the open square of size `ρ` about it. -/
theorem dist_prod_zero_lt_iff {q : ℝ × ℝ} {σ₁ ρ : ℝ} :
    dist q (σ₁, 0) < ρ ↔ |q.1 - σ₁| < ρ ∧ |q.2| < ρ := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]

/-- **Injectivity on flat pairs.**  A strictly differentiable map of the plane of parameters
whose derivative does not kill the first coordinate vector is injective on the pairs of points
of a small ball whose second coordinates differ by at most a small multiple of the difference
of the first coordinates. -/
theorem exists_pos_forall_eq_of_flat {P : ℝ × ℝ → V} {L : ℝ × ℝ →L[ℝ] V} {z₀ : ℝ × ℝ}
    (hP : HasStrictFDerivAt P L z₀) (hv : L (1, 0) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ q q' : ℝ × ℝ, dist q z₀ < ρ → dist q' z₀ < ρ →
      |q.2 - q'.2| ≤ κ * |q.1 - q'.1| → P q = P q' → q = q' := by
  have hv0 : 0 < ‖L (1, 0)‖ := norm_pos_iff.2 hv
  have hw0 : 0 ≤ ‖L (0, 1)‖ := norm_nonneg _
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_eq_of_hasStrictFDerivAt hP (half_pos hv0)
  have hκ0 : 0 < ‖L (1, 0)‖ / (4 * (‖L (0, 1)‖ + 1)) := by positivity
  refine ⟨ρ, hρ, min 1 (‖L (1, 0)‖ / (4 * (‖L (0, 1)‖ + 1))), lt_min one_pos hκ0,
    fun q q' hq hq' hflat heq => h q q' hq hq' ?_ heq⟩
  set κ := min 1 (‖L (1, 0)‖ / (4 * (‖L (0, 1)‖ + 1))) with hκ
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκpos : 0 < κ := lt_min one_pos hκ0
  have hκ2 : κ * ‖L (0, 1)‖ ≤ ‖L (1, 0)‖ / 4 := by
    have h1 : κ ≤ ‖L (1, 0)‖ / (4 * (‖L (0, 1)‖ + 1)) := min_le_right _ _
    have h2 : κ * (4 * (‖L (0, 1)‖ + 1)) ≤ ‖L (1, 0)‖ := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hx : ‖q - q'‖ = |q.1 - q'.1| := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_eq_left (hflat.trans ?_)
    nlinarith [abs_nonneg (q.1 - q'.1)]
  have hL : L (q - q') = (q.1 - q'.1) • L (1, 0) + (q.2 - q'.2) • L (0, 1) := by
    rw [← clm_prod_apply]
    rfl
  rw [hx, hL]
  have h1 : ‖(q.1 - q'.1) • L (1, 0)‖ - ‖(q.2 - q'.2) • L (0, 1)‖ ≤
      ‖(q.1 - q'.1) • L (1, 0) + (q.2 - q'.2) • L (0, 1)‖ := by
    have := norm_sub_norm_le ((q.1 - q'.1) • L (1, 0)) (-((q.2 - q'.2) • L (0, 1)))
    rwa [norm_neg, sub_neg_eq_add] at this
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : |q.2 - q'.2| * ‖L (0, 1)‖ ≤ |q.1 - q'.1| * (‖L (1, 0)‖ / 4) := by
    calc |q.2 - q'.2| * ‖L (0, 1)‖ ≤ κ * |q.1 - q'.1| * ‖L (0, 1)‖ :=
          mul_le_mul_of_nonneg_right hflat hw0
      _ = |q.1 - q'.1| * (κ * ‖L (0, 1)‖) := by ring
      _ ≤ |q.1 - q'.1| * (‖L (1, 0)‖ / 4) := mul_le_mul_of_nonneg_left hκ2 (abs_nonneg _)
  nlinarith [abs_nonneg (q.1 - q'.1)]

/-- **Nondegeneracy along flat directions.**  Let `f` be a continuously differentiable map of
the plane of parameters whose derivative at a point does not kill the first coordinate vector.
Then at the points of a small ball its derivative kills no vector whose second coordinate is at
most a small multiple of the first. -/
theorem exists_pos_forall_fderiv_ne_zero_of_flat {f : ℝ × ℝ → V} {z₀ : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f z₀) (hv : fderiv ℝ f z₀ (1, 0) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∀ q : ℝ × ℝ, dist q z₀ < ρ → ∀ a c : ℝ, a ≠ 0 →
      |c| ≤ κ * |a| → fderiv ℝ f q (a, c) ≠ 0 := by
  have hv0 : 0 < ‖fderiv ℝ f z₀ (1, 0)‖ := norm_pos_iff.2 hv
  have hcont : ContinuousAt (fderiv ℝ f) z₀ :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hcont (‖fderiv ℝ f z₀ (1, 0)‖ / 4)
    (by positivity)
  set M : ℝ := ‖fderiv ℝ f z₀‖ + ‖fderiv ℝ f z₀ (1, 0)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨ρ, hρ, ‖fderiv ℝ f z₀ (1, 0)‖ / (4 * M), by positivity, fun q hq a c ha hc h0 => ?_⟩
  have hd : ‖fderiv ℝ f q - fderiv ℝ f z₀‖ < ‖fderiv ℝ f z₀ (1, 0)‖ / 4 := by
    have := hball hq
    rwa [dist_eq_norm] at this
  have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have h1 : ‖fderiv ℝ f q (1, 0) - fderiv ℝ f z₀ (1, 0)‖ ≤ ‖fderiv ℝ f z₀ (1, 0)‖ / 4 := by
    have := (fderiv ℝ f q - fderiv ℝ f z₀).le_opNorm (1, 0)
    rw [h10, mul_one] at this
    exact this.trans hd.le
  have h2 : 3 * ‖fderiv ℝ f z₀ (1, 0)‖ / 4 ≤ ‖fderiv ℝ f q (1, 0)‖ := by
    have := norm_sub_norm_le (fderiv ℝ f z₀ (1, 0)) (fderiv ℝ f q (1, 0))
    rw [norm_sub_rev] at this
    linarith
  have h3 : ‖fderiv ℝ f q (0, 1)‖ ≤ M := by
    have h4 := (fderiv ℝ f q).le_opNorm (0, 1)
    rw [h01, mul_one] at h4
    have h5 : ‖fderiv ℝ f q‖ ≤ ‖fderiv ℝ f z₀‖ + ‖fderiv ℝ f q - fderiv ℝ f z₀‖ := by
      have := norm_add_le (fderiv ℝ f z₀) (fderiv ℝ f q - fderiv ℝ f z₀)
      rwa [add_sub_cancel] at this
    rw [hM]
    linarith
  rw [clm_prod_apply] at h0
  have h6 : a • fderiv ℝ f q (1, 0) = -(c • fderiv ℝ f q (0, 1)) := eq_neg_of_add_eq_zero_left h0
  have h7 : |a| * ‖fderiv ℝ f q (1, 0)‖ = |c| * ‖fderiv ℝ f q (0, 1)‖ := by
    have := congrArg norm h6
    rwa [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
  have ha0 : 0 < |a| := abs_pos.2 ha
  have h8 : |c| * ‖fderiv ℝ f q (0, 1)‖ ≤ |a| * (‖fderiv ℝ f z₀ (1, 0)‖ / 4) := by
    calc |c| * ‖fderiv ℝ f q (0, 1)‖ ≤ ‖fderiv ℝ f z₀ (1, 0)‖ / (4 * M) * |a| * M :=
          mul_le_mul hc h3 (norm_nonneg _) (by positivity)
      _ = |a| * (‖fderiv ℝ f z₀ (1, 0)‖ / 4) := by field_simp
  nlinarith

/-- The Jacobian determinant of a twice continuously differentiable map of the plane of
parameters into the plane is continuously differentiable. -/
theorem contDiffAt_paramJac {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {q : ℝ × ℝ}
    (hP : ContDiffAt ℝ 2 P q) : ContDiffAt ℝ 1 (paramJac P) q := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ P) q := hP.fderiv_right (m := 1) (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun z => fderiv ℝ P z (1, 0)) q := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun z => fderiv ℝ P z (0, 1)) q := hd.clm_apply contDiffAt_const
  have h3 : ContDiffAt ℝ 1
      (fun z => Reidemeister.Smooth.planeDetL (fderiv ℝ P z (1, 0)) (fderiv ℝ P z (0, 1))) q :=
    (Reidemeister.Smooth.planeDetL.contDiff.contDiffAt.comp q h1).clm_apply h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  simp [paramJac]

/-- A linear map of the plane of parameters into the plane whose values at the two coordinate
vectors have nonzero determinant increases the norm by a factor bounded below. -/
theorem exists_pos_forall_mul_norm_le_of_planeDet_ne_zero
    {L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} (hL : planeDet (L (1, 0)) (L (0, 1)) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ × ℝ, c * ‖x‖ ≤ ‖L x‖ := by
  set D := planeDet (L (1, 0)) (L (0, 1)) with hD
  have hD0 : 0 < |D| := abs_pos.2 hL
  set M : ℝ := ‖L (1, 0)‖ + ‖L (0, 1)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨|D| / M, by positivity, fun x => ?_⟩
  have hx : L x = x.1 • L (1, 0) + x.2 • L (0, 1) := clm_prod_apply L x.1 x.2
  have h1 : planeDet (L x) (L (0, 1)) = x.1 * D := by
    rw [hx, Reidemeister.planeDet_add_left, Reidemeister.planeDet_smul_left,
      Reidemeister.planeDet_smul_left, Reidemeister.planeDet_self, mul_zero, add_zero]
  have h2 : planeDet (L (1, 0)) (L x) = x.2 * D := by
    rw [hx, Reidemeister.planeDet_add_right, Reidemeister.planeDet_smul_right,
      Reidemeister.planeDet_smul_right, Reidemeister.planeDet_self, mul_zero, zero_add]
  have h3 : |x.1| * |D| ≤ ‖L x‖ * M := by
    rw [← abs_mul, ← h1]
    refine (Reidemeister.abs_planeDet_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [hM]; linarith [norm_nonneg (L (1, 0))])
      (norm_nonneg _)
  have h4 : |x.2| * |D| ≤ ‖L x‖ * M := by
    rw [← abs_mul, ← h2]
    refine (Reidemeister.abs_planeDet_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by rw [hM]; linarith [norm_nonneg (L (0, 1))])
      (norm_nonneg _)
  have h5 : ‖x‖ * |D| ≤ ‖L x‖ * M := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |x.1| |x.2| with h | h <;> rw [h.1] <;> assumption
  rw [div_mul_eq_mul_div, div_le_iff₀ hM0]
  linarith

/-- **Injectivity where the Jacobian determinant does not vanish.**  A strictly differentiable
map of the plane of parameters into the plane is injective on a small ball about a point where
its Jacobian determinant does not vanish. -/
theorem exists_pos_forall_eq_of_paramJac_ne_zero {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {z₀ : ℝ × ℝ} (hP : HasStrictFDerivAt P (fderiv ℝ P z₀) z₀) (hJ : paramJac P z₀ ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q q' : ℝ × ℝ, dist q z₀ < ρ → dist q' z₀ < ρ → P q = P q' → q = q' := by
  obtain ⟨c, hc, hle⟩ := exists_pos_forall_mul_norm_le_of_planeDet_ne_zero hJ
  obtain ⟨ρ, hρ, h⟩ := exists_pos_forall_eq_of_hasStrictFDerivAt hP hc
  exact ⟨ρ, hρ, fun q q' hq hq' heq => h q q' hq hq' (hle _) heq⟩

end Skein
