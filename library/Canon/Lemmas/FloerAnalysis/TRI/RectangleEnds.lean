/-
The ends of a rectangle as parametrisations of parts of the disc.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.CornerMap
import Canon.Lemmas.FloerAnalysis.TRI.MovingEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCompactness

/-!
# The ends of a rectangle

A rectangle is the disc with the vertices `-i`, `i` and two points `stripMap (c i)` of its left
half circle.  At the puncture `c i` it has a coordinate written without a logarithm, with the end
at `t = ∞` at the vertex.  The ends at `±i`, started beyond the height of a puncture, avoid its
vertex and `±i`.

## Main definitions

* `FloerAnalysis.punctureEnd c τ`: the end at the puncture `c i`, started at the time `τ`.
* `FloerAnalysis.stripEnd σ τ`: the ends at `±i`, started at the time `τ`.
* `FloerAnalysis.heightPoint c`: the vertex of the puncture.

## Main results

* `FloerAnalysis.exists_dist_stripEnd_lt`, `FloerAnalysis.stripEnd_notMem`: the ends at `±i`.
-/

open Complex Set Filter Topology
open HeegaardFloer (stripMap stripInv stripMap_ne_neg_I exp_pi_I_mul_add_I_ne_zero)
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- The point of the disc with the coordinate `w` at the puncture `c i`, written without a
logarithm. -/
def puncturePoint (c : ℝ) (w : ℂ) : ℂ :=
  -I * ((Real.exp (-(π * c)) : ℂ) * (cexp (π * I * w) - 1) - I * cexp (π * I * w)) /
    ((Real.exp (-(π * c)) : ℂ) * (cexp (π * I * w) - 1) + I * cexp (π * I * w))

/-- The exponential of a point of the closed strip lies in the closed upper half plane. -/
theorem im_exp_pi_I_mul_nonneg {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    0 ≤ (cexp (π * I * w)).im := by
  rw [exp_im]
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    mul_im, add_zero, zero_sub, zero_add]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hw.1) (mul_le_of_le_one_right Real.pi_pos.le hw.2))

/-- The denominator of a puncture point does not vanish on the strip. -/
theorem puncturePoint_den_ne_zero (c : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    (Real.exp (-(π * c)) : ℂ) * (cexp (π * I * w) - 1) + I * cexp (π * I * w) ≠ 0 := by
  intro h
  have hq := im_exp_pi_I_mul_nonneg hw
  set q := cexp (π * I * w)
  set E := Real.exp (-(π * c))
  have hE : 0 < E := Real.exp_pos _
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [add_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_zero,
    I_re, zero_mul, I_im, one_mul, zero_sub, zero_re, add_im, mul_im, zero_add, add_zero,
    zero_im] at h1 h2
  nlinarith [mul_nonneg (sq_nonneg E) hq]

/-- A puncture point lies in the closed disc. -/
theorem norm_puncturePoint_le (c : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖puncturePoint c w‖ ≤ 1 := by
  have hq := im_exp_pi_I_mul_nonneg hw
  rw [puncturePoint, norm_div, norm_mul, norm_neg, norm_I, one_mul,
    div_le_one (norm_pos_iff.2 (puncturePoint_den_ne_zero c hw)), norm_def, norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    one_re, one_im, I_re, I_im, zero_mul, one_mul, sub_zero, add_zero, zero_sub, zero_add]
  nlinarith [mul_nonneg (Real.exp_pos (-(π * c))).le hq]

/-- The coordinates at a puncture are holomorphic on the closed strip. -/
theorem differentiableAt_puncturePoint (c : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℂ (puncturePoint c) w := by
  have h := puncturePoint_den_ne_zero c hw
  unfold puncturePoint
  fun_prop (disch := exact h)

/-- The point with a given coordinate is the point of the strip it comes from. -/
theorem puncturePoint_eq {c : ℝ} {w z : ℂ} (h : cexp (-(π * I * w)) = 1 - cornerExp c z) :
    puncturePoint c w = stripMap z := by
  set q := cexp (π * I * w) with hq
  have hq0 : q ≠ 0 := exp_ne_zero _
  have he : cornerExp c z = 1 - q⁻¹ := by rw [hq, ← Complex.exp_neg, h, sub_sub_cancel]
  have hz : cexp (π * I * z) = (Real.exp (-(π * c)) : ℂ) * (1 - q⁻¹) := by
    rw [← he, cornerExp, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (c : ℂ) * π * I_mul_I
  rw [puncturePoint, stripMap, hz, ← hq]
  have hn : (Real.exp (-(π * c)) : ℂ) * (q - 1) - I * q =
      q * ((Real.exp (-(π * c)) : ℂ) * (1 - q⁻¹) - I) := by
    field_simp
  have hd : (Real.exp (-(π * c)) : ℂ) * (q - 1) + I * q =
      q * ((Real.exp (-(π * c)) : ℂ) * (1 - q⁻¹) + I) := by
    field_simp
  rw [hn, hd, mul_left_comm, mul_div_mul_left _ _ hq0]

/-- The vertex of the puncture `c i`. -/
def heightPoint (c : ℝ) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨stripMap (c * I), StripDisc.stripMap_mem_closedBall (by simp)⟩

/-- The vertex depends continuously on the puncture. -/
theorem continuous_heightPoint : Continuous heightPoint := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun c => ?_) _
  exact ContinuousAt.comp (f := fun c : ℝ => (c : ℂ) * I) (x := c)
    (StripDisc.contDiffAt_stripMap (n := 0)
      (exp_pi_I_mul_add_I_ne_zero (by simp) (by simp))).continuousAt
    (by fun_prop)

/-- The points of the end at a puncture, continuous also in the puncture. -/
theorem continuous_puncturePoint :
    Continuous fun a : ℝ × (Icc (0 : ℝ) 1 × ℝ) =>
      puncturePoint a.1 ((a.2.1 : ℝ) - (a.2.2 : ℂ) * I) := by
  unfold puncturePoint
  refine Continuous.div (by fun_prop) (by fun_prop) fun a => ?_
  exact puncturePoint_den_ne_zero _ (by simp)

/-- The end at the puncture `c i`, started at the time `τ`. -/
def punctureEnd (c τ : ℝ) : C(Icc (0 : ℝ) 1 × ℝ, Metric.closedBall (0 : ℂ) 1) where
  toFun p := ⟨puncturePoint c ((p.1 : ℝ) - ((p.2 + τ : ℝ) : ℂ) * I),
    mem_closedBall_zero_iff.2 (norm_puncturePoint_le c (by simp))⟩
  continuous_toFun := (continuous_puncturePoint.comp
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.add continuous_const))))
    |>.subtype_mk _

/-- The end at `σ i`, started at the time `τ`. -/
def stripEnd (σ τ : ℝ) : C(Icc (0 : ℝ) 1 × ℝ, Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun p => endPoint 1 σ (p.1, p.2 + τ),
    (continuous_endPoint 1 σ).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩

/-- The ends at `±i` tend to them. -/
theorem exists_dist_stripEnd_lt {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ s t, T ≤ t → dist (stripEnd σ τ (s, t)) (endVertex 1 σ hσ) < ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1
    (tendsto_endSlice 1 hσ (ContinuousMap.id _)) ε hε)
  exact ⟨T - τ, fun s t ht => (ContinuousMap.dist_apply_le_dist s).trans_lt
    (hT (t + τ) (by linarith))⟩

/-- An end at `±i`, started beyond the height of a puncture, avoids `±i` and its vertex. -/
theorem stripEnd_notMem {σ τ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (hc : σ * c ≤ τ) (s : Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    (stripEnd σ τ (s, t) : ℂ) ∉ ({-I, (heightPoint c : ℂ), I} : Set ℂ) := by
  set w : ℂ := (s : ℝ) + (σ * (t + τ) : ℝ) * I with hw
  have hz : w.re ∈ Icc (0 : ℝ) 1 := by simp [hw]
  have he : (stripEnd σ τ (s, t) : ℂ) = stripMap w := by simp [stripEnd, endPoint, hw]
  rw [he]
  simp only [heightPoint, mem_insert_iff, mem_singleton_iff, not_or]
  refine ⟨stripMap_ne_neg_I (exp_pi_I_mul_add_I_ne_zero hz.1 hz.2), fun h => ?_,
    stripMap_ne_I hz⟩
  have hzb := congrArg stripInv h
  rw [stripInv_stripMap hz, stripInv_stripMap (by simp)] at hzb
  have := congrArg Complex.im hzb
  simp [hw] at this
  rcases hσ with rfl | rfl <;> linarith

end FloerAnalysis
