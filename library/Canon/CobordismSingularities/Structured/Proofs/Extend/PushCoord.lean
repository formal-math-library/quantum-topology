import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pushing a half-line towards its end point

The map `push W d` of the half-line `0 ≤ y` collapses `[0, d]` to the end point, is the
translation by `d` up to `3 * W` and the identity from `4 * W` on.  Beyond `d` it is a smooth
increasing function with rate at least one, whose inverse is smooth in the depth as well.

## Main definitions

* `CobordismSingularities.Extend.push W d`: the map, extended by zero to the negative numbers.
* `CobordismSingularities.Extend.pushRate W d`: its derivative, one where it is constant.
* `CobordismSingularities.Extend.oddPush W d`: the odd extension.
* `CobordismSingularities.Extend.pushInv W d`: the inverse of the branch beyond `d`.

## Main results

* `CobordismSingularities.Extend.contDiff_pushInv`: the inverse is jointly smooth.
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

/-- One up to three, zero from four on. -/
def pushCutoff (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (u - 3)

/-- The branch beyond the depth: less by the cut-off multiple of the depth. -/
def pushLine (W d y : ℝ) : ℝ :=
  y - d * pushCutoff (y / W)

/-- The map which collapses `[0, d]` and is the branch beyond. -/
def push (W d y : ℝ) : ℝ :=
  max 0 (pushLine W d y)

/-- The derivative of the branch. -/
def pushRate (W d y : ℝ) : ℝ :=
  1 - d / W * deriv pushCutoff (y / W)

/-- The odd extension from the half-line. -/
def oddPush (W d y : ℝ) : ℝ :=
  push W d y - push W d (-y)

/-- The inverse of the branch. -/
def pushInv (W d : ℝ) : ℝ → ℝ :=
  invFun (pushLine W d)

/-- The cut-off is smooth. -/
theorem contDiff_pushCutoff : ContDiff ℝ ∞ pushCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

/-- The cut-off lies between zero and one. -/
theorem pushCutoff_mem (u : ℝ) : pushCutoff u ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The cut-off is one up to three. -/
theorem pushCutoff_of_le {u : ℝ} (h : u ≤ 3) : pushCutoff u = 1 := by
  simp [pushCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The cut-off is zero from four on. -/
theorem pushCutoff_of_ge {u : ℝ} (h : 4 ≤ u) : pushCutoff u = 0 := by
  simp [pushCutoff, Real.smoothTransition.one_of_one_le (show 1 ≤ u - 3 by linarith)]

/-- The cut-off decreases. -/
theorem deriv_pushCutoff_nonpos (u : ℝ) : deriv pushCutoff u ≤ 0 :=
  Antitone.deriv_nonpos (fun a b h =>
    sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1)

/-- Up to three the cut-off has derivative zero. -/
theorem deriv_pushCutoff_of_le {u : ℝ} (h : u ≤ 3) : deriv pushCutoff u = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v =>
    (pushCutoff_mem v).2.trans_eq (pushCutoff_of_le h).symm)

/-- From four on the cut-off has derivative zero. -/
theorem deriv_pushCutoff_of_ge {u : ℝ} (h : 4 ≤ u) : deriv pushCutoff u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v =>
    (pushCutoff_of_ge h).trans_le (pushCutoff_mem v).1)

variable {W d y : ℝ}

/-- The branch is smooth in the depth and the point. -/
theorem contDiff_pushLine (W : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushLine W q.1 q.2 :=
  contDiff_snd.sub (contDiff_fst.mul (contDiff_pushCutoff.comp (contDiff_snd.div_const W)))

/-- The derivative of the branch. -/
theorem hasDerivAt_pushLine (W d y : ℝ) :
    HasDerivAt (pushLine W d) (pushRate W d y) y := by
  have h := ((contDiff_pushCutoff.differentiable (by simp)) (y / W)).hasDerivAt.comp y
    ((hasDerivAt_id y).div_const W)
  exact ((hasDerivAt_id y).sub (h.const_mul d)).congr_deriv (by simp [pushRate]; ring)

/-- The rate is continuous in the depth and the point. -/
theorem continuous_pushRate (W : ℝ) : Continuous fun q : ℝ × ℝ => pushRate W q.1 q.2 :=
  continuous_const.sub ((continuous_fst.div_const W).mul
    ((contDiff_pushCutoff.continuous_deriv (by simp)).comp (continuous_snd.div_const W)))

/-- The rate is at least one. -/
theorem one_le_pushRate (hW : 0 < W) (hd : 0 ≤ d) (y : ℝ) : 1 ≤ pushRate W d y :=
  le_sub_self_iff 1 |>.2 (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hd hW.le)
    (deriv_pushCutoff_nonpos _))

/-- Up to three widths the rate is one. -/
theorem pushRate_of_le (hW : 0 < W) (h : y ≤ 3 * W) (d : ℝ) : pushRate W d y = 1 := by
  simp [pushRate, deriv_pushCutoff_of_le ((div_le_iff₀ hW).2 h)]

/-- From four widths on the rate is one. -/
theorem pushRate_of_ge (hW : 0 < W) (h : 4 * W ≤ y) (d : ℝ) : pushRate W d y = 1 := by
  simp [pushRate, deriv_pushCutoff_of_ge ((le_div_iff₀ hW).2 h)]

/-- The branch is increasing. -/
theorem strictMono_pushLine (hW : 0 < W) (hd : 0 ≤ d) : StrictMono (pushLine W d) :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_pushLine W d y).deriv]
    exact one_pos.trans_le (one_le_pushRate hW hd y)

/-- The branch lowers by at most the depth. -/
theorem pushLine_mem (hd : 0 ≤ d) (W y : ℝ) : pushLine W d y ∈ Icc (y - d) y :=
  ⟨sub_le_sub_left (mul_le_of_le_one_right hd (pushCutoff_mem _).2) y,
    sub_le_self y (mul_nonneg hd (pushCutoff_mem _).1)⟩

/-- Up to three widths the branch is the translation. -/
theorem pushLine_of_le (hW : 0 < W) (h : y ≤ 3 * W) (d : ℝ) : pushLine W d y = y - d := by
  rw [pushLine, pushCutoff_of_le ((div_le_iff₀ hW).2 h), mul_one]

/-- From four widths on the branch is the identity. -/
theorem pushLine_of_ge (hW : 0 < W) (h : 4 * W ≤ y) (d : ℝ) : pushLine W d y = y := by
  rw [pushLine, pushCutoff_of_ge ((le_div_iff₀ hW).2 h), mul_zero, sub_zero]

/-- The values are not negative. -/
theorem push_nonneg (W d y : ℝ) : 0 ≤ push W d y :=
  le_max_left _ _

/-- The map is continuous in the depth and the point. -/
theorem continuous_push (W : ℝ) : Continuous fun q : ℝ × ℝ => push W q.1 q.2 :=
  continuous_const.max (contDiff_pushLine W).continuous

/-- Beyond the depth the map is the branch. -/
theorem push_of_le (hd : 0 ≤ d) (h : d ≤ y) : push W d y = pushLine W d y :=
  max_eq_right (le_trans (sub_nonneg.2 h) (pushLine_mem hd W y).1)

/-- Up to the depth the map vanishes. -/
theorem push_eq_zero (hW : 0 < W) (hd : d ≤ 3 * W) (h : y ≤ d) : push W d y = 0 :=
  max_eq_left (by rw [pushLine_of_le hW (h.trans hd)]; exact sub_nonpos.2 h)

/-- Points are moved towards the end point. -/
theorem push_le (hd : 0 ≤ d) (W : ℝ) (h : 0 ≤ y) : push W d y ≤ y :=
  max_le h (pushLine_mem hd W y).2

/-- From four widths on the map is the identity. -/
theorem push_of_ge (hW : 0 < W) (hd : 0 ≤ d) (hd' : d ≤ 4 * W) (h : 4 * W ≤ y) :
    push W d y = y := by
  rw [push_of_le hd (hd'.trans h), pushLine_of_ge hW h]

/-- The odd extension is odd. -/
theorem oddPush_neg (W d y : ℝ) : oddPush W d (-y) = -oddPush W d y := by
  simp [oddPush]

/-- On the half-line the odd extension is the map. -/
theorem oddPush_of_nonneg (hW : 0 < W) (hd : 0 ≤ d) (hd' : d ≤ 3 * W) (h : 0 ≤ y) :
    oddPush W d y = push W d y := by
  rw [oddPush, push_eq_zero hW hd' (by linarith : -y ≤ d), sub_zero]

/-- On the negative half-line the odd extension is the reflected map. -/
theorem oddPush_of_nonpos (hW : 0 < W) (hd : 0 ≤ d) (hd' : d ≤ 3 * W) (h : y ≤ 0) :
    oddPush W d y = -push W d (-y) := by
  rw [← oddPush_of_nonneg hW hd hd' (neg_nonneg.2 h), oddPush_neg, neg_neg]

/-- The branch is onto the line. -/
theorem bijective_pushLine (hW : 0 < W) (hd : 0 ≤ d) : Bijective (pushLine W d) := by
  refine ⟨(strictMono_pushLine hW hd).injective, fun u => ?_⟩
  obtain ⟨y, -, hy⟩ := intermediate_value_Icc (le_add_of_nonneg_right hd)
    ((contDiff_pushLine W).continuous.comp (Continuous.prodMk_right d)).continuousOn
    (show u ∈ Icc (pushLine W d u) (pushLine W d (u + d)) from
      ⟨(pushLine_mem hd W u).2, by linarith [(pushLine_mem hd W (u + d)).1]⟩)
  exact ⟨y, hy⟩

/-- The inverse followed by the branch. -/
theorem pushLine_pushInv (hW : 0 < W) (hd : 0 ≤ d) (u : ℝ) :
    pushLine W d (pushInv W d u) = u :=
  rightInverse_invFun (bijective_pushLine hW hd).surjective u

/-- The branch followed by the inverse. -/
theorem pushInv_pushLine (hW : 0 < W) (hd : 0 ≤ d) (y : ℝ) :
    pushInv W d (pushLine W d y) = y :=
  leftInverse_invFun (bijective_pushLine hW hd).injective y

/-- The inverse goes beyond the depth. -/
theorem lt_pushInv (hW : 0 < W) (hd : 0 ≤ d) (hd' : d ≤ 3 * W) {u : ℝ} (hu : 0 < u) :
    d < pushInv W d u := by
  refine (strictMono_pushLine hW hd).lt_iff_lt.1 ?_
  rwa [pushLine_pushInv hW hd, pushLine_of_le hW hd', sub_self]

/-- **The inverse is smooth in the parameter of a smooth depth and the point.** -/
theorem contDiff_pushInv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (hW : 0 < W) {τ : P → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ0 : ∀ e, 0 ≤ τ e) :
    ContDiff ℝ ∞ fun q : P × ℝ => pushInv W (τ q.1) q.2 := by
  let f : P × ℝ → P × ℝ := fun q => (q.1, pushLine W (τ q.1) q.2)
  have hline : ContDiff ℝ ∞ fun q : P × ℝ => pushLine W (τ q.1) q.2 :=
    (contDiff_pushLine W).comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk hline
  let A : P × ℝ → P →L[ℝ] ℝ := fun q =>
    (fderiv ℝ (fun q : P × ℝ => pushLine W (τ q.1) q.2) q).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hr : ∀ q : P × ℝ, pushRate W (τ q.1) q.2 ≠ 0 := fun q =>
    (one_pos.trans_le (one_le_pushRate hW (hτ0 _) _)).ne'
  let f' : P × ℝ → (P × ℝ) ≃L[ℝ] P × ℝ := fun q => ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ P ℝ).prod ((A q).comp (ContinuousLinearMap.fst ℝ P ℝ) +
      pushRate W (τ q.1) q.2 • ContinuousLinearMap.snd ℝ P ℝ))
    ((ContinuousLinearMap.fst ℝ P ℝ).prod ((pushRate W (τ q.1) q.2)⁻¹ •
      (ContinuousLinearMap.snd ℝ P ℝ - (A q).comp (ContinuousLinearMap.fst ℝ P ℝ))))
    (fun v => Prod.ext rfl (by simp [hr q]))
    (fun v => Prod.ext rfl (by simp [hr q]))
  have hf' : ∀ q, HasFDerivAt f (f' q : P × ℝ →L[ℝ] P × ℝ) q := fun q => by
    have hL := ((hline.differentiable (by simp)) q).hasFDerivAt
    have hc : HasDerivAt (fun a : ℝ => (q.1, a)) ((0 : P), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have h01 : fderiv ℝ (fun q : P × ℝ => pushLine W (τ q.1) q.2) q (0, 1) =
        pushRate W (τ q.1) q.2 :=
      (HasFDerivAt.comp_hasDerivAt q.2
        (l := fun q : P × ℝ => pushLine W (τ q.1) q.2) hL hc).unique
        (hasDerivAt_pushLine W (τ q.1) q.2)
    refine (hasFDerivAt_fst.prodMk hL).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Prod.ext rfl ?_
    have hv : v = (v.1, 0) + v.2 • ((0 : P), (1 : ℝ)) := by simp
    show fderiv ℝ _ q v = fderiv ℝ _ q (v.1, 0) + pushRate W (τ q.1) q.2 * v.2
    conv_lhs => rw [hv, map_add, map_smul, h01, smul_eq_mul, mul_comm]
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictFDerivAt_equiv (f' := f') fun q =>
    hf.contDiffAt.hasStrictFDerivAt' (hf' q) (by simp)
  let g : P × ℝ ≃ P × ℝ :=
    { toFun := f
      invFun := fun q => (q.1, pushInv W (τ q.1) q.2)
      left_inv := fun q => Prod.ext rfl (pushInv_pushLine hW (hτ0 _) _)
      right_inv := fun q => Prod.ext rfl (pushLine_pushInv hW (hτ0 _) _) }
  have h := (g.toHomeomorphOfContinuousOpen hf.continuous hopen).contDiff_symm hf' hf
  exact contDiff_snd.comp h

end CobordismSingularities.Extend
