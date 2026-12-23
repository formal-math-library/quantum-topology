/-
Static changes of frame on an interval.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MiddleTurn
import Canon.Lemmas.FloerAnalysis.SquareStrip.StaticTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedTurns

/-!
# Static changes of frame on an interval

A frame of the trivial bundle over a wide strip which does not depend on the time and is the
identity at the edges is a turn of the values of paths, for each unit of time.

## Main definitions

* `FloerAnalysis.Orientation.IsInnerFrame`: frames which are the identity at the edges.
* `FloerAnalysis.Orientation.onHermitian`: frames as maps of vectors with an inner product.

## Main results

* `FloerAnalysis.Orientation.IsInnerFrame.exists_isFrameTurn`: frames act on the functions on the
  interval.
* `FloerAnalysis.Orientation.IsInnerFrame.isTurn`: **static changes of frame** are turns.
* `FloerAnalysis.Orientation.IsFrameMul.adjoint_eq`: adjoint frames.
* `FloerAnalysis.Orientation.isInnerFrame_middleTurn`: whole turns in the middle of the strip.
-/

open MeasureTheory Set Complex
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ} {l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {α β : ℝ}
  {g g' c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}

/-- The complex linear frames `l` are the identity at the edges `α` and `β` of the strip, and far
away. -/
structure IsInnerFrame (α β : ℝ) (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiff : ContDiff ℝ ∞ l
  hasCompactSupport : HasCompactSupport fun s => l s - 1
  isUnit (s : ℝ) : IsUnit (l s)
  commute (s : ℝ) : Commute (l s) (Gauge.mulI d)
  left : l α = 1
  right : l β = 1

/-- Frames whose product is the identity are adjoint if they are so at each point. -/
theorem IsFrameMul.adjoint_eq (h : IsFrameMul l g) (h' : IsFrameMul l' g')
    (hl : ∀ s ∈ Icc α β, ∀ v w, inner ℝ (hermitian d (l s v)) (hermitian d w) =
      inner ℝ (hermitian d v) (hermitian d (l' s w))) : ContinuousLinearMap.adjoint g = g' := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f f' => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h' (eq_hermitian f), h (eq_hermitian f'), ae_restrict_mem measurableSet_Icc]
    with s h1 h2 hs
  have h3 := hl s hs ((hermitian d).symm (f' s)) ((hermitian d).symm (f s))
  rw [(hermitian d).apply_symm_apply, (hermitian d).apply_symm_apply] at h3
  rw [h1, h2]
  exact (real_inner_comm _ _).trans (h3.symm.trans (real_inner_comm _ _))

/-- Frames as maps of vectors with the Hermitian inner product. -/
def onHermitian : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ]
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  ((hermitian d).arrowCongr (hermitian d)).toContinuousLinearMap

theorem onHermitian_hermitian (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) :
    onHermitian A (hermitian d v) = hermitian d (A v) :=
  congrArg (fun v => hermitian d (A v)) ((hermitian d).symm_apply_apply v)

theorem onHermitian_neg_mulI (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    onHermitian (-(Gauge.mulI d * A)) = -(I • onHermitian A) := map_neg onHermitian _

private theorem isFrameMul_fibreMul
    {w : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hw : ∀ s ∈ Icc α β, w s = onHermitian (l s)) :
    IsFrameMul l (fibreMul (volume.restrict (Icc α β)) 2 w) := fun f v hf => by
  filter_upwards [coeFn_fibreMul w f, hf, ae_restrict_mem measurableSet_Icc] with s h1 h2 hs
  rw [h1, h2, hw s hs, onHermitian_hermitian]

private theorem exists_bounded {f : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : Continuous f)
    (h : HasCompactSupport f) :
    ∃ w : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      ∀ s, w s = onHermitian (f s) := by
  have h1 : Continuous fun s => onHermitian (f s) := onHermitian.continuous.comp hf
  obtain ⟨C, hC⟩ := h1.bounded_above_of_compact_support (h.comp_left (map_zero onHermitian))
  exact ⟨.ofNormedAddCommGroup _ h1 C hC, fun _ => rfl⟩

namespace IsInnerFrame

variable (h : IsInnerFrame α β l)
include h

/-- Inverse frames. -/
theorem inverse : IsInnerFrame α β fun s => Ring.inverse (l s) where
  contDiff := contDiff_iff_contDiffAt.2 fun s => by
    obtain ⟨u, hu⟩ := h.isUnit s
    have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
    rw [hu] at h1
    exact h1.comp s h.contDiff.contDiffAt
  hasCompactSupport := h.hasCompactSupport.mono fun s hs h1 => hs <| by
    change Ring.inverse (l s) - 1 = 0
    rw [sub_eq_zero.1 h1, Ring.inverse_one, sub_self]
  isUnit s := (h.isUnit s).ringInverse
  commute s := by
    obtain ⟨u, hu⟩ := h.isUnit s
    rw [← hu, Ring.inverse_unit]
    exact Commute.units_inv_left (hu ▸ h.commute s)
  left := by rw [h.left, Ring.inverse_one]
  right := by rw [h.right, Ring.inverse_one]

omit h in
/-- Frames in the coordinate `(s - m) / r`. -/
theorem moved {m r : ℝ} (hr : 0 < r) (h : IsInnerFrame ((α - m) / r) ((β - m) / r) l) :
    IsInnerFrame α β fun s => l ((s - m) / r) where
  contDiff := h.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)
  hasCompactSupport := .intro (h.hasCompactSupport.isCompact.image (f := fun x => x * r + m)
    (by fun_prop)) fun s hs => image_eq_zero_of_notMem_tsupport (f := fun s => l s - 1) fun h1 =>
      hs ⟨_, h1, by dsimp only; rw [div_mul_cancel₀ _ hr.ne', sub_add_cancel]⟩
  isUnit _ := h.isUnit _
  commute _ := h.commute _
  left := h.left
  right := h.right

/-- The fields of a frame and its velocity. -/
private theorem exists_hasCommutator (hαβ : α < β) :
    ∃ g c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β, IsFrameTurn l g c ∧
      HasCommutator (timeGreen (intervalInverse α β)) (timeGreen (intervalInverse α β)) g c := by
  have hd : Continuous (deriv l) := h.contDiff.continuous_deriv (by simp)
  have hds : HasCompactSupport (deriv l) := by
    have h1 : deriv (fun s => l s - 1) = deriv l := funext fun s => deriv_sub_const 1
    exact h1 ▸ h.hasCompactSupport.deriv
  obtain ⟨w₀, hw₀⟩ := exists_bounded (f := fun s => l s - 1)
    (h.contDiff.continuous.sub continuous_const) h.hasCompactSupport
  obtain ⟨w', hw'⟩ := exists_bounded (f := fun s => -(Gauge.mulI d * deriv l s))
    (continuous_const.mul hd).neg (hds.comp_left (g := fun A => -(Gauge.mulI d * A)) (by simp))
  obtain ⟨w, hw⟩ : ∃ w : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      ∀ s, w s = onHermitian (l s) := ⟨w₀ + .const ℝ (onHermitian 1), fun s => by
    rw [BoundedContinuousFunction.add_apply, hw₀, BoundedContinuousFunction.const_apply, ← map_add,
      sub_add_cancel]⟩
  have hl (s : ℝ) : HasDerivAt l (deriv l s) s := (h.contDiff.differentiable (by simp) s).hasDerivAt
  have h1 (s : ℝ) : HasDerivAt w (I • w' s) s := by
    rw [hw', onHermitian_neg_mulI, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, funext hw]
    exact onHermitian.hasFDerivAt.comp_hasDerivAt s (hl s)
  have h2 (s : ℝ) (v : EuclideanSpace ℂ (Fin d)) : w s (I • v) = I • w s v := by
    rw [hw]
    exact congrArg (hermitian d) (DFunLike.congr_fun (h.commute s) ((hermitian d).symm v))
  have h3 {s : ℝ} (hs : l s = 1) (v : EuclideanSpace ℂ (Fin d)) : w s v = v := by
    rw [hw, hs]
    exact (hermitian d).apply_symm_apply v
  have hs := isSymmetric_intervalInverse (d := d) hαβ subset_rfl
  refine ⟨_, _, ⟨isFrameMul_fibreMul fun s _ => hw s, isFrameMul_fibreMul fun s hs => ?_⟩,
    hasCommutator_timeGreen hs hs (comp_intervalInverse_sub hαβ h1 h2
      (fun v hv => by rw [h3 h.left, hv]) fun v hv => by rw [h3 h.right, hv])⟩
  rw [hw', (hl s).differentiableAt.derivWithin (uniqueDiffOn_Icc hαβ s hs)]

/-- Frames act on the functions on the interval. -/
theorem exists_isFrameTurn (hαβ : α < β) :
    ∃ g c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β, IsFrameTurn l g c := by
  obtain ⟨g, c, h1, -⟩ := h.exists_hasCommutator hαβ
  exact ⟨g, c, h1⟩

/-- **Static changes of frame** are turns of the values of paths. -/
theorem isTurn (hαβ : α < β) (hg : IsFrameTurn l g c) {r : ℝ} (hr : 0 < r) :
    IsTurn (dilatedOperator hr (timeGreen (intervalInverse α β))) (.const ℝ g) (.const ℝ c) := by
  obtain ⟨g₁, c₁, h1, h2⟩ := h.exists_hasCommutator hαβ
  obtain ⟨g', c', h3, h4⟩ := h.inverse.exists_hasCommutator hαβ
  obtain rfl := hg.isFrameMul.unique h1.isFrameMul
  obtain rfl := hg.isFrameMul_deriv.unique h1.isFrameMul_deriv
  have h5 := hg.isFrameMul.comp_eq_id h3.isFrameMul fun s _ =>
    Ring.mul_inverse_cancel _ (h.isUnit s)
  have h6 := h3.isFrameMul.comp_eq_id hg.isFrameMul fun s _ =>
    Ring.inverse_mul_cancel _ (h.isUnit s)
  have hs := isSymmetric_intervalInverse (d := d) hαβ subset_rfl
  have hi := injective_intervalInverse (d := d) hαβ
  have h7 := h2.comp h4
  rw [h5] at h7
  exact (isTurn_const_iff.2 ⟨h2, g', c', h5, h6, (add_comm _ _).trans
    (h7.eq (denseRange_timeGreen hs hi) (injective_timeGreen hs hi) .id), h4⟩).dilated hr

end IsInnerFrame

/-- **Whole turns** in the middle of the strip. -/
theorem isInnerFrame_middleTurn (k : ℤ) (hα : 5 * α ≤ 2) (hβ : 3 ≤ 5 * β) :
    IsInnerFrame (d := d) α β (middleTurn k) where
  contDiff := (TR.contDiff_endRotation _).comp contDiff_middleStep
  hasCompactSupport := .intro isCompact_Icc (K := Icc 0 1) fun s hs => by
    refine sub_eq_zero.2 (middleTurn_of_notMem k ?_)
    by_contra! h
    exact hs ⟨by linarith, by linarith⟩
  isUnit s := by
    have h1 := turn_inv (d := d) (-k) (middleStep s)
    rw [neg_neg] at h1
    exact ⟨⟨middleTurn k s, middleTurn (-k) s, ContinuousLinearMap.ext h1,
      ContinuousLinearMap.ext (turn_inv k (middleStep s))⟩, rfl⟩
  commute s := commute_endRotation _ _
  left := middleTurn_of_notMem k (.inl hα)
  right := middleTurn_of_notMem k (.inr hβ)

end FloerAnalysis.Orientation
