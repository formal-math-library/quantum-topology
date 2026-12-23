/-
The operator on a wide strip in other frames.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalFrames
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths

/-!
# Potentials in other frames

The functions on a wide strip are turned by unitary frames which do not depend on the time and are
the identity off the pages `[0, 1] × ℝ`.  The operator on the wide strip is the one with another
potential in these frames.

## Main definitions

* `FloerAnalysis.Orientation.IsUnitaryFrame l`: unitary frames which turn on the pages.
* `FloerAnalysis.Orientation.IsFramePotential l S S'`: the potential `S'` is `S` in the frames `l`.

## Main results

* `FloerAnalysis.Orientation.isUnitaryFrame_middleTurn`: whole turns.
* `FloerAnalysis.Orientation.IsUnitaryFrame.comp_adjoint`: the frames on functions on an interval.
* `FloerAnalysis.Orientation.IsUnitaryFrame.exists_isFramePotential`,
  `FloerAnalysis.Orientation.IsUnitaryFrame.unique`: each potential has one in the frames `l`.
* `FloerAnalysis.Orientation.IsUnitaryFrame.wideOperator_eq`: **the operator** in other frames.
* `FloerAnalysis.Orientation.IsUnitaryFrame.comp_stripTerm`: its terms.
-/

open MeasureTheory Set Complex
open FurtherProofs.InstantonKnot (wallField wallField_apply)
open scoped BoundedContinuousFunction ContDiff
open private exists_bounded from Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalFrames

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ} {l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {α β : ℝ}
  {S S' S'' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c : Fin d → ℝ × ℝ →ᵇ ℝ}

/-- The unitary frames `l` are the identity off the pages `[0, 1] × ℝ`. -/
structure IsUnitaryFrame (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop extends
    IsInnerFrame 0 1 l where
  eq_one {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : l s = 1
  norm_eq (s : ℝ) (v : Fin d → ℂ) : ‖hermitian d (l s v)‖ = ‖hermitian d v‖

/-- The potential `S'` is `S` in the frames `l`. -/
def IsFramePotential (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) : Prop :=
  ∀ s t : ℝ, onHermitian (l s) ∘L S' (s, t) =
    S (s, t) ∘L onHermitian (l s) - I • onHermitian (deriv l s)

/-- **Whole turns** in the middle of the pages, in the coordinate `(s - m) / r`. -/
theorem isUnitaryFrame_middleTurn (k : ℤ) {m r : ℝ} (hr : 0 < r) (h0 : -(5 * m) ≤ 2 * r)
    (h1 : 3 * r ≤ 5 * (1 - m)) :
    IsUnitaryFrame (d := d) fun s => middleTurn k ((s - m) / r) where
  toIsInnerFrame := (isInnerFrame_middleTurn k (by
      rw [mul_div_assoc', div_le_iff₀ hr]
      linarith) (by rwa [mul_div_assoc', le_div_iff₀ hr])).moved hr
  eq_one {s} hs := middleTurn_of_notMem k <| by
    rw [mul_div_assoc', div_le_iff₀ hr, le_div_iff₀ hr]
    by_contra! h
    exact hs ⟨by linarith, by linarith⟩
  norm_eq s v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    change ‖exp (shiftEnd k 0 i * I * middleStep ((s - m) / r)) * v i‖ ^ 2 = ‖v i‖ ^ 2
    rw [norm_mul, mul_right_comm, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]

theorem onHermitian_one : onHermitian (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = .id ℝ _ :=
  ContinuousLinearMap.ext (hermitian d).apply_symm_apply

theorem onHermitian_mul (A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    onHermitian (A * B) = onHermitian A ∘L onHermitian B :=
  ContinuousLinearMap.ext fun _ =>
    congrArg (fun v => hermitian d (A v)) ((hermitian d).symm_apply_apply _).symm

theorem onHermitian_comp_smul_I {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : Commute A (Gauge.mulI d))
    (T : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    onHermitian A ∘L (I • T) = I • onHermitian A ∘L T :=
  ContinuousLinearMap.ext fun v =>
    congrArg (hermitian d) (DFunLike.congr_fun h ((hermitian d).symm (T v)))

/-- The term of order zero on the wide strip. -/
private theorem coeFn_strip (t : ℝ) (f : IntervalFunctions d α β) :
    (sliceTerm α β (wallField m c) + pageStripTerm α β S) t f =ᵐ[volume.restrict (Icc α β)]
      fun s => wideField S m c ⟨s, t⟩ (f s) - intervalMass α β • f s := by
  set v := changeInterval α β 0 1 f
  set w₁ := fibreMul (volume.restrict (Icc α β)) 2 (timeSlice (wallField m c) t) f
  set w₂ := changeInterval 0 1 α β (sliceTerm 0 1 S t v)
  have e0 : (sliceTerm α β (wallField m c) + pageStripTerm α β S) t f =
      w₁ + (w₂ - intervalMass α β • f) := rfl
  rw [e0]
  have e1 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_changeInterval (α := (0 : ℝ)) (β := 1) f)
  have e2 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_fibreMul (p := 2) (timeSlice S t) v)
  filter_upwards [Lp.coeFn_add w₁ (w₂ - intervalMass α β • f),
    Lp.coeFn_sub w₂ (intervalMass α β • f), Lp.coeFn_smul (intervalMass α β) f,
    coeFn_fibreMul (p := 2) (timeSlice (wallField m c) t) f,
    coeFn_changeInterval (sliceTerm 0 1 S t v), ae_restrict_of_ae e1, ae_restrict_of_ae e2,
    ae_restrict_mem measurableSet_Icc] with s g6 g7 g8 g9 g10 g11 g12 hs
  rw [g6, Pi.add_apply, g7, Pi.sub_apply, g8, Pi.smul_apply, g9, g10]
  have key : (Icc (0 : ℝ) 1).indicator (sliceTerm 0 1 S t v) s =
      ({z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) ⟨s, t⟩) (f s) := by
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem h,
        indicator_of_mem (show (⟨s, t⟩ : ℂ) ∈ {z : ℂ | z.re ∈ Icc 0 1} from h)]
      refine (g12 h).trans ?_
      rw [g11 h, indicator_of_mem hs]
      rfl
    · rw [indicator_of_notMem h,
        indicator_of_notMem (show (⟨s, t⟩ : ℂ) ∉ {z : ℂ | z.re ∈ Icc 0 1} from h)]
      rfl
  rw [key, wideField, add_apply, timeSlice_apply]
  abel

namespace IsUnitaryFrame

variable (hl : IsUnitaryFrame l)
include hl

/-- Frames on wide strips. -/
theorem isInnerFrame (hα : α ≤ 0) (hβ : 1 ≤ β) : IsInnerFrame α β l where
  __ := hl
  left := by
    obtain rfl | hα := hα.eq_or_lt
    · exact hl.left
    · exact hl.eq_one fun h => hα.not_ge h.1
  right := by
    obtain rfl | hβ := hβ.eq_or_lt
    · exact hl.right
    · exact hl.eq_one fun h => hβ.not_ge h.2

/-- Products of frames. -/
theorem mul (hl' : IsUnitaryFrame l') : IsUnitaryFrame (l * l') where
  contDiff := hl.contDiff.mul hl'.contDiff
  hasCompactSupport := .intro isCompact_Icc (K := Icc 0 1) fun s hs => by
    rw [Pi.mul_apply, hl.eq_one hs, hl'.eq_one hs, one_mul, sub_self]
  isUnit s := (hl.isUnit s).mul (hl'.isUnit s)
  commute s := (hl.commute s).mul_left (hl'.commute s)
  left := by rw [Pi.mul_apply, hl.left, hl'.left, one_mul]
  right := by rw [Pi.mul_apply, hl.right, hl'.right, one_mul]
  eq_one hs := by rw [Pi.mul_apply, hl.eq_one hs, hl'.eq_one hs, one_mul]
  norm_eq s v := (hl.norm_eq s _).trans (hl'.norm_eq s v)

/-- Unitary frames on the functions on an interval. -/
theorem norm_map {g : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (hg : IsFrameMul l g)
    (f : IntervalFunctions d α β) : ‖g f‖ = ‖f‖ := by
  have h1 : ∀ᵐ s ∂(volume.restrict (Icc α β)), ‖g f s‖ = ‖f s‖ := by
    filter_upwards [hg (eq_hermitian f)] with s hs
    rw [hs, hl.norm_eq, (hermitian d).apply_symm_apply]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae h1]

/-- Unitary frames on the functions on an interval are onto. -/
theorem comp_adjoint (hα : α ≤ 0) (hβ : 1 ≤ β)
    {g c : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β} (hg : IsFrameTurn l g c) :
    g ∘L ContinuousLinearMap.adjoint g = .id ℝ _ := by
  obtain ⟨e, he⟩ := ((hl.isInnerFrame hα hβ).isTurn (by linarith) hg one_pos).isInvertible
  have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self g).1 (hl.norm_map hg.isFrameMul)
  refine ContinuousLinearMap.ext fun f => ?_
  obtain ⟨f, rfl⟩ := e.surjective f
  have h2 := DFunLike.congr_fun h1 f
  rw [← he] at h2 ⊢
  exact congrArg e h2

/-- Each potential has one in the frames `l`. -/
theorem exists_isFramePotential
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    ∃ S', IsFramePotential l S S' := by
  obtain ⟨w, hw⟩ := exists_bounded (f := fun s => l s - 1)
    (hl.contDiff.continuous.sub continuous_const) hl.hasCompactSupport
  obtain ⟨w', hw'⟩ := exists_bounded (f := fun s => Ring.inverse (l s) - 1)
    (hl.inverse.contDiff.continuous.sub continuous_const) hl.inverse.hasCompactSupport
  have hd : deriv (fun s => l s - 1) = deriv l := funext fun s => deriv_sub_const 1
  obtain ⟨v, hv⟩ := exists_bounded (f := deriv l) (hl.contDiff.continuous_deriv (by simp))
    (hd ▸ hl.hasCompactSupport.deriv)
  let a := (w + .const ℝ (onHermitian 1)).compContinuous ⟨Prod.fst (β := ℝ), continuous_fst⟩
  let a' := (w' + .const ℝ (onHermitian 1)).compContinuous ⟨Prod.fst (β := ℝ), continuous_fst⟩
  have ha (s t : ℝ) : a (s, t) = onHermitian (l s) := by
    change w s + onHermitian 1 = _
    rw [hw, ← map_add, sub_add_cancel]
  have ha' (s t : ℝ) : a' (s, t) = onHermitian (Ring.inverse (l s)) := by
    change w' s + onHermitian 1 = _
    rw [hw', ← map_add, sub_add_cancel]
  refine ⟨a' * (S * a - I • v.compContinuous ⟨Prod.fst (β := ℝ), continuous_fst⟩), fun s t => ?_⟩
  change onHermitian (l s) ∘L (a' (s, t) ∘L (S (s, t) ∘L a (s, t) - I • v s)) = _
  rw [ha, ha', hv, ← ContinuousLinearMap.comp_assoc, ← onHermitian_mul,
    Ring.mul_inverse_cancel _ (hl.isUnit s), onHermitian_one, ContinuousLinearMap.id_comp]

/-- Potentials in frames are unique. -/
theorem unique (h : IsFramePotential l S S') (h' : IsFramePotential l S S'') : S' = S'' := by
  refine BoundedContinuousFunction.ext fun ⟨s, t⟩ => ?_
  have h1 := congrArg (onHermitian (Ring.inverse (l s)) ∘L ·) ((h s t).trans (h' s t).symm)
  simpa only [← ContinuousLinearMap.comp_assoc, ← onHermitian_mul,
    Ring.inverse_mul_cancel _ (hl.isUnit s), onHermitian_one, ContinuousLinearMap.id_comp] using h1

/-- Potentials in products of frames. -/
theorem isFramePotential_mul (hl' : IsUnitaryFrame l') (h : IsFramePotential l S S')
    (h' : IsFramePotential l' S' S'') : IsFramePotential (l * l') S S'' := fun s t => by
  have h1 (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (hl : IsUnitaryFrame l) :
      HasDerivAt l (deriv l s) s := (hl.contDiff.differentiable (by simp) s).hasDerivAt
  rw [((h1 l hl).mul (h1 l' hl')).deriv, Pi.mul_apply, onHermitian_mul,
    ContinuousLinearMap.comp_assoc, h' s t, ContinuousLinearMap.comp_sub,
    ← ContinuousLinearMap.comp_assoc, h s t, onHermitian_comp_smul_I (hl.commute s), map_add,
    onHermitian_mul, onHermitian_mul, smul_add, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, sub_sub]

private theorem deriv_eq_zero {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : deriv l s = 0 := by
  have h1 : l =ᶠ[nhds s] fun _ => 1 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with x hx
    exact hl.eq_one hx
  rw [h1.deriv_eq, deriv_const]

variable (h : IsFramePotential l S S')
  (hw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, m j (s, t) = 0 ∧ c j (s, t) = 0)
include h hw

private theorem comp_wideField (z : ℂ) (b : EuclideanSpace ℂ (Fin d)) :
    onHermitian (l z.re) (wideField S' m c z b) =
      wideField S m c z (onHermitian (l z.re) b) - I • onHermitian (deriv l z.re) b := by
  by_cases hz : z.re ∈ Icc (0 : ℝ) 1
  · have h1 : wallField m c (z.re, z.im) = 0 := by
      ext b j
      rw [wallField_apply, wallMap_apply]
      simp [(hw j _ hz _).1, (hw j _ hz _).2]
    have h2 (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
        wideField S m c z = S (z.re, z.im) := by
      rw [wideField, h1, add_zero, indicator_of_mem (show z ∈ {z : ℂ | z.re ∈ Icc 0 1} from hz)]
    rw [h2, h2]
    exact DFunLike.congr_fun (h z.re z.im) b
  · have h2 (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
        wideField S m c z = wallField m c (z.re, z.im) := by
      rw [wideField, indicator_of_notMem (show z ∉ {z : ℂ | z.re ∈ Icc 0 1} from hz), zero_add]
    rw [h2, h2, hl.eq_one hz, hl.deriv_eq_zero hz, onHermitian_one, map_zero]
    simp

/-- **The operator on the wide strip** in other frames. -/
theorem wideOperator_eq {a : ℂ → EuclideanSpace ℂ (Fin d)} (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    wideOperator S m c (fun z => onHermitian (l z.re) (a z)) z =
      onHermitian (l z.re) (wideOperator S' m c a z) := by
  have h1 := (onHermitian.hasFDerivAt.comp_hasDerivAt z.re
    (hl.contDiff.differentiable (by simp) z.re).hasDerivAt).hasFDerivAt.comp z reCLM.hasFDerivAt
  have h2 := (HasFDerivAt.clm_apply (c := fun z : ℂ => onHermitian (l z.re)) h1
    (ha.differentiable (by simp) z).hasFDerivAt).fderiv
  have h3 := hl.comp_wideField h hw z (a z)
  have h4 (b : EuclideanSpace ℂ (Fin d)) : onHermitian (l z.re) (I • b) =
      I • onHermitian (l z.re) b :=
    congrArg (hermitian d) (DFunLike.congr_fun (hl.commute z.re) ((hermitian d).symm b))
  rw [wideOperator, wideOperator, h2, map_add, h3, map_sub, h4]
  simp
  abel

/-- **The terms on the wide strip** in other frames. -/
theorem comp_stripTerm (hαβ : α < β) {g c' : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
    (hg : IsFrameTurn l g c') (t : ℝ) :
    g ∘L (sliceTerm α β (wallField m c) + pageStripTerm α β S') t =
      c' + (sliceTerm α β (wallField m c) + pageStripTerm α β S) t ∘L g := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  have h0 (f : IntervalFunctions d α β) := eq_hermitian f
  filter_upwards [hg.isFrameMul (h0 ((sliceTerm α β (wallField m c) + pageStripTerm α β S') t f)),
    Lp.coeFn_add (c' f) ((sliceTerm α β (wallField m c) + pageStripTerm α β S) t (g f)),
    hg.isFrameMul (h0 f), hg.isFrameMul_deriv (h0 f), coeFn_strip (S := S') (m := m) (c := c) t f,
    coeFn_strip (S := S) (m := m) (c := c) t (g f), ae_restrict_mem measurableSet_Icc]
    with s h1 h2 h3 h4 h5 h6 hs
  refine h1.trans (Eq.trans ?_ h2.symm)
  have h7 := hl.comp_wideField h hw ⟨s, t⟩ (f s)
  have h8 : derivWithin l (Icc α β) s = deriv l s :=
    (hl.contDiff.differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc hαβ s hs)
  have h9 := DFunLike.congr_fun (onHermitian_neg_mulI (deriv l s)) (f s)
  rw [Pi.add_apply, h4, h6, h3, h5, h8]
  change onHermitian (l s) (wideField S' m c ⟨s, t⟩ (f s) - intervalMass α β • f s) =
    onHermitian (-(Gauge.mulI d * deriv l s)) (f s) + (wideField S m c ⟨s, t⟩
      (onHermitian (l s) (f s)) - intervalMass α β • onHermitian (l s) (f s))
  rw [map_sub, map_smul, h7, h9]
  change _ - I • onHermitian (deriv l s) (f s) - _ = -(I • onHermitian (deriv l s) (f s)) + _
  abel

end IsUnitaryFrame

end FloerAnalysis.Orientation
