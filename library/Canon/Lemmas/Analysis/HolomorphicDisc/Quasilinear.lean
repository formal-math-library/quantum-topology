/-
Quasilinear maps on a half disc with parameters in a Banach space.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Family
import Canon.Lemmas.Analysis.SemilinearFlow.Superposition

/-!
# Quasilinear maps on a half disc

Let `c (y, t, v)` be a family of linear maps, where `y` is a parameter in a Banach space, `t` a
point of the half plane `0 ≤ re t` and `v` the value of a function, which is smooth up to the edge.
Then the map which carries `y`, a bounded function `ζ` and a function `ξ` in `L⁴` to
`t ↦ c (y, t, ζ t) (ξ t)` is smooth.

## Main definitions

* `HolomorphicDisc.quasilinearMap`: this map.

## Main results

* `HolomorphicDisc.contDiffAt_quasilinearMap`, `HolomorphicDisc.coeFn_quasilinearMap`,
  `HolomorphicDisc.coeFn_fderiv_quasilinearMap`: it is smooth, its values and its derivative.
-/

open Complex FloerAnalysis MeasureTheory Metric Set SemilinearFlow
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

universe u

/-- A smooth map of the plane onto the half plane `0 ≤ re t`. -/
def square (t : ℂ) : ℂ := equivRealProdCLM.symm (t.re ^ 2, t.im)

/-- A continuous map that `square` undoes on the half plane. -/
def root (t : ℂ) : ℂ := equivRealProdCLM.symm (√t.re, t.im)

theorem contDiff_square : ContDiff ℝ ∞ square :=
  equivRealProdCLM.symm.contDiff.comp ((reCLM.contDiff.pow 2).prodMk imCLM.contDiff)

theorem square_re_nonneg (t : ℂ) : 0 ≤ (square t).re := sq_nonneg t.re

theorem continuous_root : Continuous root :=
  equivRealProdCLM.symm.continuous.comp (continuous_re.sqrt.prodMk continuous_im)

theorem square_root {t : ℂ} (h : 0 ≤ t.re) : square (root t) = t := Complex.ext (Real.sq_sqrt h) rfl

/-- The nearest point of the half disc of radius three, for a point of the disc. -/
def halfRetract (t : ℂ) : ℂ := square (root (retract t))

theorem halfRetract_re_nonneg (t : ℂ) : 0 ≤ (halfRetract t).re := square_re_nonneg _

theorem halfRetract_of_mem {t : ℂ} (h1 : ‖t‖ ≤ 3) (h2 : 0 ≤ t.re) : halfRetract t = t := by
  rw [halfRetract, retract_of_norm_le h1, square_root h2]

variable {Y V E F : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The parameter and the values of a bounded function. -/
def pairWith : Y × (ℂ →ᵇ V) →L[ℝ] ℂ →ᵇ Y × ℂ × V :=
  constant (Y × ℂ × V) ∘L .inl ℝ Y (ℂ × V) ∘L .fst ℝ Y (ℂ →ᵇ V) +
    (ContinuousLinearMap.inr ℝ Y (ℂ × V) ∘L .inr ℝ ℂ V).compLeftContinuousBounded ℂ ∘L
      .snd ℝ Y (ℂ →ᵇ V)

theorem pairWith_apply (x : Y × (ℂ →ᵇ V)) (t : ℂ) : pairWith x t = (x.1, 0, x.2 t) := by
  show (x.1, (0 : ℂ × V)) + (0, (0, x.2 t)) = _
  simp

theorem norm_root_retract_le (t : ℂ) : ‖root (retract t)‖ ≤ 6 := by
  have h1 := norm_retract_le t
  have h2 := (abs_le.1 ((abs_re_le_norm (retract t)).trans h1)).2
  have h3 := (abs_im_le_norm (retract t)).trans h1
  have h4 : √(retract t).re ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  show |√(retract t).re| + |(retract t).im| ≤ 6
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

/-- The point of the half disc. -/
def discPoint (Y V : Type u) [NormedAddCommGroup Y] [NormedAddCommGroup V] : ℂ →ᵇ Y × ℂ × V :=
  .ofNormedAddCommGroup (fun t => (0, root (retract t), 0))
    (continuous_const.prodMk ((continuous_root.comp continuous_retract).prodMk continuous_const))
      6 fun t => by simpa using norm_root_retract_le t

/-- The coefficients at bounded functions. -/
def symbolAt (c : Y × ℂ × V → E →L[ℝ] F) (x : Y × (ℂ →ᵇ V)) : ℂ →ᵇ E →L[ℝ] F :=
  superpose (fun q => c (q.1, square q.2.1, q.2.2)) (discPoint Y V + pairWith x)

/-- The map `(y, ζ, ξ) ↦ c (y, ·, ζ) ξ` with values in `L⁴`. -/
def quasilinearMap (c : Y × ℂ × V → E →L[ℝ] F)
    (x : (Y × (ℂ →ᵇ V)) × Lp E 4 (volume : Measure ℂ)) : Lp F 4 (volume : Measure ℂ) :=
  fibreMul volume 4 (symbolAt c x.1) x.2

variable {c : Y × ℂ × V → E →L[ℝ] F} {U : Set Y} {ρ : ℝ}

theorem discPoint_add_pairWith_apply (x : Y × (ℂ →ᵇ V)) (t : ℂ) :
    (discPoint Y V + pairWith x) t = (x.1, root (retract t), x.2 t) := by
  rw [BoundedContinuousFunction.add_apply, pairWith_apply]
  show ((0 : Y), root (retract t), (0 : V)) + _ = _
  simp

variable [FiniteDimensional ℝ V] (hU : IsOpen U)
  (hc : ContDiffOn ℝ ∞ c (U ×ˢ {t | 0 ≤ t.re} ×ˢ ball 0 ρ))
  {x : (Y × (ℂ →ᵇ V)) × Lp E 4 (volume : Measure ℂ)} (hx : x.1 ∈ U ×ˢ ball 0 ρ)
include hU hc hx

/-- The coefficients are smooth, with the values one expects. -/
theorem contDiffAt_symbolAt : ContDiffAt ℝ ∞ (symbolAt c) x.1 ∧
    ∀ t, symbolAt c x.1 t = c (x.1.1, halfRetract t, x.1.2 t) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hK : IsCompact ({x.1.1} ×ˢ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : V) ‖x.1.2‖) :=
    isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKU : ({x.1.1} ×ˢ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : V) ‖x.1.2‖) ⊆
      U ×ˢ univ ×ˢ ball 0 ρ := prod_mono (singleton_subset_iff.2 hx.1)
    (prod_mono (subset_univ _) (closedBall_subset_ball (mem_ball_zero_iff.1 hx.2)))
  have hv (t : ℂ) : (discPoint Y V + pairWith x.1) t ∈
      ({x.1.1} ×ˢ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : V) ‖x.1.2‖) := by
    rw [discPoint_add_pairWith_apply]
    exact ⟨rfl, mem_closedBall_zero_iff.2 (norm_root_retract_le t),
      mem_closedBall_zero_iff.2 (x.1.2.norm_coe_le_norm t)⟩
  have hW := hU.prod ((isOpen_univ (X := ℂ)).prod (isOpen_ball (x := (0 : V)) (ε := ρ)))
  have hc' : ContDiffOn ℝ ∞ (fun q : Y × ℂ × V => c (q.1, square q.2.1, q.2.2))
      (U ×ˢ univ ×ˢ ball 0 ρ) :=
    hc.comp (contDiff_fst.prodMk ((contDiff_square.comp contDiff_snd.fst).prodMk
      contDiff_snd.snd)).contDiffOn fun q hq => ⟨hq.1, square_re_nonneg _, hq.2.2⟩
  have h1 : ContDiffAt ℝ ∞ (superpose fun q : Y × ℂ × V => c (q.1, square q.2.1, q.2.2))
      (discPoint Y V + pairWith x.1) := contDiffAt_superpose hW hc' hK hKU hv
  have h2 : ContDiff ℝ ∞ fun y : Y × (ℂ →ᵇ V) => discPoint Y V + pairWith y :=
    contDiff_const.add (pairWith (Y := Y) (V := V)).contDiff
  refine ⟨ContDiffAt.comp (f := fun y : Y × (ℂ →ᵇ V) => discPoint Y V + pairWith y) x.1 h1
    h2.contDiffAt, fun t => ?_⟩
  have h3 := ((eventually_superpose_apply hW hc' hK hKU hv).self_of_nhds t).2
  rw [symbolAt, h3, discPoint_add_pairWith_apply]
  rfl

set_option maxSynthPendingDepth 3 in
/-- **The map is smooth.** -/
theorem contDiffAt_quasilinearMap : ContDiffAt ℝ ∞ (quasilinearMap c) x :=
  ((ContinuousLinearMap.contDiff (fibreMul (α := ℂ) (V := E) (U := F) volume 4)).contDiffAt.comp x
    ((contDiffAt_symbolAt hU hc hx).1.comp x contDiffAt_fst)).clm_apply contDiffAt_snd

/-- The values of the map. -/
theorem coeFn_quasilinearMap :
    ∀ᵐ t, quasilinearMap c x t = c (x.1.1, halfRetract t, x.1.2 t) (x.2 t) := by
  filter_upwards [coeFn_fibreMul (μ := volume) (p := 4) (symbolAt c x.1) x.2] with t ht
  rw [quasilinearMap, ht, (contDiffAt_symbolAt hU hc hx).2]

/-- The derivative of the coefficients. -/
theorem fderiv_symbolAt (h : Y × (ℂ →ᵇ V)) (t : ℂ) : fderiv ℝ (symbolAt c) x.1 h t =
    fderiv ℝ (fun q : Y × V => c (q.1, halfRetract t, q.2)) (x.1.1, x.1.2 t) (h.1, h.2 t) := by
  have h1 := ((contDiffAt_symbolAt hU hc hx).1.differentiableAt (by simp)).hasFDerivAt
  have h2 := (BoundedContinuousFunction.evalCLM ℝ t).hasFDerivAt.comp x.1 h1
  have h3 : ContDiffOn ℝ ∞ (fun q : Y × V => c (q.1, halfRetract t, q.2)) (U ×ˢ ball 0 ρ) :=
    hc.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn fun q hq =>
      ⟨hq.1, halfRetract_re_nonneg t, hq.2⟩
  have h4 : (x.1.1, x.1.2 t) ∈ U ×ˢ ball (0 : V) ρ := ⟨hx.1, mem_ball_zero_iff.2
    ((x.1.2.norm_coe_le_norm t).trans_lt (mem_ball_zero_iff.1 hx.2))⟩
  have h5 := ((h3.contDiffAt ((hU.prod isOpen_ball).mem_nhds h4)).differentiableAt
    (by simp)).hasFDerivAt
  let L : Y × (ℂ →ᵇ V) →L[ℝ] Y × V := (ContinuousLinearMap.fst ℝ Y (ℂ →ᵇ V)).prod
    (BoundedContinuousFunction.evalCLM ℝ t ∘L .snd ℝ Y (ℂ →ᵇ V))
  have h6 := HasFDerivAt.comp (f := L) x.1 h5 L.hasFDerivAt
  exact congrArg (fun L : Y × (ℂ →ᵇ V) →L[ℝ] E →L[ℝ] F => L h) (h2.unique
    (h6.congr_of_eventuallyEq (by
      filter_upwards [(hU.prod isOpen_ball).mem_nhds hx] with y hy
      exact (contDiffAt_symbolAt hU hc (x := (y, x.2)) hy).2 t)))

set_option maxSynthPendingDepth 3 in
/-- The derivative of the map. -/
theorem coeFn_fderiv_quasilinearMap (h : (Y × (ℂ →ᵇ V)) × Lp E 4 (volume : Measure ℂ)) :
    ∀ᵐ t, fderiv ℝ (quasilinearMap c) x h t = c (x.1.1, halfRetract t, x.1.2 t) (h.2 t) +
      fderiv ℝ (fun q : Y × V => c (q.1, halfRetract t, q.2)) (x.1.1, x.1.2 t) (h.1.1, h.1.2 t)
        (x.2 t) := by
  obtain ⟨h1, h2⟩ := contDiffAt_symbolAt hU hc hx
  have h3 := ((ContinuousLinearMap.hasFDerivAt (fibreMul (α := ℂ) (V := E) (U := F) volume 4)).comp
    x ((h1.differentiableAt (by simp)).hasFDerivAt.comp x hasFDerivAt_fst)).clm_apply
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have h4 : fderiv ℝ (quasilinearMap c) x h = fibreMul volume 4 (symbolAt c x.1) h.2 +
      fibreMul volume 4 (fderiv ℝ (symbolAt c) x.1 h.1) x.2 :=
    congrArg (fun L : _ →L[ℝ] Lp F 4 (volume : Measure ℂ) => L h)
      (show HasFDerivAt (quasilinearMap c) _ x from h3).fderiv
  rw [h4]
  filter_upwards [Lp.coeFn_add (fibreMul volume 4 (symbolAt c x.1) h.2)
      (fibreMul volume 4 (fderiv ℝ (symbolAt c) x.1 h.1) x.2),
    coeFn_fibreMul (μ := volume) (p := 4) (symbolAt c x.1) h.2,
    coeFn_fibreMul (μ := volume) (p := 4) (fderiv ℝ (symbolAt c) x.1 h.1) x.2] with t e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3, h2, fderiv_symbolAt hU hc hx]

end HolomorphicDisc
