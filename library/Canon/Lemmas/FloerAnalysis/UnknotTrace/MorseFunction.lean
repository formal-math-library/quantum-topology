/-
A Morse function with one critical point on the trace of the zero-framed unknot.
-/
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Example
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Parabolic.Manifold.Operator

/-!
# A Morse function on the trace of the zero-framed unknot

The trace is cut out of `S² × D²` by the function `outerFun`, whose zero set is the 3-sphere, and
the outgoing end is where `1 - ‖fib‖²` vanishes.  The quotient of the first of these functions by
their sum is a Morse function from the 3-sphere to `S² × S¹` with one critical point, the centre
over the south pole.

## Main definitions

* `FloerAnalysis.UnknotTrace.level`: the Morse function.
* `FloerAnalysis.UnknotTrace.south`: its critical point.

## Main results

* `FloerAnalysis.UnknotTrace.isElementaryMorseFunction_level`,
  `FloerAnalysis.UnknotTrace.isNondegenerateCriticalPoint_level_south`.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Manifold (halfLineCoord halfLineMk)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The share of `outerFun` in its sum with `1 - ‖fib‖²`. -/
def share (p : Ambient) : ℝ := outerFun p / (outerFun p + (1 - ‖fib p‖ ^ 2))

/-- The sum is positive on the domain. -/
theorem outerFun_add_pos {p : Ambient} (hp : p ∈ domain) :
    0 < outerFun p + (1 - ‖fib p‖ ^ 2) := by
  have h0 := norm_nonneg (fib p)
  rcases hp.1.lt_or_eq with h | h
  · nlinarith [hp.2]
  · have := norm_fib_lt_of_outerFun_nonpos h.symm.le
    nlinarith

/-- The share is smooth at the points of the domain. -/
theorem contMDiffAt_share {p : Ambient} (hp : p ∈ domain) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ share p :=
  (contMDiff_outerFun p).div₀ ((contMDiff_outerFun p).add
    (contMDiff_const.sub contMDiff_normSq_fib p)) (outerFun_add_pos hp).ne'

/-- The Morse function on the trace. -/
def level (x : Trace) : ℝ := share x

/-- The Morse function is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ level := fun x =>
  (contMDiffAt_share x.2).comp x (contMDiff_val x)

/-- At a critical point the share has derivative zero along every curve of a chart. -/
theorem eq_zero_of_isCriticalPoint {x : Trace} (hx : Manifold.IsCriticalPoint (𝓡∂ 4) level x) (σ)
    {c : ℝ → EuclideanSpace ℝ (Fin 4)} (hc : DifferentiableAt ℝ c 1) (hcx : chart σ (c 1) = x)
    {d : ℝ} (hd : HasDerivAt (fun s => share (chart σ (c s))) d 1) : d = 0 := by
  have hs : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) share x :=
    (contMDiffAt_share x.2).mdifferentiableAt (by simp)
  have h0 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) share (x : Ambient) = 0 := by
    have h := (mfderiv_comp x hs ((contMDiff_val x).mdifferentiableAt (by simp))).symm.trans hx.2
    ext v
    obtain ⟨w, rfl⟩ := (bijective_mfderiv_val x).2 v
    exact congrArg (fun L => L w) h
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => chart σ (c s)) 1 :=
    ((contMDiff_chart σ (c 1)).mdifferentiableAt (by simp)).comp (1 : ℝ) hc.mdifferentiableAt
  have h2 := mfderiv_comp (1 : ℝ) (by rwa [hcx]) h1
  rw [hcx, h0, mfderiv_eq_fderiv] at h2
  have h3 := congrArg (fun L => L (show ℝ from 1)) h2
  rw [← hd.deriv]
  exact (fderiv_apply_one_eq_deriv (f := share ∘ fun s => chart σ (c s))).symm.trans h3

/-- The share as a function of the height and of the squared norm of the plane coordinate. -/
def ratio (h S : ℝ) : ℝ :=
  ((1 - h) + (1 + h) * (S - 1 / 4)) / ((1 - h) + (1 + h) * (S - 1 / 4) + (1 - S))

/-- The share in terms of the ratio. -/
theorem share_eq_ratio (p : Ambient) : share p = ratio (height p) (‖fib p‖ ^ 2) := rfl

/-- The derivative of the ratio along a pair of functions. -/
theorem hasDerivAt_ratio {h S : ℝ → ℝ} {h' S' t : ℝ} (hh : HasDerivAt h h' t)
    (hS : HasDerivAt S S' t)
    (hD : (1 - h t) + (1 + h t) * (S t - 1 / 4) + (1 - S t) ≠ 0) :
    HasDerivAt (fun s => ratio (h s) (S s))
      (((S t - 5 / 4) * (1 - S t) * h' + (7 / 4 - h t / 4) * S') /
        ((1 - h t) + (1 + h t) * (S t - 1 / 4) + (1 - S t)) ^ 2) t := by
  have hN : HasDerivAt (fun s => (1 - h s) + (1 + h s) * (S s - 1 / 4))
      (-h' + (h' * (S t - 1 / 4) + (1 + h t) * S')) t :=
    (hh.const_sub 1).fun_add ((hh.const_add 1).fun_mul (hS.sub_const _))
  refine (hN.fun_div (hN.fun_add (hS.const_sub 1)) hD).congr_deriv ?_
  congr 1
  ring

/-- A critical point lies over the centre of the disc. -/
theorem fib_eq_zero_of_isCriticalPoint {x : Trace}
    (hx : Manifold.IsCriticalPoint (𝓡∂ 4) level x) : fib x = 0 := by
  by_contra hne
  obtain ⟨σ, hσ⟩ : ∃ σ : {σ : ℝ // σ ^ 2 = 1}, 1 + σ.1 * height x ≠ 0 := by
    by_cases h : 1 + height (x : Ambient) = 0
    · exact ⟨neg, by simp only [neg]; intro h0; linarith⟩
    · exact ⟨pos, by simpa [pos] using h⟩
  have hcy : chart σ (chartInv σ x) = x := chart_chartInv σ hσ
  have hw : wCoord (chartInv σ x) = fib (x : Ambient) := by simp [chartInv]
  let c : ℝ → EuclideanSpace ℝ (Fin 4) := fun s =>
    pair (zCoord (chartInv σ x)) (s • fib (x : Ambient))
  have hc : Differentiable ℝ c := (contDiff_pair.differentiable (by simp)).comp
    ((differentiable_const _).prodMk (differentiable_id.smul_const _))
  have hc1 : chart σ (c 1) = x := by
    simp only [c, one_smul]
    rw [← hw, pair_zCoord_wCoord, hcy]
  have key : (fun s => share (chart σ (c s))) = fun s =>
      ratio (height (x : Ambient)) (s ^ 2 * ‖fib (x : Ambient)‖ ^ 2) := by
    funext s
    have hh : height (chart σ (c s)) = height (x : Ambient) := by
      conv_rhs => rw [← hcy]
      simp only [height_chart, c, zCoord_pair]
    rw [share_eq_ratio, hh, fib_chart]
    simp only [c, wCoord_pair, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hD : (1 - height (x : Ambient)) + (1 + height (x : Ambient)) *
      (‖fib (x : Ambient)‖ ^ 2 - 1 / 4) + (1 - ‖fib (x : Ambient)‖ ^ 2) ≠ 0 :=
    (outerFun_add_pos x.2).ne'
  have hd := hasDerivAt_ratio (hasDerivAt_const (1 : ℝ) (height (x : Ambient)))
    ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖fib (x : Ambient)‖ ^ 2))
    (by simpa only [one_pow, one_mul] using hD)
  rw [← key] at hd
  have h0 := eq_zero_of_isCriticalPoint hx σ (hc 1) hc1 hd
  have hh1 := abs_le.1 (abs_height_le (x : Ambient))
  have hS : 0 < ‖fib (x : Ambient)‖ ^ 2 := by positivity
  rcases div_eq_zero_iff.1 h0 with h0 | h0
  · norm_num at h0
    rcases h0 with h0 | h0
    · linarith
    · exact hne h0
  · exact pow_ne_zero 2 hD (by simpa only [one_pow, one_mul] using h0)

/-- The centre over the south pole is the only critical point. -/
theorem eq_of_isCriticalPoint {x : Trace} (hx : Manifold.IsCriticalPoint (𝓡∂ 4) level x) :
    x = ⟨chart neg 0, chart_neg_zero_mem⟩ := by
  have hb := fib_eq_zero_of_isCriticalPoint hx
  have hG : 0 ≤ (1 - height (x : Ambient)) + (1 + height (x : Ambient)) *
      (‖fib (x : Ambient)‖ ^ 2 - 1 / 4) := x.2.1
  rw [hb] at hG
  have hh : height (x : Ambient) ≤ 3 / 5 := by
    norm_num at hG
    linarith
  have hσ : 1 + neg.1 * height (x : Ambient) ≠ 0 := by
    simp only [neg]
    intro h
    linarith
  have hcy : chart neg (chartInv neg x) = x := chart_chartInv neg hσ
  have hw : wCoord (chartInv neg x) = 0 := by simp [chartInv, hb]
  refine Subtype.ext (hcy.symm.trans (congrArg (chart neg) ?_))
  by_contra hne
  set y := chartInv neg (x : Ambient) with hy
  have hz : 0 < ‖zCoord y‖ ^ 2 := by
    have h0 : zCoord y ≠ 0 := fun h0 => hne (by
      rw [← pair_zCoord_wCoord y, h0, hw]
      ext i
      fin_cases i <;> simp [pair])
    positivity
  have key : (fun s : ℝ => share (chart neg (s • y))) = fun s =>
      ratio (2 * (-(1 + s ^ 2 * ‖zCoord y‖ ^ 2)⁻¹) + 1) 0 := by
    funext s
    have h1 : zCoord (s • y) = s • zCoord y := by apply Complex.ext <;> simp [zCoord]
    have h2 : wCoord (s • y) = 0 := by
      rw [show wCoord (s • y) = s • wCoord y by apply Complex.ext <;> simp [wCoord], hw, smul_zero]
    have h3 : 1 + s ^ 2 * ‖zCoord y‖ ^ 2 ≠ 0 := by positivity
    rw [share_eq_ratio, fib_chart, h2, height_chart, h1, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    congr 1
    · simp only [neg]
      field_simp
      ring
    · simp
  have hI : HasDerivAt (fun s : ℝ => 2 * (-(1 + s ^ 2 * ‖zCoord y‖ ^ 2)⁻¹) + 1)
      (2 * -(-(2 * ‖zCoord y‖ ^ 2) / (1 + ‖zCoord y‖ ^ 2) ^ 2)) 1 := by
    have h := ((((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖zCoord y‖ ^ 2)).const_add 1).fun_inv
      (by positivity)).fun_neg.const_mul 2
    simpa using h.add_const 1
  have hx1 : height (x : Ambient) = 2 * (-(1 + (1 : ℝ) ^ 2 * ‖zCoord y‖ ^ 2)⁻¹) + 1 := by
    rw [← hcy, height_chart]
    have h3 : 1 + ‖zCoord y‖ ^ 2 ≠ 0 := by positivity
    simp only [neg]
    field_simp
    ring
  have hd := hasDerivAt_ratio hI (hasDerivAt_const (1 : ℝ) (0 : ℝ)) (by
    rw [← hx1]
    intro h
    linarith)
  rw [← key] at hd
  have h0 := eq_zero_of_isCriticalPoint hx neg (differentiable_id.smul_const y 1)
    (by simpa using hcy) hd
  rw [← hx1] at h0
  rcases div_eq_zero_iff.1 h0 with h0 | h0
  · have : 0 < 2 * ‖zCoord y‖ ^ 2 / (1 + ‖zCoord y‖ ^ 2) ^ 2 := by positivity
    rw [neg_div, neg_neg] at h0
    linarith
  · exact pow_ne_zero 2 (fun h => by linarith) h0

/-- The inner product of the coordinates `i` and `j`, as a bilinear form. -/
def coordForm (i j : Fin 4) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj i) +
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.proj j)

/-- The value of the form. -/
theorem coordForm_apply (i j : Fin 4) (v w : EuclideanSpace ℝ (Fin 4)) :
    coordForm i j v w = v i * w i + v j * w j := by
  simp [coordForm]

/-- The squared norm of the first complex coordinate. -/
theorem sq_norm_zCoord (y : EuclideanSpace ℝ (Fin 4)) :
    ‖zCoord y‖ ^ 2 = coordForm 0 1 y y := by
  rw [Complex.sq_norm, Complex.normSq_apply, coordForm_apply]
  rfl

/-- The squared norm of the second complex coordinate. -/
theorem sq_norm_wCoord (y : EuclideanSpace ℝ (Fin 4)) :
    ‖wCoord y‖ ^ 2 = coordForm 2 3 y y := by
  rw [Complex.sq_norm, Complex.normSq_apply, coordForm_apply]
  rfl

/-- The denominator of the share in the chart about the south pole. -/
def denom (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  3 + coordForm 0 1 y y / 2 + coordForm 0 1 y y * coordForm 2 3 y y - coordForm 2 3 y y

/-- The numerator of the difference between the share and `2/3` in the chart about the south
pole. -/
def lead (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  coordForm 0 1 y y * (4 * coordForm 2 3 y y - 5 / 2) + 2 * coordForm 2 3 y y

/-- The share in the chart about the south pole. -/
theorem share_chart_neg {y : EuclideanSpace ℝ (Fin 4)} (hy : denom y ≠ 0) :
    share (chart neg y) = 2 / 3 + lead y * (3 * denom y)⁻¹ := by
  have hu : 1 + ‖zCoord y‖ ^ 2 ≠ 0 := by positivity
  have hh : height (chart neg y) = (‖zCoord y‖ ^ 2 - 1) / (1 + ‖zCoord y‖ ^ 2) := by
    rw [height_chart]
    simp only [neg]
    ring
  have hD : (1 - height (chart neg y)) + (1 + height (chart neg y)) * (‖wCoord y‖ ^ 2 - 1 / 4) +
      (1 - ‖wCoord y‖ ^ 2) = denom y / (1 + ‖zCoord y‖ ^ 2) := by
    rw [hh, denom, ← sq_norm_zCoord, ← sq_norm_wCoord]
    field_simp
    ring
  have hE : denom y = 3 + ‖zCoord y‖ ^ 2 / 2 + ‖zCoord y‖ ^ 2 * ‖wCoord y‖ ^ 2 -
      ‖wCoord y‖ ^ 2 := by rw [denom, sq_norm_zCoord, sq_norm_wCoord]
  rw [share_eq_ratio, fib_chart, ratio, hD, hh, lead, ← sq_norm_zCoord, ← sq_norm_wCoord]
  generalize denom y = D at hy hE
  field_simp
  linear_combination (-16 : ℝ) * hE

/-- The quadratic forms are smooth. -/
theorem contDiff_coordForm_self (i j : Fin 4) : ContDiff ℝ 2 fun y => coordForm i j y y :=
  (coordForm i j).isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

/-- The quadratic forms have derivative zero at the origin. -/
theorem fderiv_coordForm_self (i j : Fin 4) : fderiv ℝ (fun y => coordForm i j y y) 0 = 0 := by
  rw [SecondDerivative.fderiv_bilin_self]
  exact map_zero _

/-- The second derivative of the quadratic forms. -/
theorem fderiv_fderiv_coordForm_self (i j : Fin 4) (v w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fderiv ℝ fun y => coordForm i j y y) 0 v w = 2 * coordForm i j v w := by
  rw [SecondDerivative.fderiv_fderiv_bilin_self]
  simp only [add_apply, ContinuousLinearMap.flip_apply, coordForm_apply]
  ring

/-- The numerator is smooth. -/
theorem contDiff_lead : ContDiff ℝ 2 lead :=
  ((contDiff_coordForm_self 0 1).mul ((contDiff_const.mul (contDiff_coordForm_self 2 3)).sub
    contDiff_const)).add (contDiff_const.mul (contDiff_coordForm_self 2 3))

/-- The denominator is smooth. -/
theorem contDiff_denom : ContDiff ℝ 2 denom :=
  ((contDiff_const.add ((contDiff_coordForm_self 0 1).div_const 2)).add
    ((contDiff_coordForm_self 0 1).mul (contDiff_coordForm_self 2 3))).sub
      (contDiff_coordForm_self 2 3)

/-- The numerator has derivative zero at the origin. -/
theorem fderiv_lead : fderiv ℝ lead 0 = 0 := by
  have h (i j : Fin 4) : HasFDerivAt (fun y => coordForm i j y y)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 := by
    have h := ((contDiff_coordForm_self i j).differentiable (by simp) 0).hasFDerivAt
    rwa [fderiv_coordForm_self] at h
  have h1 := ((h 0 1).fun_mul (((h 2 3).const_mul 4).sub_const (5 / 2))).fun_add
    ((h 2 3).const_mul 2)
  exact h1.fderiv.trans (by simp)

/-- The second derivative of the numerator at the origin. -/
theorem fderiv_fderiv_lead (v w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fderiv ℝ lead) 0 v w = 4 * coordForm 2 3 v w - 5 * coordForm 0 1 v w := by
  have hu := contDiff_coordForm_self 0 1
  have hs := contDiff_coordForm_self 2 3
  have hg : ContDiff ℝ 2 fun y => 4 * coordForm 2 3 y y - 5 / 2 :=
    (contDiff_const.mul hs).sub contDiff_const
  have hc : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin 4) => (2 : ℝ) := contDiff_const
  have h1 := Parabolic.fderiv_fderiv_mul (y := 0) hu.contDiffAt hg.contDiffAt v w
  have h2 := Parabolic.fderiv_fderiv_mul (y := 0) hc.contDiffAt hs.contDiffAt v w
  have h0 : fderiv ℝ lead = fun y =>
      fderiv ℝ (fun y => coordForm 0 1 y y * (4 * coordForm 2 3 y y - 5 / 2)) y +
        fderiv ℝ (fun y => 2 * coordForm 2 3 y y) y := funext fun y =>
    fderiv_fun_add ((hu.mul hg).differentiable (by simp) y)
      ((hc.mul hs).differentiable (by simp) y)
  rw [h0, fderiv_fun_add
    (((hu.mul hg).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) 0)
    (((hc.mul hs).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) 0),
    add_apply, add_apply, h1, h2, fderiv_coordForm_self, fderiv_coordForm_self,
    fderiv_fderiv_coordForm_self, fderiv_fderiv_coordForm_self]
  simp [coordForm_apply]
  ring

/-- The centre over the south pole. -/
def south : Trace := ⟨chart neg 0, chart_neg_zero_mem⟩

/-- The denominator at the origin. -/
theorem denom_zero : denom 0 = 3 := by simp [denom]

/-- The centre over the south pole is a non-degenerate critical point. -/
theorem isNondegenerateCriticalPoint_level_south :
    Manifold.IsNondegenerateCriticalPointB (𝓡∂ 4) level south := by
  have hp : 1 + neg.1 * height (chart neg 0) ≠ 0 := by
    rw [one_add_mul_height]
    positivity
  have hc : MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv neg) (chart neg 0) :=
    (contMDiffAt_chartInv neg hp).mdifferentiableAt (by simp)
  have hι : ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (chartInv neg ∘ Subtype.val) south :=
    ContMDiffAt.comp (g := chartInv neg) south (contMDiffAt_chartInv neg hp) (contMDiff_val south)
  have hι0 : chartInv neg (south : Ambient) = 0 := chartInv_chart neg 0
  have hinv : ContDiffAt ℝ 2 (fun y => (3 * denom y)⁻¹) 0 :=
    (contDiff_const.mul contDiff_denom).contDiffAt.inv (by rw [denom_zero]; norm_num)
  have hg : ContDiffAt ℝ 2 (fun y => 2 / 3 + lead y * (3 * denom y)⁻¹) 0 :=
    contDiffAt_const.add (contDiff_lead.contDiffAt.mul hinv)
  have hlead : lead 0 = 0 := by simp [lead]
  have hd : fderiv ℝ (fun y => 2 / 3 + lead y * (3 * denom y)⁻¹) 0 = 0 := by
    have h := ((contDiff_lead.differentiable (by simp) 0).hasFDerivAt.fun_mul
      (hinv.differentiableAt (by simp)).hasFDerivAt).const_add (2 / 3)
    rw [h.fderiv, fderiv_lead, hlead]
    simp
  have hb : Function.Bijective (mfderiv (𝓡 4) (𝓡 4) (chartInv neg) (chart neg 0)) := by
    have h := mfderiv_comp 0 hc ((contMDiff_chart neg 0).mdifferentiableAt (by simp))
    rw [show chartInv neg ∘ chart neg = id from funext (chartInv_chart neg), mfderiv_id] at h
    refine (Function.Bijective.of_comp_iff _ (bijective_mfderiv_chart neg 0)).1 ?_
    have h' : mfderiv (𝓡 4) (𝓡 4) (chartInv neg) (chart neg 0) ∘ mfderiv (𝓡 4) (𝓡 4) (chart neg) 0 =
        id := funext fun v => (congrArg (fun L => L v) h).symm
    rw [h']
    exact Function.bijective_id
  have hbι : Function.Bijective
      (mfderiv (𝓡∂ 4) (𝓡 4) (chartInv neg ∘ Subtype.val) south) := by
    have h := mfderiv_comp south hc ((contMDiff_val south).mdifferentiableAt (by simp))
    rw [h]
    exact hb.comp (bijective_mfderiv_val south)
  refine Manifold.isNondegenerateCriticalPoint_of_eventuallyEq_comp
    (ι := chartInv neg ∘ Subtype.val) (g := fun y => 2 / 3 + lead y * (3 * denom y)⁻¹)
    ?_ (hι.of_le ENat.LEInfty.out) hbι (by rwa [Function.comp_apply, hι0])
    (by rwa [Function.comp_apply, hι0]) ?_ ?_
  · refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have h : cut (chart neg 0) = 0 := (isBoundaryPoint_iff south).1 hb
    have hz : zCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by apply Complex.ext <;> simp [zCoord]
    have hw : wCoord (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by apply Complex.ext <;> simp [wCoord]
    rw [cut, outerFun, height_chart, fib_chart, hz, hw] at h
    norm_num [neg] at h
  · intro v hv
    rw [Function.comp_apply, hι0]
    refine ⟨!₂[-v 0, -v 1, v 2, v 3], ?_⟩
    have h := Parabolic.fderiv_fderiv_mul (y := 0) contDiff_lead.contDiffAt hinv v
      !₂[-v 0, -v 1, v 2, v 3]
    have h0 : fderiv ℝ (fun y => 2 / 3 + lead y * (3 * denom y)⁻¹) =
        fderiv ℝ fun y => lead y * (3 * denom y)⁻¹ := funext fun y => fderiv_const_add _
    have hv2 : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq v
      rw [Fin.sum_univ_four] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [← h]
      positivity
    have h01 : coordForm 0 1 v !₂[-v 0, -v 1, v 2, v 3] = -(v 0 ^ 2 + v 1 ^ 2) := by
      rw [coordForm_apply]
      change v 0 * -v 0 + v 1 * -v 1 = _
      ring
    have h23 : coordForm 2 3 v !₂[-v 0, -v 1, v 2, v 3] = v 2 ^ 2 + v 3 ^ 2 := by
      rw [coordForm_apply]
      change v 2 * v 2 + v 3 * v 3 = _
      ring
    rw [h0, h, fderiv_lead, hlead, fderiv_fderiv_lead, denom_zero, h01, h23]
    simp only [zero_apply, zero_mul, mul_zero, add_zero, zero_add]
    refine mul_ne_zero (by norm_num) (ne_of_gt ?_)
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  · have h1 : ∀ᶠ x : Trace in 𝓝 south, denom (chartInv neg x) ≠ 0 :=
      (contDiff_denom.continuous.continuousAt.comp hι.continuousAt).eventually_ne
        (by rw [Function.comp_apply, Function.comp_apply, hι0, denom_zero]; norm_num)
    have h2 : ∀ᶠ x : Trace in 𝓝 south, 1 + neg.1 * height (x : Ambient) ≠ 0 :=
      (continuous_const.add (continuous_const.mul (contMDiff_height.continuous.comp
        continuous_subtype_val))).continuousAt.eventually_ne hp
    filter_upwards [h1, h2] with x hx1 hx2
    exact (congrArg share (chart_chartInv neg hx2)).symm.trans (share_chart_neg hx1)

/-- The Morse function takes its values in `[0, 1]`. -/
theorem level_mem_Icc (x : Trace) : level x ∈ Icc (0 : ℝ) 1 := by
  have hT : 0 ≤ 1 - ‖fib (x : Ambient)‖ ^ 2 := by
    have := x.2.2
    nlinarith [norm_nonneg (fib (x : Ambient))]
  exact ⟨div_nonneg x.2.1 (outerFun_add_pos x.2).le,
    (div_le_one (outerFun_add_pos x.2)).2 (by linarith)⟩

/-- On the incoming end `outerFun` vanishes. -/
theorem outerFun_inCollar {p : EuclideanHalfSpace 1 × S3} (hp : p.1.1 0 = 0) :
    outerFun (inCollar p) = 0 := by
  rw [val_inCollar, outerFun_chart_pos, norm_inVec, show halfLineCoord p.1 = 0 from hp]
  norm_num [inRadius]

/-- On the outgoing end the plane coordinate has norm one. -/
theorem norm_fib_outCollar {p : EuclideanHalfSpace 1 × N3} (hp : p.1.1 0 = 0) :
    ‖fib (outCollar p)‖ = 1 := by
  rw [val_outCollar, norm_fib_outPoint, show halfLineCoord p.1 = 0 from hp]
  norm_num [outRadius]

/-- The level `0` of the Morse function is the incoming end. -/
theorem level_eq_zero_iff (x : Trace) :
    level x = 0 ↔ x ∈ traceBordism.inCollar '' {p | p.1.1 0 = 0} := by
  have hD := outerFun_add_pos x.2
  refine (div_eq_zero_iff.trans (or_iff_left hD.ne')).trans ⟨fun h => ?_, ?_⟩
  · have hx : x ∈ (𝓡∂ 4).boundary Trace := (isBoundaryPoint_iff x).2 (by rw [cut, h, zero_mul])
    rcases boundary_eq_collars.le hx with h' | ⟨p, hp, rfl⟩
    · exact h'
    · exact absurd (norm_fib_outCollar hp) (norm_fib_lt_of_outerFun_nonpos h.le).ne
  · rintro ⟨p, hp, rfl⟩
    exact outerFun_inCollar hp

/-- The level `1` of the Morse function is the outgoing end. -/
theorem level_eq_one_iff (x : Trace) :
    level x = 1 ↔ x ∈ traceBordism.outCollar '' {p | p.1.1 0 = 0} := by
  have hD := outerFun_add_pos x.2
  have h1 : level x = 1 ↔ 1 - ‖fib (x : Ambient)‖ ^ 2 = 0 :=
    (div_eq_one_iff_eq hD.ne').trans (by rw [left_eq_add])
  refine h1.trans ⟨fun h => ?_, ?_⟩
  · have hx : x ∈ (𝓡∂ 4).boundary Trace := (isBoundaryPoint_iff x).2 (by rw [cut, h, mul_zero])
    rcases boundary_eq_collars.le hx with ⟨p, hp, rfl⟩ | h'
    · have h0 := norm_fib_lt_of_outerFun_nonpos (outerFun_inCollar hp).le
      nlinarith [norm_nonneg (fib (inCollar p))]
    · exact h'
  · rintro ⟨p, hp, rfl⟩
    have h0 : ‖fib (outCollar p)‖ = 1 := norm_fib_outCollar hp
    exact (congrArg (fun r : ℝ => 1 - r ^ 2) h0).trans (by norm_num)

/-- **The function is an elementary Morse function**: its levels at `0` and at `1` are the two ends
and its only critical point, the centre over the south pole, is interior and non-degenerate. -/
theorem isElementaryMorseFunction_level :
    ∃ a b : ℝ, a < b ∧ ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ level ∧ (∀ x, level x ∈ Icc a b) ∧
      level ⁻¹' {a} = traceBordism.inCollar '' {p | p.1.1 0 = 0} ∧
      level ⁻¹' {b} = traceBordism.outCollar '' {p | p.1.1 0 = 0} ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) level x → (𝓡∂ 4).IsInteriorPoint x ∧
        Manifold.IsNondegenerateCriticalPointB (𝓡∂ 4) level x) ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ 4) level x}.Subsingleton :=
  ⟨0, 1, one_pos, contMDiff_level, level_mem_Icc, Set.ext level_eq_zero_iff,
    Set.ext level_eq_one_iff, fun x hx => by
      obtain rfl := eq_of_isCriticalPoint hx
      exact ⟨isNondegenerateCriticalPoint_level_south.1, isNondegenerateCriticalPoint_level_south⟩,
    fun x hx y hy => (eq_of_isCriticalPoint hx).trans (eq_of_isCriticalPoint hy).symm⟩

end FloerAnalysis.UnknotTrace
