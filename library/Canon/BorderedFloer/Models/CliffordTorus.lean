/-
The punctured torus in the closed three-ball.
-/
import Canon.BorderedFloer.Models.CliffordPieces
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The punctured torus in the ball

The torus of two angles without the point `(-1, -1)` is embedded in the open ball, between the two
solid tori.

## Main results

* `BorderedFloer.CliffordBall.image_torusPoint`: the punctured torus is the surface between the two
  solid tori.
* `BorderedFloer.CliffordBall.torusPoint_smooth`, `BorderedFloer.CliffordBall.det_velocity_pos`: it
  is smooth, and its velocities and a vector into the upper piece are a positive basis.
* `BorderedFloer.CliffordBall.continuousOn_collar`: at the puncture it runs into the equator.
* `BorderedFloer.CliffordBall.exists_disc_upper`, `BorderedFloer.CliffordBall.exists_disc_lower`:
  the two circles of angles bound discs, one in each piece.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Manifold.ClosedBall BorderedFloer.BallModel HeegaardFloer

noncomputable section

namespace BorderedFloer.CliffordBall

/-- The puncture. -/
abbrev hole : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The punctured torus in the ball: the point whose two coordinates are the angles with the
opposite sign.  No point of the open ball has the coordinates `(1, 1)` of the puncture.  The value
there is the centre of the ball, without meaning (`torusPoint_hole`); the map is neither injective
nor continuous at the puncture, and what is proved about it leaves the puncture out. -/
def torusPoint (q : AngleTorus) : ClosedBall 3 := point (-(q.1 : ℂ)) (-(q.2 : ℂ))

theorem coe_exp_pi : ((Circle.exp π : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The value at the puncture is the centre of the ball, which is the place of the point `(1, 1)`
of the torus. -/
theorem torusPoint_hole :
    (torusPoint hole).val = 0 ∧ (torusPoint (AngleTorus.mk 1 1)).val = 0 := by
  have h : spacePoint 1 1 = 0 := by
    rw [spacePoint, Complex.one_re, sub_sub, one_add_one_eq_two, sub_self, inv_zero, zero_smul]
  have h' : spacePoint (-1) (-1) = 0 := by
    ext i
    fin_cases i <;> simp [spacePoint, vec]
  constructor
  · change shrink (spacePoint (-((Circle.exp π : Circle) : ℂ)) (-((Circle.exp π : Circle) : ℂ))) = 0
    rw [coe_exp_pi, neg_neg, h, shrink, smul_zero]
  · change shrink (spacePoint (-((1 : Circle) : ℂ)) (-((1 : Circle) : ℂ))) = 0
    rw [Circle.coe_one, h', shrink, smul_zero]

/-- Off the puncture the coordinates of the torus are the angles. -/
theorem torusPoint_spec {q : AngleTorus} (hq : q ≠ hole) :
    left (torusPoint q) = -(q.1 : ℂ) ∧ right (torusPoint q) = -(q.2 : ℂ) ∧
      4 * depth (torusPoint q) ^ 2 = 2 + (q.1 : ℂ).re + (q.2 : ℂ).re ∧
      0 < 2 + (q.1 : ℂ).re + (q.2 : ℂ).re := by
  have hre : ∀ u : Circle, -1 ≤ (u : ℂ).re ∧ ((u : ℂ).re = -1 → u = Circle.exp π) := fun u => by
    have h := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    refine ⟨by nlinarith [mul_self_nonneg (u : ℂ).im], fun h1 => Circle.ext ?_⟩
    rw [coe_exp_pi]
    refine Complex.ext (by simpa using h1) ?_
    rw [h1] at h
    have h2 : (u : ℂ).im = 0 := by
      have : (u : ℂ).im * (u : ℂ).im = 0 := by linarith
      simpa using this
    simpa using h2
  have hpos : 0 < 2 + (q.1 : ℂ).re + (q.2 : ℂ).re := by
    by_contra hle
    have h1 := hre q.1
    have h2 := hre q.2
    exact hq (Prod.ext (h1.2 (by linarith)) (h2.2 (by linarith)))
  obtain ⟨h1, h2, h3⟩ := point_spec (a := -(q.1 : ℂ)) (b := -(q.2 : ℂ))
    (by simp [Circle.norm_coe]; norm_num) (by simp only [Complex.neg_re]; linarith)
  exact ⟨h2, h3, by simpa [sub_eq_add_neg, torusPoint] using h1, hpos⟩

/-- The points of the torus are inside the ball. -/
theorem norm_torusPoint_lt (q : AngleTorus) : ‖(torusPoint q).val‖ < 1 := norm_shrink_lt _

/-- The image of the punctured torus is the part of the surface inside the ball. -/
theorem image_torusPoint : torusPoint '' {hole}ᶜ = {y | ‖y.val‖ < 1 ∧ side y = 0} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨norm_torusPoint_lt q, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := torusPoint_spec hq
    refine (norm_left_eq_one_iff.1 ?_).resolve_right (norm_torusPoint_lt q).ne
    rw [h1, norm_neg, Circle.norm_coe]
  · rintro ⟨hy, hs⟩
    have h1 : ‖left y‖ = 1 := norm_left_eq_one_iff.2 (Or.inl hs)
    have h2 : ‖right y‖ = 1 := by
      have := (norm_spec y).1
      rw [h1] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    have hd : 0 < depth y := (depth_spec y).1.lt_of_ne fun h => hy.ne (depth_eq_zero.1 h.symm)
    let q : AngleTorus := AngleTorus.mk ⟨-left y, mem_sphere_zero_iff_norm.2 (by rwa [norm_neg])⟩
      ⟨-right y, mem_sphere_zero_iff_norm.2 (by rwa [norm_neg])⟩
    refine ⟨q, fun h => ?_, ?_⟩
    · have e1 : -left y = -1 := (congrArg (fun q : AngleTorus => (q.1 : ℂ)) h).trans coe_exp_pi
      have e2 : -right y = -1 := (congrArg (fun q : AngleTorus => (q.2 : ℂ)) h).trans coe_exp_pi
      have e3 := congrArg Complex.re (neg_injective e1)
      have e4 := congrArg Complex.re (neg_injective e2)
      simp only [left, right, Complex.one_re] at e3 e4
      nlinarith
    · change point (-(-left y)) (-(-right y)) = y
      rw [neg_neg, neg_neg, point_left_right hy]

/-- The torus near a point, over the plane of the angles. -/
def nearMap (q : AngleTorus) (z : ℂ) : E3 :=
  spacePoint (-((q.1 : ℂ) * Complex.exp ((z.re : ℂ) * Complex.I)))
    (-((q.2 : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I)))

/-- The torus near a point in coordinates. -/
theorem nearMap_eq (q : AngleTorus) (z : ℂ) : nearMap q z =
    (2 + ((q.1 : ℂ).re * Real.cos z.re - (q.1 : ℂ).im * Real.sin z.re) +
      ((q.2 : ℂ).re * Real.cos z.im - (q.2 : ℂ).im * Real.sin z.im))⁻¹ •
    vec (((q.1 : ℂ).re * Real.cos z.re - (q.1 : ℂ).im * Real.sin z.re) -
        ((q.2 : ℂ).re * Real.cos z.im - (q.2 : ℂ).im * Real.sin z.im))
      (-((q.1 : ℂ).re * Real.sin z.re + (q.1 : ℂ).im * Real.cos z.re) -
        ((q.2 : ℂ).re * Real.sin z.im + (q.2 : ℂ).im * Real.cos z.im))
      (-((q.1 : ℂ).re * Real.sin z.re + (q.1 : ℂ).im * Real.cos z.re) +
        ((q.2 : ℂ).re * Real.sin z.im + (q.2 : ℂ).im * Real.cos z.im)) := by
  have hm : ∀ (a : ℂ) (t : ℝ), (a * Complex.exp ((t : ℂ) * Complex.I)).re =
      a.re * Real.cos t - a.im * Real.sin t ∧ (a * Complex.exp ((t : ℂ) * Complex.I)).im =
      a.re * Real.sin t + a.im * Real.cos t := fun a t => by
    rw [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  simp only [nearMap, spacePoint, Complex.neg_re, Complex.neg_im, hm]
  congr 2 <;> ring

/-- The coordinates of a vector as a linear map. -/
def vecMap : (Fin 3 → ℝ) →L[ℝ] E3 := ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] E3)

/-- A curve with given coordinates has the vector of their derivatives as velocity. -/
theorem hasDerivAt_vec {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun t => vec (a t) (b t) (c t)) (vec a' b' c') t := by
  refine vecMap.hasFDerivAt.comp_hasDerivAt (f := fun t => ![a t, b t, c t]) (f' := ![a', b', c'])
    t (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [ha, hb, hc]

/-- A map with given smooth coordinates is smooth. -/
theorem contDiffAt_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (hc : ContDiffAt ℝ ∞ c x) :
    ContDiffAt ℝ ∞ (fun x => vec (a x) (b x) (c x)) x := by
  refine vecMap.contDiff.contDiffAt.comp (f := fun x => ![a x, b x, c x]) x
    (contDiffAt_pi.2 fun i => ?_)
  fin_cases i
  exacts [ha, hb, hc]

/-- The velocity of the torus along the first angle. -/
def velocityFst (q : AngleTorus) : E3 :=
  (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ • vec (-(q.1 : ℂ).im) (-(q.1 : ℂ).re) (-(q.1 : ℂ).re) +
    ((q.1 : ℂ).im * (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ ^ 2) •
      vec ((q.1 : ℂ).re - (q.2 : ℂ).re) (-(q.1 : ℂ).im - (q.2 : ℂ).im)
        (-(q.1 : ℂ).im + (q.2 : ℂ).im)

/-- The velocity of the torus along the second angle. -/
def velocitySnd (q : AngleTorus) : E3 :=
  (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ • vec (q.2 : ℂ).im (-(q.2 : ℂ).re) (q.2 : ℂ).re +
    ((q.2 : ℂ).im * (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ ^ 2) •
      vec ((q.1 : ℂ).re - (q.2 : ℂ).re) (-(q.1 : ℂ).im - (q.2 : ℂ).im)
        (-(q.1 : ℂ).im + (q.2 : ℂ).im)

/-- The torus is smooth near its points off the puncture, with the two velocities. -/
theorem nearMap_spec {q : AngleTorus} (hq : q ≠ hole) : ContDiffAt ℝ ∞ (nearMap q) 0 ∧
    ∀ v : ℂ, fderiv ℝ (nearMap q) 0 v = v.re • velocityFst q + v.im • velocitySnd q := by
  obtain ⟨-, -, -, hD⟩ := torusPoint_spec hq
  have hsm : ContDiffAt ℝ ∞ (nearMap q) 0 := by
    have hr : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
    have h1 := hr.cos
    have h2 := hr.sin
    have h3 := hi.cos
    have h4 := hi.sin
    rw [funext (nearMap_eq q)]
    refine ContDiffAt.smul (ContDiffAt.inv (𝕜' := ℝ) (ContDiff.contDiffAt (by fun_prop)) ?_)
      (contDiffAt_vec ?_ ?_ ?_)
    · simpa using hD.ne'
    all_goals exact ContDiff.contDiffAt (by fun_prop)
  refine ⟨hsm, fun v => ?_⟩
  have hd := (hsm.differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ v : ℂ, HasDerivAt (fun t : ℝ => nearMap q ((t : ℂ) * v))
      (fderiv ℝ (nearMap q) 0 v) 0 := fun v => by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * v) v 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hd hl (by simp)
  have hcomb : fderiv ℝ (nearMap q) 0 v =
      v.re • fderiv ℝ (nearMap q) 0 1 + v.im • fderiv ℝ (nearMap q) 0 Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    exact Complex.ext (by simp) (by simp)
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hk : ∀ k : ℝ, HasDerivAt (fun _ : ℝ => k) 0 0 := fun k => hasDerivAt_const 0 k
  have hR : ∀ a : ℂ, HasDerivAt (fun t => a.re * Real.cos t - a.im * Real.sin t) (-a.im) 0 :=
    fun a => by simpa using (hc.const_mul a.re).fun_sub (hs.const_mul a.im)
  have hI : ∀ a : ℂ, HasDerivAt (fun t => a.re * Real.sin t + a.im * Real.cos t) a.re 0 :=
    fun a => by simpa using (hs.const_mul a.re).fun_add (hc.const_mul a.im)
  have e1 : fderiv ℝ (nearMap q) 0 1 = velocityFst q := by
    have h1 := hR q.1
    have h2 := hI q.1
    have hD1 := (((hk 2).fun_add h1).fun_add (hk (q.2 : ℂ).re)).fun_inv (by simpa using hD.ne')
    have hV := hasDerivAt_vec (h1.fun_sub (hk (q.2 : ℂ).re)) (h2.fun_neg.fun_sub (hk (q.2 : ℂ).im))
      (h2.fun_neg.fun_add (hk (q.2 : ℂ).im))
    have hV1 := (hD1.fun_smul hV).congr_of_eventuallyEq (f₁ := fun t : ℝ => nearMap q ((t : ℂ) * 1))
      (Filter.Eventually.of_forall fun t => by
        simp only [nearMap_eq, mul_one, Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero,
          Real.sin_zero, mul_zero, sub_zero, zero_add])
    refine (hline 1).unique (hV1.congr_deriv ?_)
    simp only [velocityFst, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add,
      add_zero, neg_neg, div_eq_mul_inv, inv_pow]
  have e2 : fderiv ℝ (nearMap q) 0 Complex.I = velocitySnd q := by
    have h1 := hR q.2
    have h2 := hI q.2
    have hD1 := ((hk (2 + (q.1 : ℂ).re)).fun_add h1).fun_inv (by simpa using hD.ne')
    have hV := hasDerivAt_vec ((hk (q.1 : ℂ).re).fun_sub h1) ((hk (-(q.1 : ℂ).im)).fun_sub h2)
      ((hk (-(q.1 : ℂ).im)).fun_add h2)
    have hV1 := (hD1.fun_smul hV).congr_of_eventuallyEq
      (f₁ := fun t : ℝ => nearMap q ((t : ℂ) * Complex.I)) (Filter.Eventually.of_forall fun t => by
        simp only [nearMap_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
          Complex.I_im, mul_one, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero, zero_add])
    refine (hline Complex.I).unique (hV1.congr_deriv ?_)
    simp only [velocitySnd, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_add,
      neg_neg, div_eq_mul_inv, inv_pow, zero_sub]
  rw [hcomb, e1, e2]

/-- Near a point the torus is the image of the plane of the angles. -/
theorem torusPoint_eventuallyEq (q : AngleTorus) :
    torusPoint =ᶠ[𝓝 q] fun x => ballPoint (nearMap q (chartAt ℂ q x)) := by
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q)] with x hx
  have h : (chartAt ℂ q).symm (chartAt ℂ q x) = x := (chartAt ℂ q).left_inv hx
  have h1 : x = AngleTorus.mk (q.1 * Circle.exp (chartAt ℂ q x).re)
      (q.2 * Circle.exp (chartAt ℂ q x).im) := h.symm.trans (AngleTorus.chart_symm_apply q _)
  have e1 := congrArg (fun r : AngleTorus => (r.1 : ℂ)) h1
  have e2 := congrArg (fun r : AngleTorus => (r.2 : ℂ)) h1
  change (x.1 : ℂ) = ((q.1 * Circle.exp (chartAt ℂ q x).re : Circle) : ℂ) at e1
  change (x.2 : ℂ) = ((q.2 * Circle.exp (chartAt ℂ q x).im : Circle) : ℂ) at e2
  rw [Circle.coe_mul, Circle.coe_exp] at e1 e2
  rw [torusPoint, nearMap, point, e1, e2]

/-- A map into the ball that factors through the chart of the torus at a point is smooth there,
with the differential of that factorisation. -/
theorem smooth_through_chart {f : AngleTorus → ClosedBall 3} {g : ℂ → E3} {q : AngleTorus} {z : ℂ}
    (hz : chartAt ℂ q q = z) (hg : ContDiffAt ℝ ∞ g z)
    (hf : f =ᶠ[𝓝 q] fun x => ballPoint (g (chartAt ℂ q x))) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ f q ∧ ∀ v : ℂ,
      ClosedBall.derivEquiv (f q) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) f q v) =
        fderiv ℝ shrink (g z) (fderiv ℝ g z v) := by
  subst hz
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ q : AngleTorus → ℂ) q :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := q)
  have hp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E3) ∞ (fun x => g (chartAt ℂ q x)) q :=
    hg.contMDiffAt.comp q hc
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ f q :=
    ((contMDiff_ballPoint _).comp _ hp).congr_of_eventuallyEq hf
  refine ⟨hs, fun v => ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ q : AngleTorus → ℂ) q =
      ContinuousLinearMap.id ℝ _ :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, ℂ)) (x := q)
  have h1 := ((ClosedBall.contMDiff_val (f q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (((contDiff_shrink.differentiable (by simp) _).hasFDerivAt.comp _
    (hg.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt.comp q
      (hd ▸ (hc.mdifferentiableAt (by simp)).hasMFDerivAt)).congr_of_eventuallyEq
        (hf.fun_comp ClosedBall.val)
  exact congrArg (fun L : ℂ →L[ℝ] E3 => L v) (hasMFDerivAt_unique h1 h2)

/-- Off the puncture the torus is smooth, with the two velocities. -/
theorem torusPoint_smooth {q : AngleTorus} (hq : q ≠ hole) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ torusPoint q ∧ ∀ v : ℂ,
      ClosedBall.derivEquiv (torusPoint q) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) torusPoint q v) =
        fderiv ℝ shrink (nearMap q 0) (v.re • velocityFst q + v.im • velocitySnd q) := by
  have h0 : (chartAt ℂ q : AngleTorus → ℂ) q = 0 := by
    change AngleTorus.chart q q = 0
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  obtain ⟨h1, h2⟩ := smooth_through_chart h0 (nearMap_spec hq).1 (torusPoint_eventuallyEq q)
  exact ⟨h1, fun v => (h2 v).trans (congrArg _ ((nearMap_spec hq).2 v))⟩

/-- The punctured torus is embedded in the ball. -/
theorem isEmbedding_torusPoint :
    Topology.IsEmbedding (({hole}ᶜ : Set AngleTorus).domRestrict torusPoint) := by
  have hc : Continuous (({hole}ᶜ : Set AngleTorus).domRestrict torusPoint) :=
    continuousOn_iff_continuous_domRestrict.1 fun q hq =>
      (torusPoint_smooth hq).1.continuousAt.continuousWithinAt
  have hT : Topology.IsEmbedding fun q : AngleTorus => (-(q.1 : ℂ), -(q.2 : ℂ)) := by
    refine (Continuous.isClosedEmbedding ?_ fun p q h => ?_).isEmbedding
    · exact (continuous_subtype_val.comp AngleTorus.continuous_fst).neg.prodMk
        (continuous_subtype_val.comp AngleTorus.continuous_snd).neg
    · exact Prod.ext (Circle.ext (neg_injective (congrArg Prod.fst h)))
        (Circle.ext (neg_injective (congrArg Prod.snd h)))
  refine Topology.IsEmbedding.of_comp hc
    (continuous_coordinates.1.1.prodMk continuous_coordinates.1.2) ?_
  convert hT.comp Topology.IsEmbedding.subtypeVal using 1
  funext q
  obtain ⟨h1, h2, -⟩ := torusPoint_spec q.2
  exact Prod.ext h1 h2

/-- The differential of the shrinking of three-space. -/
theorem fderiv_shrink (w v : E3) :
    fderiv ℝ shrink w v = factor w • (v - (factor w ^ 2 * inner ℝ w v) • w) := by
  have hd : DifferentiableAt ℝ shrink w := contDiff_shrink.differentiable (by simp) w
  have h : HasDerivAt (fun t : ℝ => shrink (w + t • v)) (fderiv ℝ shrink w v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w) (by simp)
  exact h.unique (hasDerivAt_shrink w v)

/-- The shrinking keeps the orientation. -/
theorem det_shrink_pos (w : E3) {u : Fin 3 → E3}
    (hu : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det u) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => fderiv ℝ shrink w (u i) := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with he
  have hf : factor w ^ 2 * (1 + ‖w‖ ^ 2) = 1 := by
    have hp : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    rw [factor, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hdet : LinearMap.det (fderiv ℝ shrink w : E3 →ₗ[ℝ] E3) = factor w ^ 5 := by
    have h := Module.Basis.det_comp e (fderiv ℝ shrink w : E3 →ₗ[ℝ] E3) e
    rw [e.det_self, mul_one] at h
    rw [← h, Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Function.comp_apply, ContinuousLinearMap.coe_coe,
      fderiv_shrink]
    rw [norm_sq_eq] at hf
    simp [he, EuclideanSpace.inner_single_right]
    linear_combination (-factor w ^ 3) * hf
  have h := Module.Basis.det_comp e (fderiv ℝ shrink w : E3 →ₗ[ℝ] E3) u
  change 0 < e.det ((fderiv ℝ shrink w : E3 →ₗ[ℝ] E3) ∘ u)
  rw [h, hdet]
  exact mul_pos (pow_pos (factor_pos w) 5) hu

/-- The height over the surface, in the coordinates of three-space. -/
theorem side_ballPoint (w : E3) : side (ballPoint w) =
    factor w ^ 3 * ((w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - 1) * w 0 - 2 * w 1 * w 2) := by
  have hf : factor w ^ 2 * (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) = 1 := by
    have hp : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
    rw [← norm_sq_eq, factor, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hi : ∀ i, (ballPoint w).val i = factor w * w i := fun _ => rfl
  simp only [side, depth_ballPoint, hi]
  linear_combination (-(factor w * w 0)) * hf

/-- The direction across the torus into the upper piece. -/
def normal (q : AngleTorus) : E3 :=
  vec (-((q.1 : ℂ).re + (q.2 : ℂ).re + 2 * (q.1 : ℂ).re * (q.2 : ℂ).re))
    ((q.1 : ℂ).im * (1 + (q.2 : ℂ).re) - (q.2 : ℂ).im * (1 + (q.1 : ℂ).re))
    ((q.1 : ℂ).im * (1 + (q.2 : ℂ).re) + (q.2 : ℂ).im * (1 + (q.1 : ℂ).re))

/-- The velocities of the torus, followed by the direction across it, are a positive basis. -/
theorem det_velocity_pos {q : AngleTorus} (hq : q ≠ hole) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![velocityFst q, velocitySnd q, normal q] := by
  obtain ⟨-, -, -, hD⟩ := torusPoint_spec hq
  have h1 : (q.1 : ℂ).im ^ 2 + (q.1 : ℂ).re ^ 2 = 1 := by
    have := Complex.sq_norm (q.1 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have h2 : (q.2 : ℂ).im ^ 2 + (q.2 : ℂ).re ^ 2 = 1 := by
    have := Complex.sq_norm (q.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have h3 := inv_mul_cancel₀ hD.ne'
  have hval : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![velocityFst q, velocitySnd q, normal q] = 2 * (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, velocityFst, velocitySnd, normal]
    generalize (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ = r at h3 ⊢
    generalize (q.1 : ℂ).re = a at *
    generalize (q.1 : ℂ).im = b at *
    generalize (q.2 : ℂ).re = c at *
    generalize (q.2 : ℂ).im = d at *
    simp [vec]
    linear_combination
      (r ^ 2 * ((2 + a + c) * r * (4 * d ^ 2 + 2 * c ^ 2) + 2 * c * (c + 1))) * h1 +
      (r ^ 2 * ((2 + a + c) * r * (4 - 2 * a ^ 2) + 2 * a * (a + 1))) * h2 +
      (4 * r ^ 2 - 2 * r ^ 2 * (a ^ 2 + c ^ 2) + 2 * r) * h3
  rw [hval]
  positivity

/-- The punctured torus is immersed. -/
theorem injective_mfderiv_torusPoint {q : AngleTorus} (hq : q ≠ hole) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) torusPoint q) := by
  intro v v' h
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hli := (e.is_basis_iff_det.2 (isUnit_iff_ne_zero.2
    (det_shrink_pos (nearMap q 0) (det_velocity_pos hq)).ne')).1
  have hs := (torusPoint_smooth hq).2
  have h1 := (hs v).symm.trans ((congrArg (ClosedBall.derivEquiv (torusPoint q)) h).trans (hs v'))
  simp only [map_add, map_smul] at h1
  have h2 := Fintype.linearIndependent_iff.1 hli
    ![Complex.re v - Complex.re v', Complex.im v - Complex.im v', 0] (by
      simp only [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_smul, zero_smul]
      rw [add_zero, ← sub_eq_zero.2 h1]
      abel)
  exact Complex.ext (sub_eq_zero.1 (h2 0)) (sub_eq_zero.1 (h2 1))

/-- The direction across the torus goes into the upper piece. -/
theorem eventually_mem_upper {q : AngleTorus} (hq : q ≠ hole) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ballPoint (nearMap q 0 + t • normal q) ∈ upper := by
  obtain ⟨-, -, -, hD⟩ := torusPoint_spec hq
  have h1 : (q.1 : ℂ).im ^ 2 + (q.1 : ℂ).re ^ 2 = 1 := by
    have := Complex.sq_norm (q.1 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have h2 : (q.2 : ℂ).im ^ 2 + (q.2 : ℂ).re ^ 2 = 1 := by
    have := Complex.sq_norm (q.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    linarith
  have h3 := inv_mul_cancel₀ hD.ne'
  have hX : nearMap q 0 = (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ •
      vec ((q.1 : ℂ).re - (q.2 : ℂ).re) (-(q.1 : ℂ).im - (q.2 : ℂ).im)
        (-(q.1 : ℂ).im + (q.2 : ℂ).im) := by simp [nearMap_eq]
  obtain ⟨H, K, hval⟩ : ∃ H K : ℝ, ∀ t : ℝ, let w := nearMap q 0 + t • normal q
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 - 1) * w 0 - 2 * w 1 * w 2 = t * (4 + t * (H + t * K)) := by
    set X := nearMap q 0 with hX'
    set N := normal q with hN'
    refine ⟨(N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) * X 0 + 2 * (X 0 * N 0 + X 1 * N 1 + X 2 * N 2) * N 0 -
      2 * N 1 * N 2, (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) * N 0, fun t => ?_⟩
    have e1 : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1) * X 0 - 2 * X 1 * X 2 = 0 := by
      rw [hX]
      generalize (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ = r at h3 ⊢
      generalize (q.1 : ℂ).re = a at *
      generalize (q.1 : ℂ).im = b at *
      generalize (q.2 : ℂ).re = c at *
      generalize (q.2 : ℂ).im = d at *
      simp only [PiLp.smul_apply, vec_apply, smul_eq_mul]
      linear_combination (2 * r ^ 2 * (r * (a - c) - 1)) * h1 +
        (2 * r ^ 2 * (r * (a - c) + 1)) * h2 + (r * (c - a) * (r * (c + a) - 2 * r - 1)) * h3
    have e2 : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1) * N 0 +
        2 * (X 0 * N 0 + X 1 * N 1 + X 2 * N 2) * X 0 - 2 * (X 1 * N 2 + X 2 * N 1) = 4 := by
      rw [hX, hN', normal]
      generalize (2 + (q.1 : ℂ).re + (q.2 : ℂ).re)⁻¹ = r at h3 ⊢
      generalize (q.1 : ℂ).re = a at *
      generalize (q.1 : ℂ).im = b at *
      generalize (q.2 : ℂ).re = c at *
      generalize (q.2 : ℂ).im = d at *
      simp only [PiLp.smul_apply, vec_apply, smul_eq_mul]
      linear_combination
        (2 * r ^ 2 * (2 * c ^ 2 - 4 * c * a + c - 3 * a) + 4 * r * (c + 1)) * h1 +
        (2 * r ^ 2 * (2 * a ^ 2 - 4 * c * a + a - 3 * c) + 4 * r * (a + 1)) * h2 +
        (r * (2 * c * a * (c + a) + 3 * (c - a) ^ 2 - 2 * (c + a)) - 2 * c * a - c - a + 4) * h3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination e1 + t * e2
  have hc : ContinuousAt (fun t : ℝ => 4 + t * (H + t * K)) 0 := by fun_prop
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < 4 + t * (H + t * K) :=
    (hc.eventually (lt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
  change 0 ≤ side _
  rw [side_ballPoint, hval t]
  exact mul_nonneg (pow_nonneg (factor_pos _).le 3) (mul_nonneg (le_of_lt ht0) ht.le)

/-- The sine and the cosine by the cardinal sine. -/
theorem sinc_spec (x : ℝ) : Real.sin x = x * Real.sinc x ∧
    Real.cos x = 1 - x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have h : ∀ x : ℝ, Real.sin x = x * Real.sinc x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]
  refine ⟨h x, ?_⟩
  have h1 := Real.cos_sq_add_sin_sq (x / 2)
  have h2 := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2
  rw [h (x / 2)] at h1
  linear_combination h2 + 2 * h1

/-- The angles of a point near the puncture. -/
theorem endChart_symm_polar (r s : ℝ) :
    (AnalyticDiagramTest.endChart hole).symm ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) =
      AngleTorus.mk (Circle.exp π * Circle.exp (r * Real.cos (s + π / 4)))
        (Circle.exp π * Circle.exp (r * Real.sin (s + π / 4))) := by
  have h : AnalyticDiagramTest.rotation.symm ((r : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((s + π / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Homeomorph.symm_apply_eq]
    change _ = Complex.exp ((-(π / 4) : ℝ) * Complex.I) * _
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  change (AngleTorus.chart hole).symm (AnalyticDiagramTest.rotation.symm _) = _
  rw [h, AngleTorus.chart_symm_apply, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- The torus near the puncture, in polar coordinates. -/
def collarVec (r A B : ℝ) : E3 :=
  (2 * √((A ^ 2 * Real.sinc (r * A / 2) ^ 2 + B ^ 2 * Real.sinc (r * B / 2) ^ 2) / 2))⁻¹ •
    vec (r * (A ^ 2 * Real.sinc (r * A / 2) ^ 2 - B ^ 2 * Real.sinc (r * B / 2) ^ 2) / 2)
      (A * Real.sinc (r * A) + B * Real.sinc (r * B))
      (A * Real.sinc (r * A) - B * Real.sinc (r * B))

/-- The value of the torus near the puncture. -/
theorem torusPoint_polar {r A B : ℝ} (hr : 0 < r)
    (hq : AngleTorus.mk (Circle.exp π * Circle.exp (r * A)) (Circle.exp π * Circle.exp (r * B)) ≠
      hole) :
    0 < A ^ 2 * Real.sinc (r * A / 2) ^ 2 + B ^ 2 * Real.sinc (r * B / 2) ^ 2 ∧
    (torusPoint (AngleTorus.mk (Circle.exp π * Circle.exp (r * A))
      (Circle.exp π * Circle.exp (r * B)))).val = collarVec r A B := by
  obtain ⟨-, -, hd, hD⟩ := torusPoint_spec hq
  have hre : ∀ x : ℝ, ((Circle.exp π * Circle.exp x : Circle) : ℂ).re = -Real.cos x ∧
      ((Circle.exp π * Circle.exp x : Circle) : ℂ).im = -Real.sin x := fun x => by
    rw [Circle.coe_mul, coe_exp_pi, Circle.coe_exp, neg_one_mul, Complex.neg_re, Complex.neg_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  set q := AngleTorus.mk (Circle.exp π * Circle.exp (r * A)) (Circle.exp π * Circle.exp (r * B))
  have hq1 : (q.1 : ℂ).re = -Real.cos (r * A) ∧ (q.1 : ℂ).im = -Real.sin (r * A) := hre _
  have hq2 : (q.2 : ℂ).re = -Real.cos (r * B) ∧ (q.2 : ℂ).im = -Real.sin (r * B) := hre _
  have hval : (torusPoint q).val = depth (torusPoint q) • spacePoint (-(q.1 : ℂ)) (-(q.2 : ℂ)) := by
    rw [torusPoint, point, depth_ballPoint]
    rfl
  obtain ⟨sA, cA⟩ := sinc_spec (r * A)
  obtain ⟨sB, cB⟩ := sinc_spec (r * B)
  set G := A ^ 2 * Real.sinc (r * A / 2) ^ 2 + B ^ 2 * Real.sinc (r * B / 2) ^ 2 with hG
  have hDG : 2 + (q.1 : ℂ).re + (q.2 : ℂ).re = r ^ 2 * (G / 2) := by
    rw [hq1.1, hq2.1, cA, cB, hG]
    ring
  have hGpos : 0 < G := by
    rw [hDG] at hD
    have := pos_of_mul_pos_right hD (sq_nonneg r)
    linarith
  refine ⟨hGpos, ?_⟩
  have hg : 0 < √(G / 2) := Real.sqrt_pos.2 (by linarith)
  have hg2 : √(G / 2) ^ 2 = G / 2 := Real.sq_sqrt (by linarith)
  have hdep : depth (torusPoint q) = r * √(G / 2) / 2 := by
    refine (pow_left_inj₀ (depth_spec _).1 (by positivity) two_ne_zero).1 ?_
    rw [div_pow, mul_pow, hg2]
    linarith
  rw [hval, hdep, collarVec, ← hG, spacePoint]
  simp only [Complex.neg_re, Complex.neg_im, hq1, hq2, neg_neg]
  rw [show 2 - Real.cos (r * A) - Real.cos (r * B) = r ^ 2 * √(G / 2) ^ 2 by
    rw [hg2, ← hDG, hq1.1, hq2.1]; ring, cA, cB, sA, sB]
  have e : ∀ {s t x y z x' y' z' : ℝ}, s * r = t → x = r * x' → y = r * y' → z = r * z' →
      s • vec x y z = t • vec x' y' z' := by
    rintro s _ _ _ _ x y z rfl rfl rfl rfl
    ext i
    fin_cases i <;> exact (mul_assoc s r _).symm
  rw [smul_smul]
  exact e (by field_simp) (by ring) (by ring) (by ring)

/-- The torus runs into the equator, once around with the boundary of the puncture. -/
theorem continuousOn_collar : ContinuousOn (fun v : ℝ × ℝ =>
    if v.2 = 0 then capPoint (((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * v.1 : ℝ) : ℂ) * Complex.I))
    else torusPoint ((AnalyticDiagramTest.endChart hole).symm
      ((v.2 : ℂ) * Complex.exp (((-(2 * π) * v.1 : ℝ) : ℂ) * Complex.I))))
    (Icc 0 1 ×ˢ Ico 0 1) := by
  let A : ℝ × ℝ → ℝ := fun v => Real.cos (-(2 * π) * v.1 + π / 4)
  let B : ℝ × ℝ → ℝ := fun v => Real.sin (-(2 * π) * v.1 + π / 4)
  have hAB : ∀ v, A v ^ 2 + B v ^ 2 = 1 := fun v => Real.cos_sq_add_sin_sq _
  have hA : Continuous A := by fun_prop
  have hB : Continuous B := by fun_prop
  have hne : ∀ v ∈ Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, v.2 ≠ 0 →
      AngleTorus.mk (Circle.exp π * Circle.exp (v.2 * A v))
        (Circle.exp π * Circle.exp (v.2 * B v)) ≠ hole := by
    intro v hv h0 h
    rw [← endChart_symm_polar] at h
    set z : ℂ := (v.2 : ℂ) * Complex.exp (((-(2 * π) * v.1 : ℝ) : ℂ) * Complex.I)
    have hz : ‖z‖ = v.2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hv.2.1]
    have hz' := (AnalyticDiagramTest.endChart hole).right_inv (x := z)
      (by rw [AnalyticDiagramTest.endChart_target, mem_ball_zero_iff, hz]; exact hv.2.2)
    rw [h, (AnalyticDiagramTest.endChart_spec hole).2.1] at hz'
    rw [← hz', norm_zero] at hz
    exact h0 hz.symm
  refine isEmbedding_val.isInducing.continuousOn_iff.2
    (ContinuousOn.congr (f := fun v => collarVec v.2 (A v) (B v)) ?_ fun v hv => ?_)
  · have hs := Real.continuous_sinc
    have h2 : Continuous fun v : ℝ × ℝ => 2 * √((A v ^ 2 * Real.sinc (v.2 * A v / 2) ^ 2 +
        B v ^ 2 * Real.sinc (v.2 * B v / 2) ^ 2) / 2) := by fun_prop
    refine ContinuousOn.smul (h2.continuousOn.inv₀ fun v hv => ?_) (Continuous.continuousOn ?_)
    · have : 0 < A v ^ 2 * Real.sinc (v.2 * A v / 2) ^ 2 +
          B v ^ 2 * Real.sinc (v.2 * B v / 2) ^ 2 := by
        rcases hv.2.1.eq_or_lt with h0 | h0
        · simp [← h0, hAB v]
        · exact (torusPoint_polar h0 (hne v hv h0.ne')).1
      positivity
    · refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
  · rcases hv.2.1.eq_or_lt with h0 | h0
    · simp only [Function.comp_apply, ← h0, if_true, collarVec, zero_mul, zero_div, Real.sinc_zero,
        one_pow, mul_one, hAB v]
      have h2 : ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (((2 * π * v.1 : ℝ) : ℂ) * Complex.I)‖ =
          1 / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
        norm_num
      change capVec _ = _
      rw [capVec, den, h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hA' : A v = √2 / 2 * (Real.cos (2 * π * v.1) + Real.sin (2 * π * v.1)) := by
        simp only [A, neg_mul, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four]
        ring
      have hB' : B v = √2 / 2 * (Real.cos (2 * π * v.1) - Real.sin (2 * π * v.1)) := by
        simp only [B, neg_mul, Real.sin_add, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
          Real.sin_pi_div_four]
        ring
      have h3 : 2 * √(1 / 2 : ℝ) = √2 := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, Real.div_sqrt]
      have h4 : √(2 : ℝ) ≠ 0 := by positivity
      rw [hA', hB', h3]
      ext i
      fin_cases i <;> simp [vec] <;> field_simp <;> ring
    · simp only [Function.comp_apply, h0.ne', if_false]
      rw [endChart_symm_polar]
      exact (torusPoint_polar h0 (hne v hv h0.ne')).2

/-- The circle of the torus with second angle zero bounds a disc in the upper piece. -/
theorem exists_disc_upper : ∃ F : Metric.closedBall (0 : ℂ) 1 → ClosedBall 3,
    Topology.IsEmbedding F ∧ range F ⊆ upper ∧
    (∀ z, (side (F z) = 0 ∨ ‖(F z).val‖ = 1) ↔ ‖(z : ℂ)‖ = 1) ∧
    F '' {z | ‖(z : ℂ)‖ = 1} = torusPoint '' {q | q.2 = 1} := by
  let s : ℂ → ℂ := fun z => ((-√(2 - ‖z‖ ^ 2) : ℝ) : ℂ)
  have hs : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ^ 2 + ‖s z‖ ^ 2 = 2 ∧
      (z : ℂ).re + (s z).re < 2 ∧ ‖(z : ℂ)‖ ^ 2 ≤ 1 := fun z => by
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have hz2 : ‖(z : ℂ)‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 hz
    refine ⟨?_, ?_, hz2⟩
    · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
      ring
    · have h1 := (Complex.re_le_norm (z : ℂ)).trans hz
      have h2 : (s z).re = -√(2 - ‖(z : ℂ)‖ ^ 2) := Complex.ofReal_re _
      linarith [Real.sqrt_nonneg (2 - ‖(z : ℂ)‖ ^ 2)]
  let F : Metric.closedBall (0 : ℂ) 1 → ClosedBall 3 := fun z => point z (s z)
  have hF : ∀ z, left (F z) = z ∧ right (F z) = s z ∧ ‖(F z).val‖ < 1 := fun z =>
    ⟨(point_spec (hs z).1 (hs z).2.1).2.1, (point_spec (hs z).1 (hs z).2.1).2.2, norm_shrink_lt _⟩
  have hc : Continuous F := by
    have h1 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ) := continuous_subtype_val
    have h2 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => s z :=
      Complex.continuous_ofReal.comp (by fun_prop)
    have h3 := Complex.continuous_re.comp h1
    have h4 := Complex.continuous_im.comp h1
    have h5 := Complex.continuous_re.comp h2
    have h6 := Complex.continuous_im.comp h2
    refine contMDiff_ballPoint.continuous.comp (Continuous.smul
      (((continuous_const.sub h3).sub h5).inv₀ fun z => ?_)
      ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)))
    · exact (by linarith [(hs z).2.1] : (0 : ℝ) < 2 - (z : ℂ).re - (s z).re).ne'
    · fin_cases i
      exacts [h5.sub h3, h4.add h6, h4.sub h6]
  refine ⟨F, (hc.isClosedEmbedding fun z w h => Subtype.ext ?_).isEmbedding, ?_, fun z => ?_, ?_⟩
  · rw [← (hF z).1, ← (hF w).1, h]
  · rintro _ ⟨z, rfl⟩
    have h := (norm_spec (F z)).2
    have hd : 0 < depth (F z) :=
      (depth_spec _).1.lt_of_ne fun h => (hF z).2.2.ne (depth_eq_zero.1 h.symm)
    rw [(hF z).1, (hF z).2.1] at h
    have h2 : 0 ≤ 8 * depth (F z) * side (F z) := by linarith [hs z]
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  · rw [← norm_left_eq_one_iff, (hF z).1]
  · have h1 : ∀ z : ℂ, ‖z‖ = 1 → s z = -((1 : Circle) : ℂ) := fun z hz => by
      simp only [s, hz, Circle.coe_one]
      norm_num
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨AngleTorus.mk ⟨-(z : ℂ), mem_sphere_zero_iff_norm.2 (by rwa [norm_neg])⟩ 1, rfl, ?_⟩
      change point (-(-(z : ℂ))) (-((1 : Circle) : ℂ)) = point z (s z)
      rw [neg_neg, h1 z hz]
    · rintro ⟨q, hq, rfl⟩
      have hn : ‖-(q.1 : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
      refine ⟨⟨-(q.1 : ℂ), mem_closedBall_zero_iff.2 hn.le⟩, hn, ?_⟩
      change point (-(q.1 : ℂ)) (s (-(q.1 : ℂ))) = point (-(q.1 : ℂ)) (-(q.2 : ℂ))
      rw [h1 _ hn, show q.2 = 1 from hq]

/-- The circle of the torus with first angle zero bounds a disc in the lower piece. -/
theorem exists_disc_lower : ∃ F : Metric.closedBall (0 : ℂ) 1 → ClosedBall 3,
    Topology.IsEmbedding F ∧ range F ⊆ lower ∧
    (∀ z, (side (F z) = 0 ∨ ‖(F z).val‖ = 1) ↔ ‖(z : ℂ)‖ = 1) ∧
    F '' {z | ‖(z : ℂ)‖ = 1} = torusPoint '' {q | q.1 = 1} := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_disc_upper
  refine ⟨turn ∘ F, turn.isEmbedding.comp h1, ?_, fun z => ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    change side (turn (F z)) ≤ 0
    rw [(turn_spec _).2.1, neg_nonpos]
    exact h2 (mem_range_self z)
  · rw [← h3, Function.comp_apply, (turn_spec _).1, (turn_spec _).2.1, neg_eq_zero]
  · have ht : ∀ a b : ℂ, turn (point a b) = point b a := fun a b => by
      have hw : spacePoint b a = halfTurn (spacePoint a b) := by
        have e : 2 - b.re - a.re = 2 - a.re - b.re := by ring
        rw [spacePoint, spacePoint, e, add_comm b.im]
        ext i
        fin_cases i <;> simp [halfTurn, vec] <;> ring
      have hf : factor (halfTurn (spacePoint a b)) = factor (spacePoint a b) := by
        rw [factor, norm_halfTurn, factor]
      refine ClosedBall.ext ?_
      change halfTurn (factor (spacePoint a b) • spacePoint a b) =
        factor (spacePoint b a) • spacePoint b a
      rw [hw, hf]
      ext i
      fin_cases i <;> simp [halfTurn, vec]
    rw [image_comp, h4, ← image_comp]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨AngleTorus.mk q.2 q.1, hq, (ht _ _).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨AngleTorus.mk q.2 q.1, hq, ht _ _⟩

end BorderedFloer.CliffordBall
