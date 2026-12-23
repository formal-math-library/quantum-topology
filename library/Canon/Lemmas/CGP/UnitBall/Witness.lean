/-
The unit ball glued with the unit ball read backwards.
-/
import Canon.Lemmas.CGP.UnitBall.Circle
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.UnitBall.Halves
import Canon.Lemmas.CGP.UnitBall.ModelHalves

/-!
# The vector of the unit ball is not zero

At an odd level the unit ball and the unit ball read backwards glue along `Ŝ_0` to the 3-sphere
with the unknot through the two poles coloured by `V_0`: the first half of the gluing carries the
diameter onto the upper half of the circle, and the second onto the lower half.  The value
`η d(0)` of `Z` on the circle is not zero, so neither is the vector of the unit ball.

## Main results

* `CGP.UnitBall.exists_isGluing_coCobordism`: the gluing.
* `CGP.UnitBall.exists_isGluing_isValue_ne_zero`: a unit ball with a pairing whose value is not
  zero.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP.UnitBall

variable {r : ℕ} [NeZero r]

/-! ### The lower half -/

/-- The point of `ℝ⁴` over a point of space. -/
theorem ballVal_ballLift_eq (p : ℝ × ℝ × ℝ) :
    ballVal (ballLift p) = !₂[-(2 * p.1) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1),
      -(2 * p.2.1) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1),
      -(2 * p.2.2) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1),
      (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 - 1) / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 + 1)] := by
  rw [ballVal_ballLift, Knot.stereoInv_apply, norm_sq_neg_ofCoords3, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp

/-- The point over a point of the first axis lies on the circle. -/
theorem ballVal_ballLift_axis (y : ℝ) :
    ballVal (ballLift (y, 0, 0)) =
      !₂[-(2 * y) / (y ^ 2 + 1), 0, 0, (y ^ 2 - 1) / (y ^ 2 + 1)] := by
  rw [ballVal_ballLift_eq]
  ext i
  fin_cases i <;> simp

/-- The points of `ℝ⁴` over the points of space, as a differentiable function. -/
theorem differentiable_ballVal_ballLift : Differentiable ℝ (ballVal ∘ ballLift) :=
  (contMDiff_ballVal.comp contMDiff_ballLift).contDiff.differentiable (by simp)

/-- Over the first axis the direction of the axis goes to a positive multiple of the velocity of
the circle. -/
theorem fderiv_ballLift_axis (y : ℝ) :
    fderiv ℝ (ballVal ∘ ballLift) (y, 0, 0) (1, 0, 0) =
      (2 / (y ^ 2 + 1)) • circleVelocity (ballVal (ballLift (y, 0, 0))) := by
  have hl : HasDerivAt (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), 0, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y _)
  have h1 := (differentiable_ballVal_ballLift (y, 0, 0)).hasFDerivAt.comp_hasDerivAt y hl
  have hne : y ^ 2 + 1 ≠ 0 := by positivity
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).add_const 1
  have ha : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).fun_neg
  have hb : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).sub_const 1
  have h2 := hasDerivAt_vec4 (ha.fun_div hd hne) (hasDerivAt_const y (0 : ℝ))
    (hasDerivAt_const y (0 : ℝ)) (hb.fun_div hd hne)
  refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ballVal_ballLift_axis t))
  rw [ballVal_ballLift_axis, circleVelocity]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- Over the first axis the framing direction goes to a negative multiple of the second basis
vector. -/
theorem fderiv_ballLift_framing (y : ℝ) :
    fderiv ℝ (ballVal ∘ ballLift) (y, 0, 0) (0, 1, 0) =
      -((2 / (y ^ 2 + 1)) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4))) := by
  have hl : HasDerivAt (fun t : ℝ => ((y, t, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), 1, 0) 0 :=
    (hasDerivAt_const _ y).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ (0 : ℝ)))
  have h1 : HasDerivAt (fun t : ℝ => (ballVal ∘ ballLift) (y, t, 0))
      (fderiv ℝ (ballVal ∘ ballLift) (y, 0, 0) (0, 1, 0)) 0 :=
    (differentiable_ballVal_ballLift (y, 0, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl rfl
  have hne : y ^ 2 + (0 : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hd : HasDerivAt (fun t : ℝ => y ^ 2 + t ^ 2 + 1) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (y ^ 2)).add_const 1
  have ha : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).fun_neg
  have hb : HasDerivAt (fun t : ℝ => y ^ 2 + t ^ 2 - 1) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add (y ^ 2)).sub_const 1
  have h2 := hasDerivAt_vec4 ((hasDerivAt_const (0 : ℝ) (-(2 * y))).fun_div hd hne)
    (ha.fun_div hd hne) (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hb.fun_div hd hne)
  refine h1.unique ((h2.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  · ext i
    fin_cases i <;> simp
    field_simp
  · show ballVal (ballLift (y, t, 0)) = _
    rw [ballVal_ballLift_eq]
    ext i
    fin_cases i <;> simp

/-- The lift carries the diameter onto the lower half of the circle. -/
theorem image_ballLift_axis :
    (fun s => (ballVal ∘ ballLift) (2 * s - 1, 0, 0)) '' Ioo (0 : ℝ) 1 =
      circlePoints ∩ {v | v 3 < 0} := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [Function.comp_apply, ballVal_ballLift_axis]
    have hpos : (0 : ℝ) < (2 * s - 1) ^ 2 + 1 := by positivity
    refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      field_simp
      ring
    · show (!₂[_, _, _, ((2 * s - 1) ^ 2 - 1) / ((2 * s - 1) ^ 2 + 1)] :
        EuclideanSpace ℝ (Fin 4)) 3 < 0
      simp only [Matrix.cons_val]
      refine div_neg_of_neg_of_pos ?_ hpos
      nlinarith [hs.1, hs.2]
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    have h4' : v 3 < 0 := h4
    have hd : 0 < 1 - v 3 := by linarith
    set y := -(v 0) / (1 - v 3) with hy
    have hy2 : y ^ 2 = (1 + v 3) / (1 - v 3) := by
      rw [hy, div_pow]
      field_simp
      nlinarith [h3]
    have hy1 : y ^ 2 < 1 := by
      rw [hy2, div_lt_one hd]
      linarith
    have habs := abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 hy1)
    refine ⟨(y + 1) / 2, ⟨by linarith [habs.1], by linarith [habs.2]⟩, ?_⟩
    simp only [Function.comp_apply, mul_div_cancel₀ (y + 1) (two_ne_zero' ℝ),
      add_sub_cancel_right, ballVal_ballLift_axis]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hy2]
      rw [hy]
      field_simp
      ring
    · simp [h1]
    · simp [h2]
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, hy2]
      field_simp
      ring

/-! ### The upper half -/

/-- The radial twist is a multiple of the point, by a positive factor. -/
theorem exists_radialTwist_eq_smul {φ : ℝ → ℝ} (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (p : ℝ × ℝ × ℝ) : ∃ c > (0 : ℝ), radialTwist φ p = c • p := by
  unfold radialTwist
  split_ifs with h
  · exact ⟨1, one_pos, (one_smul ℝ p).symm⟩
  · refine ⟨_, div_pos ?_ (by linarith [not_le.1 h]), rfl⟩
    have h1 := (strictMono_of_deriv_pos hd) (show (1 : ℝ) -
      Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) < 1 by linarith [not_le.1 h])
    rw [hR 1 (by norm_num)] at h1
    linarith

/-- The radial twist at a point of the axis at the distance `x` from the centre on the positive
side. -/
theorem radialTwist_axis_of_pos {φ : ℝ → ℝ} (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {x : ℝ}
    (hx : 0 < x) : radialTwist φ (x, 0, 0) = (1 - φ (1 - x), 0, 0) := by
  have hn : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = x := by
    rw [show x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx.le]
  simp only [radialTwist, hn]
  split_ifs with h
  · rw [hR _ (by linarith), sub_sub_cancel]
  · simp [div_mul_cancel₀ _ hx.ne']

/-- The radial twist at a point of the axis on the negative side. -/
theorem radialTwist_axis_of_neg {φ : ℝ → ℝ} (hR : ∀ t, 1 / 16 ≤ t → φ t = t) {x : ℝ}
    (hx : x < 0) : radialTwist φ (x, 0, 0) = (-(1 - φ (1 + x)), 0, 0) := by
  have hn : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = -x := by
    rw [show x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (-x) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  simp only [radialTwist, hn, sub_neg_eq_add]
  split_ifs with h
  · rw [hR _ (by linarith)]
    simp
  · have hx' : -x ≠ 0 := by linarith
    refine Prod.ext ?_ (by simp)
    show (1 - φ (1 + x)) / -x * x = -(1 - φ (1 + x))
    rw [div_mul_eq_mul_div, div_eq_iff hx']
    ring

/-- The radial twist is smooth at every point. -/
theorem contDiffAt_radialTwist {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (p : ℝ × ℝ × ℝ) :
    ContDiffAt ℝ ∞ (radialTwist φ) p := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ =>
      Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
  by_cases h : Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) < 15 / 16
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
    exact radialTwist_of_le hR (le_of_lt hq)
  · have h2 : (1 / 2 : ℝ) < Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
      linarith [not_lt.1 h]
    have hn : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) p := by
      refine ContDiffAt.sqrt (by fun_prop) fun h0 => ?_
      rw [h0, Real.sqrt_zero] at h2
      norm_num at h2
    refine ((((contDiffAt_const (c := (1 : ℝ))).sub
      (hφ.contDiffAt.comp p ((contDiffAt_const (c := (1 : ℝ))).sub hn))).div hn
        (by linarith)).smul contDiffAt_id).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h2] with q hq
    exact if_neg (not_le.2 hq)

/-- On the axis the radial twist is an increasing function of the coordinate, and it keeps the
framing direction up to a positive factor. -/
theorem fderiv_radialTwist_axis {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (x : ℝ) :
    ∃ y : ℝ, radialTwist φ (x, 0, 0) = (y, 0, 0) ∧
      (∃ k > (0 : ℝ), fderiv ℝ (radialTwist φ) (x, 0, 0) (1, 0, 0) = k • ((1 : ℝ), 0, 0)) ∧
      ∃ k > (0 : ℝ), fderiv ℝ (radialTwist φ) (x, 0, 0) (0, 1, 0) =
        k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have hdiff := (contDiffAt_radialTwist hφ hR (x, 0, 0)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), 0, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x _)
  have hlx := hdiff.hasFDerivAt.comp_hasDerivAt x hl
  have hl' : HasDerivAt (fun t : ℝ => ((x, t, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), 1, 0) 0 :=
    (hasDerivAt_const _ x).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ (0 : ℝ)))
  have hly : HasDerivAt (fun t : ℝ => radialTwist φ (x, t, 0))
      (fderiv ℝ (radialTwist φ) (x, 0, 0) (0, 1, 0)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl' rfl
  have hφx : ∀ a : ℝ, HasDerivAt φ (deriv φ a) a := fun a =>
    (hφ.differentiable (by simp) a).hasDerivAt
  by_cases hsmall : |x| < 15 / 16
  · -- near the centre the twist is the identity
    have hev : radialTwist φ =ᶠ[𝓝 (x, 0, 0)] id := by
      have hc : Continuous fun q : ℝ × ℝ × ℝ =>
          Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) := by fun_prop
      have h : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) < 15 / 16 := by
        rwa [show x ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq_eq_abs]
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with q hq
      exact radialTwist_of_le hR (le_of_lt hq)
    refine ⟨x, hev.self_of_nhds, ⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;>
      rw [hev.fderiv_eq, fderiv_id, one_smul] <;> rfl
  · have hx0 : x ≠ 0 := fun h => hsmall (by rw [h]; norm_num)
    -- the factor of the twist near the point, along the framing direction
    have hK : HasDerivAt (fun t : ℝ => (1 - φ (1 - Real.sqrt (x ^ 2 + t ^ 2))) /
        Real.sqrt (x ^ 2 + t ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (x ^ 2)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2)) 0 0 := by
        simpa using h1.sqrt (by positivity)
      have h3 : HasDerivAt (fun t : ℝ => 1 - φ (1 - Real.sqrt (x ^ 2 + t ^ 2))) 0 0 := by
        simpa [Function.comp_def] using
          ((hφx _).comp (0 : ℝ) (h2.const_sub 1)).const_sub (1 : ℝ)
      have hne : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.2 (by positivity)).ne'
      simpa using h3.fun_div h2 hne
    have hk : 0 < (1 - φ (1 - |x|)) / |x| := by
      refine div_pos ?_ (abs_pos.2 hx0)
      have h1 := (strictMono_of_deriv_pos hd)
        (show (1 : ℝ) - |x| < 1 by linarith [abs_pos.2 hx0])
      rw [hR 1 (by norm_num)] at h1
      linarith
    have hframe : fderiv ℝ (radialTwist φ) (x, 0, 0) (0, 1, 0) =
        ((1 - φ (1 - |x|)) / |x|) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
      have h := hK.smul hl'
      have hev : (fun t : ℝ => radialTwist φ (x, t, 0)) =ᶠ[𝓝 0] fun t : ℝ =>
          ((1 - φ (1 - Real.sqrt (x ^ 2 + t ^ 2))) / Real.sqrt (x ^ 2 + t ^ 2)) •
            ((x, t, 0) : ℝ × ℝ × ℝ) := by
        refine Filter.Eventually.of_forall fun t => ?_
        have hn : Real.sqrt (x ^ 2 + t ^ 2 + (0 : ℝ) ^ 2) = Real.sqrt (x ^ 2 + t ^ 2) := by
          norm_num
        have hge : (1 / 2 : ℝ) < Real.sqrt (x ^ 2 + t ^ 2) := by
          have h1 : |x| ≤ Real.sqrt (x ^ 2 + t ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith)
          linarith [not_lt.1 hsmall]
        simp only [radialTwist, hn]
        exact if_neg (not_le.2 hge)
      refine (hly.unique (h.congr_of_eventuallyEq hev)).trans ?_
      simp [Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · refine ⟨_, radialTwist_axis_of_neg hR hneg, ⟨deriv φ (1 + x), hd _, ?_⟩, _, hk, hframe⟩
      have h : HasDerivAt (fun t : ℝ => ((-(1 - φ (1 + t)), 0, 0) : ℝ × ℝ × ℝ))
          ((deriv φ (1 + x), 0, 0) : ℝ × ℝ × ℝ) x := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const x _)
        simpa [Function.comp_def] using
          (((hφx _).comp x ((hasDerivAt_id x).const_add 1)).const_sub (1 : ℝ)).fun_neg
      refine (hlx.unique (h.congr_of_eventuallyEq ?_)).trans (by simp)
      filter_upwards [Iio_mem_nhds hneg] with t ht using radialTwist_axis_of_neg hR ht
    · refine ⟨_, radialTwist_axis_of_pos hR hpos, ⟨deriv φ (1 - x), hd _, ?_⟩, _, hk, hframe⟩
      have h : HasDerivAt (fun t : ℝ => ((1 - φ (1 - t), 0, 0) : ℝ × ℝ × ℝ))
          ((deriv φ (1 - x), 0, 0) : ℝ × ℝ × ℝ) x := by
        refine HasDerivAt.prodMk ?_ (hasDerivAt_const x _)
        simpa [Function.comp_def] using
          ((hφx _).comp x ((hasDerivAt_id x).const_sub 1)).const_sub (1 : ℝ)
      refine (hlx.unique (h.congr_of_eventuallyEq ?_)).trans (by simp)
      filter_upwards [Ioi_mem_nhds hpos] with t ht using radialTwist_axis_of_pos hR ht

/-- The reflected and twisted lift of space, in `ℝ⁴`. -/
theorem ballVal_flipLift (φ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    ballVal (ballFlip (ballLift (radialTwist φ p))) =
      poleReflection (ballVal (ballLift (radialTwist φ p))) :=
  ballVal_ballFlip _

/-- The reflection in the equator reverses the velocity of the circle. -/
theorem poleReflection_circleVelocity (v : EuclideanSpace ℝ (Fin 4)) :
    poleReflection (circleVelocity v) = -circleVelocity (poleReflection v) := by
  rw [poleReflection_apply (circleVelocity v)]
  ext i
  fin_cases i <;>
    simp [circleVelocity, poleReflection_apply_three,
      poleReflection_apply_of_ne _ (show (0 : Fin 4) ≠ 3 by decide)]
  ring

/-- The reflection in the equator fixes the second basis vector. -/
theorem poleReflection_single_one :
    poleReflection (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) =
      EuclideanSpace.single 1 1 := by
  rw [poleReflection_apply]
  ext i
  fin_cases i <;> simp

/-- The reflected and twisted lift is smooth. -/
theorem contMDiff_flipLift {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun p => ballFlip (ballLift (radialTwist φ p))) :=
  ballFlip.contMDiff.comp (contMDiff_ballLift.comp
    (contMDiff_iff_contDiff.2 (contDiff_iff_contDiffAt.2 (contDiffAt_radialTwist hφ hR))))

/-- The differential of the reflected and twisted lift over the axis. -/
theorem fderiv_flipLift {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hR : ∀ t, 1 / 16 ≤ t → φ t = t)
    (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (ballVal ∘ fun p => ballFlip (ballLift (radialTwist φ p))) p v =
      poleReflection (fderiv ℝ (ballVal ∘ ballLift) (radialTwist φ p)
        (fderiv ℝ (radialTwist φ) p v)) := by
  have h : (ballVal ∘ fun p => ballFlip (ballLift (radialTwist φ p))) =
      (poleReflection.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] _) ∘
        ((ballVal ∘ ballLift) ∘ radialTwist φ) := funext fun q => ballVal_flipLift φ q
  have h1 := (contDiffAt_radialTwist hφ hR p).differentiableAt (by simp)
  have h2 := ((differentiable_ballVal_ballLift (radialTwist φ p)).hasFDerivAt.comp p
    h1.hasFDerivAt)
  rw [h, ((ContinuousLinearMap.hasFDerivAt _).comp p h2).fderiv]
  rfl

/-- The reflected and twisted lift carries the diameter onto the upper half of the circle. -/
theorem image_flipLift_axis {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0) :
    (fun s => (ballVal ∘ fun p => ballFlip (ballLift (radialTwist φ p))) (1 - 2 * s, 0, 0)) ''
      Ioo (0 : ℝ) 1 = circlePoints ∩ {v | 0 < v 3} := by
  set h : ℝ → ℝ := fun x => (radialTwist φ (x, 0, 0)).1 with hh
  have hax : ∀ x, radialTwist φ (x, 0, 0) = (h x, 0, 0) := fun x => by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [hh, radialTwist_axis_of_neg hR hx]
    · rw [hh]
      simp [radialTwist]
    · simp [hh, radialTwist_axis_of_pos hR hx]
  have hmono := strictMono_of_deriv_pos hd
  have hbound : ∀ x ∈ Ioo (-1 : ℝ) 1, h x ∈ Ioo (-1 : ℝ) 1 := fun x hx => by
    have h1 := hR 1 (by norm_num)
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · simp only [hh, radialTwist_axis_of_neg hR hx0, mem_Ioo]
      have a := hmono (show (0 : ℝ) < 1 + x by linarith [hx.1])
      have b := hmono (show 1 + x < 1 by linarith)
      constructor <;> linarith
    · simp [hh, radialTwist]
    · simp only [hh, radialTwist_axis_of_pos hR hx0, mem_Ioo]
      have a := hmono (show (0 : ℝ) < 1 - x by linarith [hx.2])
      have b := hmono (show 1 - x < 1 by linarith)
      constructor <;> linarith
  have hcont : Continuous h := continuous_fst.comp
    ((contDiff_iff_contDiffAt.2 (contDiffAt_radialTwist hφ hR)).continuous.comp (by fun_prop))
  have hend : h (-1) = -1 ∧ h 1 = 1 := by
    simp [hh, radialTwist_axis_of_neg hR (show (-1 : ℝ) < 0 by norm_num),
      radialTwist_axis_of_pos hR one_pos, h0]
  have hlow := image_ballLift_axis
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hy := hbound (1 - 2 * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hv : (ballVal ∘ ballLift) (h (1 - 2 * s), 0, 0) ∈ circlePoints ∩ {v | v 3 < 0} := by
      rw [← hlow]
      refine ⟨(h (1 - 2 * s) + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      simp [mul_div_cancel₀]
    obtain ⟨⟨e1, e2, e3⟩, e4⟩ := hv
    simp only [Function.comp_apply, hax, ballVal_ballFlip]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [poleReflection_apply_of_ne _ (by decide)]
      exact e1
    · rw [poleReflection_apply_of_ne _ (by decide)]
      exact e2
    · rw [poleReflection_apply_of_ne _ (by decide), poleReflection_apply_three, neg_sq]
      exact e3
    · show 0 < poleReflection _ 3
      rw [poleReflection_apply_three]
      exact neg_pos.2 e4
  · rintro ⟨⟨e1, e2, e3⟩, e4⟩
    have hv : poleReflection v ∈ circlePoints ∩ {v | v 3 < 0} := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rwa [poleReflection_apply_of_ne _ (by decide)]
      · rwa [poleReflection_apply_of_ne _ (by decide)]
      · rw [poleReflection_apply_of_ne _ (by decide), poleReflection_apply_three, neg_sq]
        exact e3
      · show poleReflection v 3 < 0
        rw [poleReflection_apply_three]
        exact neg_lt_zero.2 e4
    rw [← hlow] at hv
    obtain ⟨s, hs, hs'⟩ := hv
    obtain ⟨x, hx, hhx⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
      hcont.continuousOn (show 2 * s - 1 ∈ Ioo (h (-1)) (h 1) by
        rw [hend.1, hend.2]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    refine ⟨(1 - x) / 2, ⟨by linarith [hx.2], by linarith [hx.1]⟩, ?_⟩
    simp only [Function.comp_apply, mul_div_cancel₀ (1 - x) (two_ne_zero' ℝ), sub_sub_cancel,
      hax, hhx, ballVal_ballFlip]
    rw [show ballVal (ballLift (2 * s - 1, 0, 0)) = poleReflection v from hs',
      poleReflection_poleReflection]

/-! ### Figures in the gluing -/

omit [NeZero r] in
/-- The image in `ℝ⁴` of a figure of a manifold carried into the 3-sphere through space. -/
theorem image_sphereLift_map {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {ι : X → ℝ × ℝ × ℝ}
    (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (F : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier)
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ F) (T : ManifoldFigure r X) :
    sphereLift '' (T.map (F ∘ ι)).1 = spaceMap (ballVal ∘ F) ''
      ((fun z => (ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1, z.2.2.2)) '' T.1) := by
  rw [ManifoldFigure.map, image_image, image_image]
  refine image_congr fun z _ => ?_
  have h1 := mfderiv_comp z.1 (g := ballVal) (f := F ∘ ι)
    (contMDiff_ballVal.mdifferentiableAt (by simp))
    ((hF.comp hι).mdifferentiableAt (by simp))
  have h2 : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((ballVal ∘ F) ∘ ι) z.1 = _ :=
    mfderiv_comp z.1 (g := ballVal ∘ F) (f := ι)
      ((contMDiff_ballVal.comp hF).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  have h : ∀ v, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ballVal (F (ι z.1))
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (F ∘ ι) z.1 v) =
        fderiv ℝ (ballVal ∘ F) (ι z.1) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 v) :=
    fun v => (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
  exact Prod.ext rfl (Prod.ext (h _) (Prod.ext (h _) rfl))

omit [NeZero r] in
/-- The image in space of a decorated point of the arc upside down is a point of the straight
ribbon. -/
theorem Model.image_coArc_point (B : Model) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ)
    (V : WeightModuleB r) :
    (B.ι (B.chart (flipHeight (coArc s))),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (flipHeight (coArc s)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.chart ∘ flipHeight) (coArc s)
          (a • deriv coArc s)),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (flipHeight (coArc s)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.chart ∘ flipHeight) (coArc s)
          (b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv coArc s)), V) =
      (((2 * s - 1, 0, 0) : ℝ × ℝ × ℝ), a • ((2, 0, 0) : ℝ × ℝ × ℝ),
        (b * ballScale (2 * s - 1)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
          c • ((2, 0, 0) : ℝ × ℝ × ℝ), V) := by
  have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmem : flipHeight (coArc s) ∈ tubeNhd := flipHeight_coArc_mem_tubeNhd hs
  have e : flipHeight (coArc s) = arc (1 - s) := flipHeight_flipHeight (arc (1 - s))
  have hT : ∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.chart ∘ flipHeight) (coArc s) w =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.chart (flipHeight (coArc s))
        (fderiv ℝ flipHeight (coArc s) w) := fun w => by
    have h := mfderiv_comp (coArc s) (g := B.chart) (f := flipHeight)
      ((B.contMDiffOn_chart.contMDiffAt (isOpen_tubeNhd.mem_nhds hmem)).mdifferentiableAt
        (by simp)) (contDiff_flipHeight.contMDiff.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h w
  have hd : fderiv ℝ flipHeight (coArc s) (deriv coArc s) = (-1 : ℝ) • deriv arc (1 - s) := by
    rw [fderiv_flipHeight, deriv_coArc]
    simp
    rfl
  have hf : fderiv ℝ flipHeight (coArc s) (0, -1, 0) = ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
    rw [fderiv_flipHeight]
    simp
  have h21 : (1 : ℝ) - 2 * (1 - s) = 2 * s - 1 := by ring
  have hneg : (-1 : ℝ) • (((-2 : ℝ), 0, 0) : ℝ × ℝ × ℝ) = ((2 : ℝ), 0, 0) := by simp
  have hι : ∀ w : ℝ × ℝ × ℝ,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (flipHeight (coArc s)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.chart ∘ flipHeight) (coArc s) w) =
      fderiv ℝ tubeChart (arc (1 - s)) (fderiv ℝ flipHeight (coArc s) w) := fun w =>
    ((congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι (B.chart (flipHeight (coArc s))))
      (hT w)).trans (B.mfderiv_ι_chart hmem _)).trans (by rw [e])
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact (B.ι_chart hmem).trans (by rw [e, tubeChart_arc hs', h21])
  · refine (hι _).trans ?_
    rw [map_smul, hd, map_smul, map_smul, fderiv_tubeChart_deriv_arc hs', hneg]
  · refine (hι _).trans ?_
    rw [map_add, map_smul, map_smul, hd, hf, map_add, map_smul, map_smul, map_smul,
      fderiv_tubeChart_deriv_arc hs', fderiv_tubeChart_framing hs', hneg, h21, smul_smul]

/-- The image in space of the figure of the unit ball read backwards: the straight ribbon on the
diameter, run from `(-1, 0, 0)` to `(1, 0, 0)`. -/
theorem Model.image_figure_coGraph (B : Model) :
    (fun z => (B.ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι z.1 z.2.2.1, z.2.2.2)) ''
      (B.coGraph r).figure.1 =
      {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = (((2 * s - 1, 0, 0) : ℝ × ℝ × ℝ), a • ((2, 0, 0) : ℝ × ℝ × ℝ),
          b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • ((2, 0, 0) : ℝ × ℝ × ℝ),
          typicalModule r 0)} ∧ (B.coGraph r).figure.2 = ∅ := by
  have hne : (flipHeight ⁻¹' tubeNhd).Nonempty :=
    ⟨coArc (1 / 2), flipHeight_coArc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
  have hfig : (B.coGraph r).figure = ManifoldFigure.ofChart (B.chart ∘ flipHeight)
      ({z ∈ (coDiagram r).figure.1 | z.1 ∈ openCube}, (coDiagram r).figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.coGraph r).chart h')
      ({z ∈ (coDiagram r).figure.1 | z.1 ∈ openCube}, (coDiagram r).figure.2)) hne
  have hco : (coDiagram r).figure.2 = ∅ := by
    ext w
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0
  have hpos : ∀ x : ℝ, 0 < ballScale x := fun x =>
    lt_of_lt_of_le (by norm_num) (one_eighth_le_ballScale _)
  have ho : ∀ a : ℝ, a * outward true = a := fun a => by simp [outward]
  rw [hfig]
  refine ⟨?_, by rw [hco]; exact image_empty _⟩
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hz⟩, rfl⟩, rfl⟩
    have hz' : coArc s ∈ openCube := hz
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩
      · rintro rfl
        rw [coArc_zero] at hz'
        exact lt_irrefl _ hz'.2.1
      · rintro rfl
        rw [coArc_one] at hz'
        exact lt_irrefl _ hz'.2.1
    refine ⟨s, hs', a * outward true, by rw [ho]; exact ha, b * ballScale (2 * s - 1),
      mul_pos hb (hpos _), c, ?_⟩
    exact B.image_coArc_point hs' (a * outward true) b c _
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    have h := B.image_coArc_point hs (a * outward true) (b / ballScale (2 * s - 1)) c
      (typicalModule r 0)
    rw [div_mul_cancel₀ b (hpos _).ne', ho] at h
    refine ⟨_, ⟨(coArc s, (a * outward true) • deriv coArc s,
      (b / ballScale (2 * s - 1)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv coArc s,
      typicalModule r 0), ⟨⟨(0 : Fin 1), s, ⟨hs.1.le, hs.2.le⟩, a, ha, _, div_pos hb (hpos _),
        c, rfl⟩, coArc_mem_openCube hs⟩, rfl⟩, ?_⟩
    rw [ho]
    exact h

/-- The unit ball, reflected and twisted into the 3-sphere, carries its figure onto the upper
half of the band. -/
theorem Model.image_figure_graph_flipLift {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (hR : ∀ t, 1 / 16 ≤ t → φ t = t) (h0 : φ 0 = 0) (B : Model)
    {j : B.W.carrier → (BordismB.sphere 2).carrier}
    (hj : j = (fun p => ballFlip (ballLift (radialTwist φ p))) ∘ B.ι) :
    sphereLift '' ((B.graph r).figure.map j).1 = circleBand r {v | 0 < v 3} := by
  subst hj
  let F₁ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier :=
    fun p => ballFlip (ballLift (radialTwist φ p))
  refine (image_sphereLift_map B.isSpaceModel.1 F₁ (contMDiff_flipLift hφ hR) _).trans ?_
  have h := congrArg Prod.fst (B.image_figure_graph (r := r))
  simp only [deriv_diameter] at h
  refine (congrArg (fun S => spaceMap (ballVal ∘ F₁) '' S) h).trans ?_
  refine image_ribbon (ballVal ∘ F₁) _ _ _ (fun _ => ((-2, 0, 0) : ℝ × ℝ × ℝ)) _
    (image_flipLift_axis hφ hd hR h0) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨y, hy, ⟨k, hk, hk'⟩, -⟩ := fderiv_radialTwist_axis hφ hd hR (1 - 2 * s)
    refine ⟨2 * k * (2 / (y ^ 2 + 1)), by positivity, ?_⟩
    have hw : ((-2, 0, 0) : ℝ × ℝ × ℝ) = (-2 : ℝ) • ((1 : ℝ), 0, 0) := by simp
    simp only [fderiv_flipLift hφ hR, hw, map_smul, hk', hy, fderiv_ballLift_axis,
      poleReflection_circleVelocity, Function.comp_apply, F₁, smul_neg,
      smul_smul]
    rw [← neg_smul]
    congr 1
    ring
  · obtain ⟨y, hy, -, k, hk, hk'⟩ := fderiv_radialTwist_axis hφ hd hR (1 - 2 * s)
    refine ⟨k * (2 / (y ^ 2 + 1)), by positivity, 0, ?_⟩
    have hn : ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    simp only [F₁, fderiv_flipLift hφ hR, hn, map_smul, hk', hy, fderiv_ballLift_framing,
      map_neg, poleReflection_single_one, smul_neg, smul_smul, zero_smul, add_zero]
    rw [← neg_smul]
    congr 1
    ring

/-- The unit ball read backwards, lifted into the 3-sphere, carries its figure onto the lower
half of the band. -/
theorem Model.image_figure_coGraph_lift (B : Model)
    {j : B.W.reverse.carrier → (BordismB.sphere 2).carrier} (hj : j = ballLift ∘ B.ι) :
    sphereLift '' ((B.coGraph r).figure.map j).1 = circleBand r {v | v 3 < 0} := by
  subst hj
  refine (image_sphereLift_map B.isSpaceModel.1 ballLift contMDiff_ballLift _).trans ?_
  refine (congrArg (fun S => spaceMap (ballVal ∘ ballLift) '' S)
    (B.image_figure_coGraph (r := r)).1).trans ?_
  refine image_ribbon (ballVal ∘ ballLift) _ _ _ (fun _ => ((2, 0, 0) : ℝ × ℝ × ℝ)) _
    image_ballLift_axis (fun s _ => ?_) fun s _ => ?_
  · refine ⟨2 * (2 / ((2 * s - 1) ^ 2 + 1)), by positivity, ?_⟩
    have hw : ((2, 0, 0) : ℝ × ℝ × ℝ) = (2 : ℝ) • ((1 : ℝ), 0, 0) := by simp
    simp only [hw, map_smul, fderiv_ballLift_axis, Function.comp_apply, smul_smul]
  · refine ⟨2 / ((2 * s - 1) ^ 2 + 1), by positivity, 0, ?_⟩
    have hn : ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by simp
    simp only [hn, neg_smul, one_smul, map_neg, fderiv_ballLift_framing, neg_neg, zero_smul,
      add_zero]

/-- The two figures carried into another manifold have no coupons. -/
theorem Model.image_figure_snd (B : Model) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : B.W.carrier → Y)
    (j' : B.W.reverse.carrier → Y) :
    ((B.graph r).figure.map j).2 = ∅ ∧ ((B.coGraph r).figure.map j').2 = ∅ := by
  have h : (B.graph r).figure.2 = ∅ :=
    image_eq_empty.1 (congrArg Prod.snd (B.image_figure_graph (r := r)))
  simp [ManifoldFigure.map, h, (B.image_figure_coGraph (r := r)).2]

/-! ### The gluing -/

/-- The points of the drawn circle are those of the circle. -/
theorem mem_support_circleDrawing_iff (x : (BordismB.sphere 2).carrier) :
    x ∈ (CobordismGraph.ofDrawing (E := DecoratedSurface.empty r) (E' := DecoratedSurface.empty r)
      (BordismB.sphere 2) (circleDrawing r)).support ↔ ballVal x 1 = 0 ∧ ballVal x 2 = 0 := by
  refine (Set.ext_iff.1 ((CobordismGraph.support_ofDrawing (E := DecoratedSurface.empty r)
    (E' := DecoratedSurface.empty r) (BordismB.sphere 2) (circleDrawing r)).trans
      (circleDrawing r).support_graph) x).trans ?_
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ range roundStrand := by
      rw [← Diagram.roundAnnulus_support (typicalModule r 0) true]
      exact hp
    obtain ⟨s, rfl⟩ := hp'
    rw [ballVal_circleDrawing_roundStrand]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have hv : ballVal x ∈ circlePoints ∩ univ := by
      refine ⟨⟨h1, h2, ?_⟩, mem_univ _⟩
      have h := Knot.norm_sq_eq_sum_four (ballVal x)
      rw [norm_ballVal, h1, h2] at h
      linarith
    rw [← image_roundStrand_eq (r := r)] at hv
    obtain ⟨s, -, hs⟩ := hv
    refine ⟨roundStrand s, ?_, ballVal_injective hs⟩
    show roundStrand s ∈ (Diagram.roundAnnulus (typicalModule r 0) true).support
    rw [Diagram.roundAnnulus_support]
    exact mem_range_self s

/-- **The unit ball and the unit ball read backwards.**  At an odd level they glue along `Ŝ_0`
to the 3-sphere with the circle. -/
theorem exists_isGluing_coCobordism (hr : Odd r) :
    ∃ B : Model, (B.cobordism r 0).IsGluing (B.coCobordism r hr 0) (circleCobordism r hr) := by
  obtain ⟨B, φ, j₁, j₂, hφ, hd, hR, h0, hglue, hj₁, hj₂, hseam⟩ := exists_model_halves
  refine ⟨B, ?_⟩
  -- the points of the two graphs
  have hsupp₁ : ∀ w : B.W.carrier, j₁ w ∈ (circleCobordism r hr).graph.support ↔
      w ∈ (B.cobordism r 0).graph.support := fun w => by
    refine (mem_support_circleDrawing_iff _).trans (Iff.trans ?_ (B.mem_support_graph_iff w).symm)
    obtain ⟨c, hc, he⟩ := exists_radialTwist_eq_smul hd hR (B.ι w)
    rw [hj₁, Function.comp_apply, ballVal_ballFlip, poleReflection_apply_of_ne _ (by decide),
      poleReflection_apply_of_ne _ (by decide), he, ballVal_ballLift_eq]
    show _ ↔ (B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0
    have hn : 0 < (c * (B.ι w).1) ^ 2 + (c * (B.ι w).2.1) ^ 2 +
        (c * (B.ι w).2.2) ^ 2 + 1 := by positivity
    simp [hc.ne', hn.ne']
  have hsupp₂ : ∀ w : B.W.carrier, j₂ w ∈ (circleCobordism r hr).graph.support ↔
      w ∈ (B.coCobordism r hr 0).graph.support := fun w => by
    show j₂ w ∈ (circleCobordism r hr).graph.support ↔ w ∈ (B.coGraph r).support
    rw [B.support_coGraph]
    refine (mem_support_circleDrawing_iff _).trans (Iff.trans ?_ (B.mem_support_graph_iff w).symm)
    rw [hj₂, Function.comp_apply, ballVal_ballLift_eq]
    show _ ↔ (B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0
    have hn : 0 < (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 + 1 := by
      positivity
    simp [hn.ne']
  have hends : ∀ y, j₁ (B.W.outEnd y) = j₂ (B.W.reverse.inEnd y) := fun y =>
    (hglue.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  -- the figures
  have hne : (circleDrawing r).nhd.Nonempty :=
    ⟨_, (circleDrawing r).support_subset_nhd (Or.inl (mem_iUnion.2
      ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩))⟩
  have hX : (circleCobordism r hr).graph.figure =
      ManifoldFigure.ofChart (circleDrawing r).chart (circleDrawing r).diagram.figure :=
    CobordismGraph.figure_ofDrawing _ _ hne
  have hB := B.image_figure_graph_flipLift (r := r) hφ hd hR h0 hj₁
  have hN := B.image_figure_coGraph_lift (r := r) hj₂
  have h₂ := B.image_figure_snd (r := r) j₁ j₂
  have hzero : (B.cobordism r 0).cohomologyClass = 0 := B.cohomologyClass_eq_zero hr
  have : Subsingleton (singularCohomologyB ℝ (sphere r 0).surface.carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  obtain ⟨β, hβ', -⟩ := (sphere r 0).isLagrangian
  refine ⟨j₁, j₂, hglue, ?_, ?_, ?_, ⟨0, ?_, ?_, ?_⟩, β, hβ', ?_⟩
  · ext x
    constructor
    · intro hx
      rcases (hglue.range_union.symm ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [Or.inl ⟨w, (hsupp₁ w).1 hx, rfl⟩, Or.inr ⟨w, (hsupp₂ w).1 hx, rfl⟩]
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [(hsupp₁ w).2 hw, (hsupp₂ w).2 hw]
  · refine injective_sphereLift.image_injective ?_
    refine Eq.trans ?_ ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) hB hN)).symm
    show sphereLift '' {z ∈ (circleCobordism r hr).graph.figure.1 |
      z.1 ∉ range (j₁ ∘ B.W.outEnd)} = _
    rw [hX, ← circleBand_union]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      have h : sphereLift z ∈ circleBand r univ := by
        rw [← image_circleDrawing]
        exact mem_image_of_mem _ hz
      obtain ⟨v, ⟨hv, -⟩, a, ha', b, hb, c, he⟩ := h
      have hv3 : v 3 ≠ 0 := fun h3 => hz' ((hseam _).2 (by
        rw [show ballVal z.1 = v from congrArg Prod.fst he]
        exact h3))
      refine ⟨v, ⟨hv, ?_⟩, a, ha', b, hb, c, he⟩
      rcases lt_or_gt_of_ne hv3 with h | h
      exacts [Or.inr h, Or.inl h]
    · rintro ⟨v, ⟨hv, hv'⟩, a, ha', b, hb, c, rfl⟩
      have h : (v, a • circleVelocity v,
          b • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 4)) + c • circleVelocity v,
          typicalModule r 0) ∈ circleBand r univ := ⟨v, ⟨hv, mem_univ _⟩, a, ha', b, hb, c, rfl⟩
      rw [← image_circleDrawing] at h
      obtain ⟨z, hz, he⟩ := h
      refine ⟨z, ⟨hz, fun hz' => ?_⟩, he⟩
      have h3 := (hseam _).1 hz'
      rw [show ballVal z.1 = v from congrArg Prod.fst he] at h3
      rcases hv' with h | h
      · exact h.ne' h3
      · exact h.ne h3
  · refine Eq.trans ?_ ((congrArg₂ (· ∪ ·) h₂.1 h₂.2).trans (union_empty ∅)).symm
    rw [hX]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨z, ⟨c, -⟩, -⟩
    exact c.elim0
  · refine ⟨⟨fun x => ⟨j₁ x.1, fun hx => x.2 ((hsupp₁ x.1).1 hx)⟩,
      (hglue.continuous_left.comp continuous_subtype_val).subtype_mk _⟩, fun x hx => ?_, fun _ => rfl, ?_⟩
    · rcases hx with ⟨e, -, -⟩ | ⟨y, hy, he⟩
      · exact isEmptyElim e
      · exact Or.inr ⟨y, hy, congrArg j₁ he⟩
    · rw [map_zero, hzero]
  · refine ⟨⟨fun x => ⟨j₂ x.1, fun hx => x.2 ((hsupp₂ x.1).1 hx)⟩,
      (hglue.continuous_right.comp continuous_subtype_val).subtype_mk _⟩, fun x hx => ?_, fun _ => rfl,
      map_zero _⟩
    rcases hx with ⟨e, he', he⟩ | ⟨e, -, -⟩
    · exact Or.inr ⟨e, he', (hends e).trans (congrArg j₂ he)⟩
    · exact isEmptyElim e
  · exact ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, map_zero _⟩
  · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    show (0 : ℤ) = 0 + 0 - 0
    omega

omit [NeZero r] in
/-- The scalar `η` is not zero. -/
theorem eta_ne_zero_of_two_le (hr2 : 2 ≤ r) : eta r ≠ 0 := by
  have h : (0 : ℝ) < if Even r then (r : ℝ) / 2 else r := by
    have : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
    split_ifs <;> linarith
  refine one_div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) ?_)
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne'

/-- **The vector of the unit ball is not zero, as a witness.**  At an odd level `r ≥ 2` a unit
ball has a pairing with a decorated cobordism to the empty surface on which a value of `Z` is
not zero. -/
theorem exists_isGluing_isValue_ne_zero (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (B : Model) (N : DecoratedCobordism (sphere r 0) (DecoratedSurface.empty r))
      (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (v : ℂ),
      (B.cobordism r 0).IsGluing N X ∧ X.IsValue v ∧ v ≠ 0 := by
  obtain ⟨B, hB⟩ := exists_isGluing_coCobordism hr
  exact ⟨B, _, _, _, hB, isValue_circleCobordism hr hr2,
    mul_ne_zero (eta_ne_zero_of_two_le hr2) (ModifiedDim.ne_zero (by omega) (Or.inr ⟨0, by simp⟩))⟩

end CGP.UnitBall
