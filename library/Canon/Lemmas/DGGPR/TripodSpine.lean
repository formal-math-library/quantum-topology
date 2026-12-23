/-
A spine of the ball with a trivalent vertex.
-/
import Canon.Lemmas.DGGPR.BallSpine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The tripod in the ball

The unit ball with a coupon at the centre and three ribbons from it to three marked points of the
sphere, as a decorated cobordism out of the empty surface.  The cube is carried into the ball by
one map, radial near the top face, so that the complement of the graph is the product of the
sphere without the three points and `[0, 1)`.

## Main definitions and results

* `DGGPR.Tripod.space`: the map of the cube into the ball.
* `DGGPR.ballTripod`: the cobordism.
* `DGGPR.exists_homeomorph_compl_ballTripod`: the product structure.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP CGP.UnitBall Filter

noncomputable section

universe v u

namespace DGGPR.Tripod

/-! ### The profile -/

/-- The radius of the horizontal slices: positive on the lower part of the cube and the height
itself near the top. -/
def profile (t : ℝ) : ℝ :=
  t + expNegInvGlue (1 / 2 - t) / 4

/-- The profile is smooth. -/
theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  contDiff_id.add ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const 4)

/-- From `1/2` on the profile is the height. -/
theorem profile_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : profile t = t := by
  rw [profile, expNegInvGlue.zero_of_nonpos (by linarith : 1 / 2 - t ≤ 0), zero_div, add_zero]

/-- The gluing function is at most `1`. -/
theorem glue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · simp only [expNegInvGlue, if_neg hx.not_ge]
    exact Real.exp_le_one_iff.2 (by linarith [inv_pos.2 hx])

/-- The slope of the profile. -/
def slope (t : ℝ) : ℝ :=
  1 - ((1 / 2 - t)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - t)) / 4

/-- The slope is the derivative of the profile. -/
theorem hasDerivAt_profile (t : ℝ) : HasDerivAt profile (slope t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 2 - t)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  refine ((hasDerivAt_id t).add ((h.comp t ((hasDerivAt_id t).const_sub (1 / 2))).div_const
    4)).congr_deriv ?_
  simp [slope]
  ring

/-- The slope is between `0` and `1`. -/
theorem slope_mem (t : ℝ) : slope t ∈ Icc (0 : ℝ) 1 := by
  have h0 := expNegInvGlue.nonneg (1 / 2 - t)
  have h1 : (1 / 2 - t)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - t) ≤ 1 := by
    rcases le_or_gt (1 / 2 - t) 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero]
      exact zero_le_one
    · simp only [expNegInvGlue, if_neg hx.not_ge, Real.exp_neg]
      rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      have hy : 0 ≤ (1 / 2 - t)⁻¹ := (inv_pos.2 hx).le
      generalize (1 / 2 - t)⁻¹ = y at hy ⊢
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y / 2 by linarith)
      have h3 : y ≤ Real.exp (y / 2) := by nlinarith [sq_nonneg (y - 2)]
      calc y ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ hy h3 2
        _ = Real.exp y := by rw [sq, ← Real.exp_add]; ring_nf
  constructor <;>
    nlinarith [mul_nonneg (sq_nonneg (1 / 2 - t)⁻¹) h0, show slope t =
      1 - ((1 / 2 - t)⁻¹ ^ 2 * expNegInvGlue (1 / 2 - t)) / 4 from rfl]

/-- The profile increases. -/
theorem monotone_profile : Monotone profile :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_profile fun t => (slope_mem t).1

/-- The profile increases no faster than the height. -/
theorem profile_sub_le {s t : ℝ} (h : s ≤ t) : profile t - profile s ≤ t - s := by
  have := expNegInvGlue.monotone (show 1 / 2 - t ≤ 1 / 2 - s by linarith)
  simp only [profile]
  linarith

/-- The profile is star-shaped: shrinking the height shrinks it at most as much. -/
theorem mul_profile_le {μ t : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    μ * profile t ≤ profile (μ * t) := by
  have h1 := expNegInvGlue.monotone (show 1 / 2 - t ≤ 1 / 2 - μ * t by nlinarith [hμ.2])
  have h2 := expNegInvGlue.nonneg (1 / 2 - t)
  simp only [profile]
  nlinarith [mul_le_mul_of_nonneg_right hμ.2 h2]

/-- Below the top face the profile is less than `1`. -/
theorem profile_lt_one {t : ℝ} (ht : t < 1) : profile t < 1 := by
  rcases le_or_gt (1 / 2) t with h | h
  · rwa [profile_of_ge h]
  · have := glue_le_one (1 / 2 - t)
    simp only [profile]
    linarith

/-- Down to `-1/64` the profile is positive and above the distance to the middle. -/
theorem profile_pos {t : ℝ} (ht : -1 / 64 < t) : 0 < profile t ∧ (t < 0 → -t < profile t) := by
  have hg : (1 : ℝ) / 8 ≤ expNegInvGlue (1 / 2) := by
    have h2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    norm_num [expNegInvGlue, Real.exp_neg]
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    linarith
  have key : t < 0 → -t < profile t := fun h => by
    have := expNegInvGlue.monotone (show (1 : ℝ) / 2 ≤ 1 / 2 - t by linarith)
    simp only [profile]
    linarith
  refine ⟨?_, key⟩
  rcases lt_or_ge t 0 with h | h
  · linarith [key h]
  · rcases lt_or_ge t (1 / 2) with h' | h'
    · have := expNegInvGlue.pos_of_pos (show 0 < 1 / 2 - t by linarith)
      simp only [profile]
      linarith
    · rw [profile_of_ge h']
      linarith

/-! ### The map of the cube into the ball -/

/-- The height of the upper hemisphere over the horizontal offsets `x` and `y`. -/
def cap (x y : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2 - y ^ 2)

/-- The map of the cube into the ball, in the offsets from its middle. -/
def core (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (profile v.2.2 * v.1, profile v.2.2 * v.2.1, v.2.2 * cap v.1 v.2.1)

/-- The offsets of a point of the cube: horizontally from the centre, the height from `1/2`,
doubled. -/
def offset (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - 1 / 2, p.2.1 - 1 / 2, 2 * p.2.2 - 1)

/-- The map of the cube into the ball. -/
def space (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  core (offset p)

/-- The part of space on which the map is used. -/
def domain : Set (ℝ × ℝ × ℝ) :=
  {p | |(offset p).1| < 1 / 2 ∧ |(offset p).2.1| < 1 / 2 ∧ -1 / 64 < (offset p).2.2 ∧
    (offset p).2.2 < 1}

/-- The domain is open. -/
theorem isOpen_domain : IsOpen domain := by
  have hc : Continuous offset := by
    unfold offset
    fun_prop
  exact (isOpen_lt hc.fst.abs continuous_const).inter ((isOpen_lt hc.snd.fst.abs
    continuous_const).inter ((isOpen_lt continuous_const hc.snd.snd).inter
      (isOpen_lt hc.snd.snd continuous_const)))

/-- The squares of two offsets of the domain add up to less than `1/2`. -/
theorem sq_add_sq_lt {x y : ℝ} (hx : |x| < 1 / 2) (hy : |y| < 1 / 2) : x ^ 2 + y ^ 2 < 1 / 2 := by
  nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]

/-- The square of the height of the hemisphere. -/
theorem sq_cap {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : cap x y ^ 2 = 1 - x ^ 2 - y ^ 2 :=
  Real.sq_sqrt (by linarith)

/-- Over a small disc the hemisphere is above the middle. -/
theorem cap_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : 0 < cap x y :=
  Real.sqrt_pos.2 (by linarith)

/-- The map carries the domain into the open ball. -/
theorem space_mem_ball {p : ℝ × ℝ × ℝ} (hp : p ∈ domain) :
    (space p).1 ^ 2 + (space p).2.1 ^ 2 + (space p).2.2 ^ 2 < 1 := by
  obtain ⟨hx, hy, h0, h1⟩ := hp
  rw [space]
  generalize offset p = v at *
  obtain ⟨x, y, t⟩ := v
  have hr := sq_add_sq_lt hx hy
  have hφ : profile t ^ 2 < 1 := by
    nlinarith [(profile_pos h0).1, profile_lt_one h1]
  have ht : t ^ 2 < 1 := by nlinarith
  simp only [core, mul_pow, sq_cap (show x ^ 2 + y ^ 2 ≤ 1 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hφ.le (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    mul_lt_mul_of_pos_right ht (show 0 < 1 - x ^ 2 - y ^ 2 by linarith)]

/-- The height decides: two heights of points with the same image are equal. -/
theorem eq_height {x y t x' y' t' : ℝ} (hr : x ^ 2 + y ^ 2 < 1 / 2) (hr' : x' ^ 2 + y' ^ 2 < 1 / 2)
    (h0 : -1 / 64 < t) (hle : t < t') (h : core (x, y, t) = core (x', y', t')) : False := by
  have hP := (profile_pos h0).1
  have hP' := (profile_pos (h0.trans hle)).1
  have hPP := monotone_profile hle.le
  have hc := cap_pos (show x ^ 2 + y ^ 2 < 1 by linarith)
  have hc' := cap_pos (show x' ^ 2 + y' ^ 2 < 1 by linarith)
  have hs := sq_cap (show x ^ 2 + y ^ 2 ≤ 1 by linarith)
  have hs' := sq_cap (show x' ^ 2 + y' ^ 2 ≤ 1 by linarith)
  simp only [core, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  have hR : profile t ^ 2 * (x ^ 2 + y ^ 2) = profile t' ^ 2 * (x' ^ 2 + y' ^ 2) := by
    linear_combination (profile t * x + profile t' * x') * e1 +
      (profile t * y + profile t' * y') * e2
  have hD : x' ^ 2 + y' ^ 2 ≤ x ^ 2 + y ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hP' 2)
    rw [← hR]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP.le hPP 2) (by positivity)
  have hcc : cap x y ≤ cap x' y' := Real.sqrt_le_sqrt (by linarith)
  rcases le_or_gt 0 t with ht | ht
  · linarith [mul_le_mul_of_nonneg_left hcc ht, mul_lt_mul_of_pos_right hle hc']
  rcases le_or_gt 0 t' with ht' | ht'
  · linarith [mul_nonneg ht' hc'.le, mul_neg_of_neg_of_pos ht hc]
  have hn := (profile_pos (h0.trans hle)).2 ht'
  have hlip := profile_sub_le hle.le
  have e4 : (t ^ 2 - t' ^ 2) * cap x y ^ 2 =
      t' ^ 2 * ((x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2)) := by
    have e5 : t ^ 2 * cap x y ^ 2 = t' ^ 2 * cap x' y' ^ 2 := by
      linear_combination (t * cap x y + t' * cap x' y') * e3
    rw [hs'] at e5
    linear_combination e5 - t' ^ 2 * hs
  have e6 : profile t' ^ 2 * ((x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2)) ≤
      (x ^ 2 + y ^ 2) * (2 * profile t' * (t' - t)) := by
    rw [show profile t' ^ 2 * ((x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2)) =
      (x ^ 2 + y ^ 2) * ((profile t' - profile t) * (profile t' + profile t)) by
        linear_combination hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul hlip (show profile t' + profile t ≤ 2 * profile t' by linarith)
      (by linarith) (by linarith)]
  have e7 : 2 * (-t') * (t' - t) * cap x y ^ 2 * profile t' ^ 2 ≤
      t' ^ 2 * ((x ^ 2 + y ^ 2) * (2 * profile t' * (t' - t))) := by
    calc 2 * (-t') * (t' - t) * cap x y ^ 2 * profile t' ^ 2
        ≤ (t ^ 2 - t' ^ 2) * cap x y ^ 2 * profile t' ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            (sq_nonneg _)
          nlinarith
      _ = t' ^ 2 * (profile t' ^ 2 * ((x ^ 2 + y ^ 2) - (x' ^ 2 + y' ^ 2))) := by
          rw [e4]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e6 (sq_nonneg _)
  have hK : 0 < 2 * (-t') * (t' - t) * profile t' := by
    have := sub_pos.2 hle
    have : 0 < -t' := by linarith
    positivity
  have hlow : cap x y ^ 2 * profile t' ≤ -t' * (x ^ 2 + y ^ 2) :=
    le_of_mul_le_mul_left (by linarith) hK
  nlinarith [mul_lt_mul_of_pos_left hn (show 0 < cap x y ^ 2 by positivity), hs]

/-- The map is injective on the domain. -/
theorem injOn_space : InjOn space domain := by
  rintro p ⟨hx, hy, h0, -⟩ q ⟨hx', hy', h0', -⟩ h
  simp only [space] at h
  have hoff : offset p = offset q := by
    have hP := (profile_pos h0).1
    revert hx hy h0 hx' hy' h0' h hP
    rcases offset p with ⟨x, y, t⟩
    rcases offset q with ⟨x', y', t'⟩
    intro hx hy h0 hx' hy' h0' h hP
    rcases lt_trichotomy t t' with ht | ht | ht
    · exact (eq_height (sq_add_sq_lt hx hy) (sq_add_sq_lt hx' hy') h0 ht h).elim
    · subst ht
      simp only [core, Prod.mk.injEq] at h
      rw [mul_left_cancel₀ hP.ne' h.1, mul_left_cancel₀ hP.ne' h.2.1]
    · exact (eq_height (sq_add_sq_lt hx' hy') (sq_add_sq_lt hx hy) h0' ht h.symm).elim
  simp only [offset, Prod.mk.injEq] at hoff
  exact Prod.ext (by linarith [hoff.1]) (Prod.ext (by linarith [hoff.2.1]) (by linarith [hoff.2.2]))

/-- The map is smooth on the domain. -/
theorem contDiffOn_space : ContDiffOn ℝ ∞ space domain := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hr := sq_add_sq_lt hp.1 hp.2.1
  simp only [offset] at hr
  have hpr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => profile (2 * q.2.2 - 1)) p :=
    contDiff_profile.contDiffAt.comp p (by fun_prop)
  have hcap : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ => cap (q.1 - 1 / 2) (q.2.1 - 1 / 2)) p :=
    ContDiffAt.sqrt (by fun_prop) (by linarith)
  exact (hpr.mul (by fun_prop)).prodMk ((hpr.mul (by fun_prop)).prodMk
    ((show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 2 * q.2.2 - 1) p by fun_prop).mul hcap))

/-- The map preserves the orientation of space. -/
theorem det3_fderiv_space_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ domain) :
    0 < det3 (fderiv ℝ space p (1, 0, 0)) (fderiv ℝ space p (0, 1, 0))
      (fderiv ℝ space p (0, 0, 1)) := by
  obtain ⟨hx, hy, h0, -⟩ := id hp
  have hr := sq_add_sq_lt hx hy
  simp only [offset] at hx hy h0 hr
  have hd : DifferentiableAt ℝ space p :=
    (contDiffOn_space.contDiffAt (isOpen_domain.mem_nhds hp)).differentiableAt (by simp)
  have key : ∀ a b c : ℝ, fderiv ℝ space p (a, b, c) =
      (slope (2 * p.2.2 - 1) * (2 * c) * (p.1 - 1 / 2) + profile (2 * p.2.2 - 1) * a,
        slope (2 * p.2.2 - 1) * (2 * c) * (p.2.1 - 1 / 2) + profile (2 * p.2.2 - 1) * b,
        2 * c * cap (p.1 - 1 / 2) (p.2.1 - 1 / 2) + (2 * p.2.2 - 1) *
          (-((p.1 - 1 / 2) * a + (p.2.1 - 1 / 2) * b) / cap (p.1 - 1 / 2) (p.2.1 - 1 / 2))) := by
    intro a b c
    have hl : HasDerivAt (fun s : ℝ => p + s • (a, b, c)) (a, b, c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a, b, c)).const_add p
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
    have hx1 : HasDerivAt (fun s : ℝ => p.1 + s * a - 1 / 2) a 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add p.1).sub_const (1 / 2)
    have hy1 : HasDerivAt (fun s : ℝ => p.2.1 + s * b - 1 / 2) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add p.2.1).sub_const (1 / 2)
    have ht1 : HasDerivAt (fun s : ℝ => 2 * (p.2.2 + s * c) - 1) (2 * c) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.2.2).const_mul 2).sub_const 1
    have hf1 := (hasDerivAt_profile _).comp_of_eq 0 ht1 (show 2 * p.2.2 - 1 = _ by simp)
    have hc1 := (((hx1.pow 2).const_sub 1).sub (hy1.pow 2)).sqrt
      (by simp only [Pi.sub_apply, Pi.pow_apply, zero_mul, add_zero]; linarith)
    have h := (hf1.mul hx1).prodMk ((hf1.mul hy1).prodMk (ht1.mul hc1))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [space, core, offset, cap, mul_comm]
    · have hc := (cap_pos (show (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < 1 by linarith)).ne'
      simp only [cap] at hc ⊢
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp only [Pi.sub_apply, Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      field_simp
      ring
  rw [key, key, key]
  have hc := cap_pos (show (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < 1 by linarith)
  have hs := sq_cap (show (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 ≤ 1 by linarith)
  obtain ⟨hP, hn⟩ := profile_pos h0
  obtain ⟨hS0, hS1⟩ := slope_mem (2 * p.2.2 - 1)
  generalize profile (2 * p.2.2 - 1) = P at *
  generalize slope (2 * p.2.2 - 1) = S at *
  generalize cap (p.1 - 1 / 2) (p.2.1 - 1 / 2) = c at *
  generalize p.1 - 1 / 2 = x at *
  generalize p.2.1 - 1 / 2 = y at *
  generalize 2 * p.2.2 - 1 = t at *
  have hsum : 0 < P * c ^ 2 + t * S * (x ^ 2 + y ^ 2) := by
    rcases le_or_gt 0 t with ht | ht
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · have h1 : -t * S * (x ^ 2 + y ^ 2) ≤ -t * (1 / 2) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        nlinarith [sq_nonneg x, sq_nonneg y]
      have h2 : P * (1 / 2) ≤ P * c ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hP.le
      linarith [hn ht]
  refine lt_of_lt_of_eq (show 0 < 2 * P * (P * c ^ 2 + t * S * (x ^ 2 + y ^ 2)) / c by positivity) ?_
  simp only [det3]
  field_simp
  ring

/-! ### Near the top face -/

/-- The point of the hemisphere over a point of the square. -/
def topVector (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 - 1 / 2, q.2 - 1 / 2, cap (q.1 - 1 / 2) (q.2 - 1 / 2)]

/-- The points of the hemisphere are on the sphere. -/
theorem norm_topVector {q : ℝ × ℝ} (hq : (q.1 - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1) :
    ‖topVector q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  have h := sq_cap hq
  simp [topVector, sq_abs] at h ⊢
  linarith

open Classical in
/-- The square onto the sphere. -/
def topPoint (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  if h : topVector q = 0 then rightPole
  else (⟨‖topVector q‖⁻¹ • topVector q, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Over the square the point of the sphere is the point of the hemisphere. -/
theorem coe_topPoint {q : ℝ × ℝ} (hq : (q.1 - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 ≤ 1) :
    ((topPoint q).1 : EuclideanSpace ℝ (Fin 3)) = topVector q := by
  have h := norm_topVector hq
  have hne : topVector q ≠ 0 := fun h0 => by simp [h0] at h
  have h1 : ((topPoint q).1 : EuclideanSpace ℝ (Fin 3)) = ‖topVector q‖⁻¹ • topVector q := by
    have h2 : topPoint q = _ := dif_neg hne
    have h3 := congrArg (fun y : (ClosedOrientedManifold.sphere 2).carrier =>
      (y.1 : EuclideanSpace ℝ (Fin 3))) h2
    exact h3
  rw [h, inv_one, one_smul] at h1
  exact h1

/-- A map of the plane to the unit sphere is smooth where it is smooth as a map to space. -/
private theorem contMDiffAt_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] {g : ℝ × ℝ → Metric.sphere (0 : E) 1}
    (U : TopologicalSpace.Opens (ℝ × ℝ))
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ (fun p => (g p : E)) q) {a : ℝ × ℝ} (ha : a ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ g a := by
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun x : U => (g x.1 : E)) := fun x =>
    (contMDiffAt_subtype_iff (f := fun q : ℝ × ℝ => (g q : E))).2 (hg x.1 x.2).contMDiffAt
  exact (contMDiffAt_subtype_iff (f := g) (x := (⟨a, ha⟩ : U))).1
    (h.codRestrict_sphere (n := n) (fun x => (g x.1).2) ⟨a, ha⟩)

/-- The framing carried to the sphere is not zero. -/
theorem mfderiv_topPoint_ne_zero {a : ℝ × ℝ} (ha : (a.1 - 1 / 2) ^ 2 + (a.2 - 1 / 2) ^ 2 < 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) topPoint a (1, 0) ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hv : ∀ b : ℝ × ℝ, (b.1 - 1 / 2) ^ 2 + (b.2 - 1 / 2) ^ 2 < 1 →
      ContDiffAt ℝ ∞ topVector b := by
    intro b hb
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · simpa [topVector] using (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 - 1 / 2) b by fun_prop)
    · simpa [topVector] using (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 - 1 / 2) b by fun_prop)
    · simpa [topVector, cap] using ContDiffAt.sqrt
        (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - (q.1 - 1 / 2) ^ 2 - (q.2 - 1 / 2) ^ 2) b by
          fun_prop) (by linarith)
  have hU : IsOpen {q : ℝ × ℝ | (q.1 - 1 / 2) ^ 2 + (q.2 - 1 / 2) ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : ∀ b : ℝ × ℝ, (b.1 - 1 / 2) ^ 2 + (b.2 - 1 / 2) ^ 2 < 1 →
      (fun q => ((topPoint q).1 : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 b] topVector := by
    intro b hb
    filter_upwards [hU.mem_nhds hb] with q hq
    exact coe_topPoint hq.le
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) topPoint a :=
    (contMDiffAt_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2) (g := topPoint) ⟨_, hU⟩
      (fun b hb => (hv b hb).congr_of_eventuallyEq (hev b hb)) ha).mdifferentiableAt (by simp)
  intro h0
  have key := CGP.UnitBall.Model.spaceVector_mfderiv hg (1, 0)
  rw [h0, map_zero] at key
  rw [(hev a ha).fderiv_eq] at key
  have hl : HasDerivAt (fun s : ℝ => a + s • ((1 : ℝ), (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add a
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hv a ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  rw [← key, map_zero] at h1
  have h2 : HasDerivAt (fun s : ℝ => a.1 + s - 1 / 2) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add a.1).sub_const (1 / 2)
  exact one_ne_zero (h2.unique (by convert h1 using 2; simp [topVector]))

/-! ### The drawing -/

/-- The graph: three ribbons directed upwards from the top base of one coupon. -/
abbrev graph : RibbonGraphB where
  ribbons := 3
  coupons := 1
  dir := fun _ => true
  annular := fun _ => false
  legs := fun _ top => if top then [(0, false), (1, false), (2, false)] else []
  legs_nodup := fun _ top => by cases top <;> simp
  legs_disjoint := fun c top c' top' h => by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp at h ⊢
  annular_not_leg := fun _ _ _ _ h => by simp at h

/-- The free bases are the upper ends of the ribbons. -/
theorem isFree_iff (b : Fin 3 × Bool) : graph.IsFree b ↔ b.2 = true := by
  obtain ⟨i, e⟩ := b
  refine ⟨fun h => ?_, fun h => ⟨rfl, fun c top => ?_⟩⟩
  · have := h.2 (0 : Fin 1) true
    fin_cases i <;> cases e <;> simp_all
  · have he : e = true := h
    subst he
    cases top <;> simp

/-- The position of a ribbon across the square. -/
def place (i : Fin 3) : ℝ :=
  ((i : ℕ) + 1) / 4

/-- The ribbons are in order. -/
theorem place_injective : Function.Injective place := fun i j h => by
  simp only [place, add_left_inj, div_left_inj' (show (4 : ℝ) ≠ 0 by norm_num), Nat.cast_inj] at h
  exact Fin.ext h

/-- The ribbons stand over the middle half of the square. -/
theorem place_mem (i : Fin 3) : place i ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  fin_cases i <;> norm_num [place]

/-- The coupon: an upright rectangle in the middle plane. -/
abbrev plaque : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, 1 / 8, 1 / 2) (3 / 4) (1 / 4)

/-- The ribbons: vertical segments from the coupon to the top face. -/
abbrev strand (i : Fin 3) : ℝ → ℝ × ℝ × ℝ :=
  vsegment (1 / 2, place i) (3 / 4) 1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The three points of the top face. -/
def boundary (X : Fin 3 → C) : Boundary C where
  pts := range fun i => ((1 / 2, place i), (1, 0), X i, true)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨i, rfl⟩
    have := place_mem i
    simp only [openSquare, mem_prod, mem_Ioo]
    exact ⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simp only [Prod.mk.injEq, true_and] at h
    rw [place_injective h]

/-- The drawing of the tripod, its coupon coloured by `f`. -/
def diagram (X : Fin 3 → C) (f : 𝟙_ C ⟶ graph.baseColour X 0 true) :
    Diagram (Boundary.empty : Boundary C) (boundary X) where
  graph := graph
  colouring :=
    { ribbon := X
      coupon := fun c => match c with
        | ⟨0, _⟩ => f }
  strand := strand
  framing := fun _ _ => (1, 0, 0)
  plaque := fun _ => plaque
  boundary_covered := by
    intro top a ha
    cases top
    · simp [Boundary.empty] at ha
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(i, true), (isFree_iff _).2 rfl, ?_⟩
      simp [strand, vsegment, level]
  plaque_upward := fun _ q _ => by
    rw [fderiv_flatPlaque]
    norm_num
  strand_contDiff := fun _ => contDiff_vsegment _ _ _
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
  framing_independent := by
    intro i s _
    rw [deriv_vsegment]
    exact linearIndependent_vertical (v := (1, 0)) (by simp) (by norm_num)
  plaque_immersion := fun _ q _ => fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  annular_periodic := fun _ h => absurd h (by simp)
  strand_injective := by
    intro i j s s' _ _ h
    simp only [strand, vsegment, Prod.mk.injEq] at h
    exact ⟨place_injective h.2.1, Or.inl (by linarith [h.2.2])⟩
  plaque_injective := fun c c' q q' _ _ h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque := by
    intro i c s q hs hq h
    simp only [strand, vsegment, plaque, flatPlaque, Prod.mk.injEq] at h
    refine ⟨false, true, by fin_cases i <;> simp, ?_, ?_⟩ <;>
      simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      linarith [h.2.2, hs.1, hq.2.2]
  legs_attached := by
    intro c top
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by simp⟩
    refine ⟨[1 / 6, 1 / 2, 5 / 6], by norm_num [List.sortedLT_iff_pairwise], by
      simp; norm_num, ?_⟩
    simp only [if_true, List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    refine ⟨?_, ?_, ?_⟩ <;>
      exact isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num) false true _ rfl
        (by norm_num [place]) (by norm_num [level]) (by norm_num [outward])
  strand_mem_openCube := by
    intro i s hs h
    have h1 : s < 1 := lt_of_le_of_ne hs.2 (h true ((isFree_iff _).2 rfl))
    have := place_mem i
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, strand, vsegment]
    exact ⟨⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩, by linarith [hs.1],
      by linarith⟩
  plaque_mem_openCube := fun _ q hq => flatPlaque_mem_openCube
    (by simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num)
    (by simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]; norm_num) hq
  free_end := by
    rintro ⟨i, e⟩ hb
    obtain rfl : e = true := (isFree_iff _).1 hb
    refine ⟨true, _, ⟨i, rfl⟩, rfl, rfl, ?_⟩
    exact isVerticalEnd_vsegment (1 / 2, place i) (1, 0) (3 / 4) 1 true true (by simp [level])

/-- Inside the cube the drawing is in the domain of the map. -/
theorem support_diagram_subset (X : Fin 3 → C) (f : 𝟙_ C ⟶ graph.baseColour X 0 true) :
    (diagram X f).support ∩ openCube ⊆ domain := by
  rintro p ⟨hp, hc⟩
  rcases hp with hp | hp
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
    have := place_mem i
    have h1 := hc.2.2
    simp only [diagram, strand, vsegment] at h1
    simp only [domain, diagram, strand, vsegment, offset, mem_ofPred_eq, abs_lt]
    exact ⟨by norm_num, ⟨by linarith [this.1], by linarith [this.2]⟩, by linarith [hs.1],
      by linarith⟩
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [domain, diagram, plaque, flatPlaque, offset, mem_ofPred_eq, abs_lt]
    exact ⟨by norm_num, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### The graph in Euclidean space -/

/-- The image of the coupon. -/
def fan : Set (EuclideanSpace ℝ (Fin 3)) :=
  (fun v : ℝ × ℝ => !₂[0, profile v.2 * v.1, v.2 * cap 0 v.1]) ''
    (Icc (-3 / 8 : ℝ) (3 / 8) ×ˢ Icc (0 : ℝ) (1 / 2))

/-- The point of the sphere at the end of a ribbon. -/
abbrev tip (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  topVector (1 / 2, place i)

/-- The image of the whole graph: the coupon and three radial segments. -/
def figure : Set (EuclideanSpace ℝ (Fin 3)) :=
  fan ∪ ⋃ i, (fun l : ℝ => l • tip i) '' Icc (1 / 2 : ℝ) 1

/-- The coupon holds the centre. -/
theorem zero_mem_fan : (0 : EuclideanSpace ℝ (Fin 3)) ∈ fan := by
  refine ⟨(0, 0), by simp; norm_num, ?_⟩
  ext k
  fin_cases k <;> simp

/-- The image of the coupon is star-shaped about the centre. -/
theorem smul_mem_fan {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ fan) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) : μ • z ∈ fan := by
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hz
  simp only [mem_Icc] at hy ht
  by_cases hμt : μ * t = 0
  · rcases mul_eq_zero.1 hμt with h | h
    · subst h
      rw [zero_smul]
      exact zero_mem_fan
    · subst h
      refine ⟨(μ * y, 0), ⟨⟨by nlinarith [hμ.1, hμ.2], by nlinarith [hμ.1, hμ.2]⟩,
        by norm_num, by norm_num⟩, ?_⟩
      ext k
      fin_cases k <;> simp [mul_left_comm]
  have hμt' : 0 < μ * t := lt_of_le_of_ne (mul_nonneg hμ.1 ht.1) (Ne.symm hμt)
  have hy2 : y ^ 2 < 1 := by nlinarith
  let w : ℝ → ℝ := fun τ => μ * profile t * y / profile τ
  have hw : ContinuousOn (fun τ => τ * cap 0 (w τ)) (Icc 0 t) := by
    refine continuousOn_id.mul ((Real.continuous_sqrt.comp_continuousOn ?_))
    exact continuousOn_const.sub ((continuousOn_const.div contDiff_profile.continuous.continuousOn
      fun τ hτ => (profile_pos (by linarith [hτ.1])).1.ne').pow 2)
  have hPt := (profile_pos (show -1 / 64 < t by linarith)).1
  have hwt : w t = μ * y := by
    simp only [w]
    field_simp
  have hle : μ * t * cap 0 y ≤ t * cap 0 (w t) := by
    rw [hwt, mul_comm μ t, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht.1
    have hμ2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hμ.1 hμ.2) (sq_nonneg y)
    have hcap : cap 0 y ≤ cap 0 (μ * y) :=
      Real.sqrt_le_sqrt (by simp only [mul_pow]; linarith)
    exact le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hμ.2) hcap
  obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc ht.1 hw
    (show μ * t * cap 0 y ∈ Icc ((fun τ => τ * cap 0 (w τ)) 0) ((fun τ => τ * cap 0 (w τ)) t) from
      ⟨by simp only [zero_mul]; exact mul_nonneg hμt'.le (Real.sqrt_nonneg _), hle⟩)
  simp only at hτe
  have hcy : 0 < cap 0 y := cap_pos (by simpa using hy2)
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ.1 fun h => by
    subst h
    nlinarith [mul_pos hμt' hcy]
  have hPτ := (profile_pos (show -1 / 64 < τ by linarith)).1
  have hwy : (w τ) ^ 2 ≤ y ^ 2 := by
    rcases le_or_gt (μ * t) τ with h | h
    · have h1 : μ * profile t ≤ profile τ := (mul_profile_le hμ ht.1).trans (monotone_profile h)
      have h2 : μ * profile t / profile τ ≤ 1 := (div_le_one hPτ).2 h1
      have h3 : 0 ≤ μ * profile t / profile τ := div_nonneg (mul_nonneg hμ.1 hPt.le) hPτ.le
      calc (w τ) ^ 2 = (μ * profile t / profile τ) ^ 2 * y ^ 2 := by simp only [w]; ring
        _ ≤ 1 * y ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ h3 h2) (sq_nonneg y)
        _ = y ^ 2 := one_mul _
    · have h1 : cap 0 y < cap 0 (w τ) := by
        by_contra hcon
        nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hcon) hτ0.le, mul_lt_mul_of_pos_right h hcy]
      by_contra hcon
      exact h1.not_ge (Real.sqrt_le_sqrt (by linarith))
  refine ⟨(w τ, τ), ⟨⟨by nlinarith, by nlinarith⟩, hτ.1, hτ.2.trans ht.2⟩, ?_⟩
  have hwe : profile τ * w τ = μ * (profile t * y) := by
    simp only [w]
    field_simp
  ext k
  fin_cases k <;> simp [hwe, hτe, mul_assoc]

/-- Half of each tip is on the coupon. -/
theorem half_tip_mem_fan (i : Fin 3) : (1 / 2 : ℝ) • tip i ∈ fan := by
  have := place_mem i
  refine ⟨(place i - 1 / 2, 1 / 2), ⟨⟨by linarith [this.1], by linarith [this.2]⟩, by norm_num,
    le_rfl⟩, ?_⟩
  ext k
  have h2 : profile 2⁻¹ = 2⁻¹ := profile_of_ge (by norm_num)
  fin_cases k <;> simp [topVector, h2]

/-- The graph is star-shaped about the centre. -/
theorem starConvex_figure : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin 3)) figure := by
  rw [starConvex_zero_iff]
  rintro z (hz | hz) μ hμ0 hμ1
  · exact Or.inl (smul_mem_fan hz ⟨hμ0, hμ1⟩)
  · obtain ⟨i, l, hl, rfl⟩ := mem_iUnion.1 hz
    rw [smul_smul]
    rcases le_or_gt (1 / 2) (μ * l) with h | h
    · exact Or.inr (mem_iUnion.2 ⟨i, _, ⟨h, by nlinarith [hl.1, hl.2]⟩, rfl⟩)
    · refine Or.inl ?_
      have := smul_mem_fan (half_tip_mem_fan i) (μ := 2 * (μ * l))
        ⟨by nlinarith [hl.1], by linarith⟩
      rwa [smul_smul, show 2 * (μ * l) * (1 / 2) = μ * l by ring] at this

/-- The graph is closed. -/
theorem isClosed_figure : IsClosed figure := by
  refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ?_).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_Icc.image (by fun_prop)).isClosed)
  refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
  have := contDiff_profile.continuous
  fin_cases k <;> simp [cap] <;> fun_prop

/-- The norm of a point of the coupon is less than `1`. -/
theorem norm_lt_of_mem_fan {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ fan) : ‖z‖ < 1 := by
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hz
  simp only [mem_Icc] at hy ht
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
  have h1 := profile_lt_one (show t < 1 by linarith)
  have h2 := (profile_pos (show -1 / 64 < t by linarith)).1
  simp [sq_abs, mul_pow, sq_cap (show (0 : ℝ) ^ 2 + y ^ 2 ≤ 1 by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right (show profile t ^ 2 ≤ 1 by nlinarith) (sq_nonneg y),
    mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 / 4 by nlinarith)
      (show 0 ≤ 1 - y ^ 2 by nlinarith), show y ^ 2 < 1 / 4 by nlinarith]

/-- On the sphere the graph has only the three tips. -/
theorem mem_figure_of_mem_sphere {z : EuclideanSpace ℝ (Fin 3)} (hz : ‖z‖ = 1) :
    z ∈ figure ↔ ∃ i, z = tip i := by
  constructor
  · rintro (h | h)
    · exact absurd hz (norm_lt_of_mem_fan h).ne
    · obtain ⟨i, l, hl, rfl⟩ := mem_iUnion.1 h
      have := place_mem i
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hl.1]),
        norm_topVector (by nlinarith [this.1, this.2]), mul_one] at hz
      exact ⟨i, by simp [hz]⟩
  · rintro ⟨i, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨i, 1, by norm_num, one_smul _ _⟩)

/-! ### The model of the ball -/

/-- The map `ι` undoes `σ` on the closed ball. -/
private theorem ι_σ (B : UnitBall.Model) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1) : B.ι (B.σ p) = p := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hp' : p ∈ range B.ι := by
    rw [hrange]
    exact hp
  obtain ⟨x, rfl⟩ := hp'
  rw [B.σ_ι]

/-- The map `ι` sends the outgoing end to the unit sphere, by the identity. -/
private theorem ι_outEnd (B : UnitBall.Model) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    B.ι (B.W.outEnd x) = (x.1 0, x.1 1, x.1 2) := by
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have e : B.W.outEnd x = B.W.outCollar (Manifold.halfLineMk 0, x) := by
    first
      | rfl
      | simp [BordismB.outEnd]
      | simp
  rw [e, B.ι_outCollar _ (by rw [h0]; norm_num) _, h0]
  simp

/-- The open unit ball of space is open. -/
private theorem isOpen_openBall :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
  isOpen_lt (by fun_prop) continuous_const

end Tripod

open Tripod

variable (B : UnitBall.Model) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- The marked point at the end of a ribbon of the tripod. -/
def tripodMark (X : Fin 3 → C) (i : Fin 3) :
    MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := topPoint (1 / 2, place i)
  positive := true
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) topPoint (1 / 2, place i) (1, 0)
  vec_ne_zero := mfderiv_topPoint_ne_zero (by
    have := place_mem i
    nlinarith [this.1, this.2])
  colour := X i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the three marks are different. -/
theorem injective_pt_tripodMark (X : Fin 3 → C) :
    Function.Injective fun i => (tripodMark X i).pt := fun i j h => by
  have hle : ∀ i, ((1 / 2 : ℝ) - 1 / 2) ^ 2 + (place i - 1 / 2) ^ 2 ≤ 1 := fun i => by
    have := place_mem i
    nlinarith [this.1, this.2]
  have h' : (topPoint (1 / 2, place i)).1 = (topPoint (1 / 2, place j)).1 := congrArg Subtype.val h
  rw [coe_topPoint (hle i), coe_topPoint (hle j)] at h'
  have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h'
  simp [topVector] at this
  exact place_injective this

/-- The sphere with three marked points. -/
def tripodSurface (X : Fin 3 → C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := range (tripodMark X)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [injective_pt_tripodMark X h]

/-- The ball with the tripod, its vertex coloured by `f`, of weight `n`. -/
def ballTripod (X : Fin 3 → C) (f : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) (tripodSurface X) where
  toBordismB := B.W
  graph :=
    { bottom := Boundary.empty
      top := Tripod.boundary X
      diagram := Tripod.diagram X f
      nhd := domain
      chart := fun _ p => B.σ (space p)
      isOpen_nhd := isOpen_domain
      support_subset_nhd := support_diagram_subset X f
      contMDiffOn_chart := fun _ => B.contMDiffOn_σ.comp
        (contMDiffOn_iff_contDiffOn.2 contDiffOn_space) fun p hp => space_mem_ball hp
      injOn_chart := fun _ p hp q hq h => by
        have h' := congrArg B.ι h
        rw [ι_σ B (space_mem_ball hp).le, ι_σ B (space_mem_ball hq).le] at h'
        exact injOn_space hp hq h'
      preservesAt_chart := fun _ p hp => by
        have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (space p) :=
          (B.contMDiffOn_σ.contMDiffAt
            (isOpen_openBall.mem_nhds (space_mem_ball hp))).mdifferentiableAt (by simp)
        exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ (space_mem_ball hp))
          (Pants.preservesAt_of_det3_fderiv_pos (det3_fderiv_space_pos hp)) hσ
          ((contDiffOn_space.contDiffAt (isOpen_domain.mem_nhds hp)).differentiableAt
            (by simp)).mdifferentiableAt
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, productEnd i⟩
      marks_top := by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ⟨i, rfl⟩, productEnd i⟩ }
  weight := n
where
  /-- Near the top face the map is a product with the collar over the marks. -/
  productEnd (i : Fin 3) : ∃ _ : domain.Nonempty,
      IsProductEnd B.W.outCollar domain (fun p => B.σ (space p)) true
        ((1 / 2, place i), (1, 0), X i, true) (tripodMark X i) := by
    refine ⟨⟨(1 / 2, 1 / 2, 3 / 4), by norm_num [domain, offset]⟩, rfl, rfl, topPoint,
      fun u => 1 - u / 2, openSquare, 1 / 16, isOpen_Ioo.prod isOpen_Ioo, ?_, by norm_num,
      Continuous.continuousOn (by fun_prop), fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      ?_, rfl, rfl, ?_⟩
    · have := place_mem i
      exact ⟨by norm_num, by linarith [this.1], by linarith [this.2]⟩
    · have hk : ContinuousAt (fun u : ℝ => 1 - u / 2) 0 := by fun_prop
      have hk' := hk.tendsto
      norm_num at hk'
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [level] using hk')
    · rintro q ⟨⟨ha, hb⟩, hc, hd⟩ u ⟨hu0, hu1⟩
      have hmem : ((q.1, q.2, 1 - u / 2) : ℝ × ℝ × ℝ) ∈ domain := by
        simp only [domain, offset, mem_ofPred_eq, abs_lt]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine ⟨hmem, ?_⟩
      have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu0.le
      have hr := sq_add_sq_lt hmem.1 hmem.2.1
      simp only [offset] at hr
      have hι : B.ι (B.W.outCollar (Manifold.halfLineMk u, topPoint q)) =
          space (q.1, q.2, 1 - u / 2) := by
        rw [B.ι_outCollar _ (by rw [hcoord]; linarith) _, hcoord, coe_topPoint (by linarith)]
        simp only [space, core, offset, topVector, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, show 2 * (1 - u / 2) - 1 = 1 - u by ring,
          profile_of_ge (show 1 / 2 ≤ 1 - u by linarith)]
      change B.σ (space (q.1, q.2, 1 - u / 2)) = _
      rw [← hι, B.σ_ι]

/-- The points of the tripod in the ball. -/
theorem mem_support_ballTripod_iff (X : Fin 3 → C) (f : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true)
    (n : ℤ) (w : B.W.carrier) :
    w ∈ (ballTripod B X f n).graph.support ↔ (homeomorphClosedBall B w).1 ∈ Tripod.figure := by
  have hne : domain.Nonempty := ⟨(1 / 2, 1 / 2, 3 / 4), by norm_num [domain, offset]⟩
  have hread : ∀ p ∈ domain, (homeomorphClosedBall B (B.σ (space p))).1 =
      !₂[(space p).1, (space p).2.1, (space p).2.2] := fun p hp => by
    simp [homeomorphClosedBall, ι_σ B (space_mem_ball hp).le]
  have hend : ∀ i, (homeomorphClosedBall B (B.W.outEnd (tripodMark X i).pt)).1 = Tripod.tip i :=
    fun i => by
      have := place_mem i
      show !₂[_, _, _] = _
      rw [ι_outEnd B, show (tripodMark X i).pt = topPoint (1 / 2, place i) from rfl,
        coe_topPoint (by nlinarith [this.1, this.2])]
      ext k
      fin_cases k <;> rfl
  have hstrand : ∀ i, ∀ s ∈ Ico (0 : ℝ) 1,
      strand i s ∈ (Tripod.diagram X f).support ∩ openCube ∧
        (homeomorphClosedBall B (B.σ (space (strand i s)))).1 = ((1 + s) / 2) • Tripod.tip i := by
    intro i s hs
    have hm : strand i s ∈ (Tripod.diagram X f).support ∩ openCube :=
      ⟨Or.inl (mem_iUnion.2 ⟨i, s, ⟨hs.1, hs.2.le⟩, rfl⟩),
        (Tripod.diagram X f).strand_mem_openCube i s ⟨hs.1, hs.2.le⟩ fun e he => by
          have he' : e = true := (isFree_iff _).1 he
          subst he'
          simpa [level] using hs.2.ne⟩
    refine ⟨hm, ?_⟩
    rw [hread _ (support_diagram_subset X f hm)]
    have h2 : 2 * (3 / 4 + (1 - 3 / 4) * s) - 1 = (1 + s) / 2 := by ring
    ext k
    fin_cases k <;>
      simp [-one_div, space, core, offset, strand, vsegment, topVector, h2,
        profile_of_ge (show 1 / 2 ≤ (1 + s) / 2 by linarith [hs.1])]
  have hplaque : ∀ q ∈ unitSquare, (homeomorphClosedBall B (B.σ (space (plaque q)))).1 =
      !₂[0, profile (q.2 / 2) * (3 / 4 * q.1 - 3 / 8),
        q.2 / 2 * cap 0 (3 / 4 * q.1 - 3 / 8)] := by
    intro q hq
    have hm : plaque q ∈ (Tripod.diagram X f).support ∩ openCube :=
      ⟨Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, rfl⟩),
        (Tripod.diagram X f).plaque_mem_openCube (0 : Fin 1) q hq⟩
    rw [hread _ (support_diagram_subset X f hm)]
    have h2 : 2 * (1 / 2 + 1 / 4 * q.2) - 1 = q.2 / 2 := by ring
    have h3 : 1 / 8 + 3 / 4 * q.1 - 1 / 2 = 3 / 4 * q.1 - 3 / 8 := by ring
    ext k
    fin_cases k <;> simp [-one_div, space, core, offset, plaque, flatPlaque, h2, h3]
  constructor
  · rintro ((h | ⟨x, ⟨p, hp, -⟩, -⟩) | ⟨x, ⟨p, ⟨i, rfl⟩, rfl⟩, rfl⟩)
    · obtain ⟨h', p, ⟨(hp | hp), hc⟩, rfl⟩ := mem_iUnion.1 h
      · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hp
        have hs1 : s < 1 := by
          have := hc.2.2
          simp only [ballTripod, Tripod.diagram, strand, vsegment] at this
          linarith
        refine Or.inr (mem_iUnion.2 ⟨i, (1 + s) / 2, ?_, ((hstrand i s ⟨hs.1, hs1⟩).2).symm⟩)
        constructor <;> linarith [hs.1]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        refine Or.inl ⟨(3 / 4 * q.1 - 3 / 8, q.2 / 2), ?_, (hplaque q hq).symm⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · exact hp.elim
    · refine Eq.mpr (congrArg (· ∈ Tripod.figure) (hend i)) ?_
      exact (mem_figure_of_mem_sphere (norm_topVector (by
        have := place_mem i
        nlinarith [this.1, this.2]))).2 ⟨i, rfl⟩
  · have hinj := fun {a b : B.W.carrier}
        (h : (homeomorphClosedBall B a).1 = (homeomorphClosedBall B b).1) =>
      (homeomorphClosedBall B).injective (Subtype.ext h)
    rintro (⟨⟨y, t⟩, ⟨hy, ht⟩, h⟩ | h)
    · simp only [mem_Icc] at hy ht
      have hq : ((y + 3 / 8) * (4 / 3), 2 * t) ∈ unitSquare :=
        ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, plaque ((y + 3 / 8) * (4 / 3), 2 * t),
        ⟨Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), _, hq, rfl⟩),
          (Tripod.diagram X f).plaque_mem_openCube (0 : Fin 1) _ hq⟩, hinj ?_⟩))
      rw [← h]
      refine (hplaque _ hq).trans ?_
      rw [show (3 : ℝ) / 4 * ((y + 3 / 8) * (4 / 3)) - 3 / 8 = y by ring,
        show 2 * t / 2 = t by ring]
    · obtain ⟨i, l, hl, h⟩ := mem_iUnion.1 h
      rcases eq_or_lt_of_le hl.2 with h1 | h1
      · refine Or.inr ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, hinj ?_⟩
        rw [← h, h1]
        exact (hend i).trans (one_smul ℝ _).symm
      · have hs : 2 * l - 1 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hl.1], by linarith⟩
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨hne, _, (hstrand i _ hs).1, hinj ?_⟩))
        rw [← h]
        exact (hstrand i _ hs).2.trans (by rw [add_sub_cancel, mul_div_cancel_left₀ l two_ne_zero])

/-- Off the tripod the ball is the sphere without the three marks times `[0, 1)`. -/
theorem exists_homeomorph_compl_ballTripod (X : Fin 3 → C)
    (f : 𝟙_ C ⟶ Tripod.graph.baseColour X 0 true) (n : ℤ) :
    ∃ h : {x : (ballTripod B X f n).toBordismB.carrier //
          x ∉ (ballTripod B X f n).graph.support} ≃ₜ
        {p : (tripodSurface X).surface.carrier //
          p ∉ MarkedPoint.pt '' (tripodSurface X).marks} × Ico (0 : ℝ) 1,
      ∀ x p, x.1 = (ballTripod B X f n).toBordismB.outEnd p.1 →
        h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  obtain ⟨h, hh⟩ := starConvex_figure.exists_homeomorph_closedBall_sdiff' isClosed_figure
    (Or.inl zero_mem_fan)
  have hmarks : ∀ p : (tripodSurface X).surface.carrier,
      p ∈ MarkedPoint.pt '' (tripodSurface X).marks ↔ p.1 ∈ Tripod.figure := fun p => by
    rw [mem_figure_of_mem_sphere (mem_sphere_zero_iff_norm.1 p.2)]
    have hle : ∀ i, ((1 / 2 : ℝ) - 1 / 2) ^ 2 + (place i - 1 / 2) ^ 2 ≤ 1 := fun i => by
      have := place_mem i
      nlinarith [this.1, this.2]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, coe_topPoint (hle i)⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, Subtype.ext ((coe_topPoint (hle i)).trans hi.symm)⟩
  let e₁ : {x : (ballTripod B X f n).toBordismB.carrier //
        x ∉ (ballTripod B X f n).graph.support} ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Tripod.figure) :=
    { toFun := fun x => ⟨(homeomorphClosedBall B x.1).1, (homeomorphClosedBall B x.1).2,
        fun hx => x.2 ((mem_support_ballTripod_iff B X f n x.1).2 hx)⟩
      invFun := fun y => ⟨(homeomorphClosedBall B).symm ⟨y.1, y.2.1⟩, fun hy => y.2.2 (by
        have := (mem_support_ballTripod_iff B X f n _).1 hy
        rwa [Homeomorph.apply_symm_apply] at this)⟩
      left_inv := fun x => Subtype.ext ((homeomorphClosedBall B).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (by
        show ((homeomorphClosedBall B) ((homeomorphClosedBall B).symm _)).1 = y.1
        rw [Homeomorph.apply_symm_apply])
      continuous_toFun := (continuous_subtype_val.comp
        ((homeomorphClosedBall B).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((homeomorphClosedBall B).symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  let e₂ : ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 \ Tripod.figure) × ↥(Ico (0 : ℝ) 1) ≃ₜ
      {p : (tripodSurface X).surface.carrier //
        p ∉ MarkedPoint.pt '' (tripodSurface X).marks} × ↥(Ico (0 : ℝ) 1) :=
    Homeomorph.prodCongr
      { toFun := fun p => ⟨⟨p.1, p.2.1⟩, fun hp => p.2.2 ((hmarks ⟨p.1, p.2.1⟩).1 hp)⟩
        invFun := fun p => ⟨p.1.1, p.1.2, fun hp => p.2 ((hmarks p.1).2 hp)⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val : Continuous (Subtype.val :
            ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → EuclideanSpace ℝ (Fin 3))).comp
            (continuous_subtype_val : Continuous (Subtype.val :
              {p : (tripodSurface X).surface.carrier //
                p ∉ MarkedPoint.pt '' (tripodSurface X).marks} →
                (tripodSurface X).surface.carrier)) }
      (Homeomorph.refl _)
  refine ⟨(e₁.trans h).trans e₂, fun x p hxp => ?_⟩
  have hx : (homeomorphClosedBall B x.1).1 = p.1.1 := by
    have hι : B.ι x.1 = (p.1.1 0, p.1.1 1, p.1.1 2) := by rw [hxp]; exact ι_outEnd B p.1
    show !₂[(B.ι x.1).1, (B.ι x.1).2.1, (B.ι x.1).2.2] = p.1.1
    rw [hι]
    ext i
    fin_cases i <;> rfl
  have hmem := (e₁ x).2
  have e : e₁ x = ⟨p.1.1, hx ▸ hmem⟩ := Subtype.ext hx
  show e₂ (h (e₁ x)) = _
  rw [e, hh ⟨p.1.1, p.1.2, fun hp => p.2 ((hmarks p.1).2 hp)⟩]
  rfl

end DGGPR

end
