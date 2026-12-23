/-
The zero level of the model function with a birth of different signs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope

/-!
# The zero level of a birth of different signs

The model function `height 1 (-1) 0` has zero as a regular value. Its zero level leaves every ball
of squared radius at most `8000` and above that is the graph of the model without critical
points: keeping the first coordinate and growing the squared norm, the other two coordinates can
be chosen continuously, as the first coordinate changes the height by less than the norm grows.

## Main results

* `Bridge.Stable.fderiv_height_ne_zero`, `Bridge.Stable.fderiv_flat_ne_zero`: both levels are
  regular;
* `Bridge.Stable.exists_levelPath`: each point of the level in the ball is joined to its rim;
* `Bridge.Stable.norm_sq_graphPoint_le`: the graph over a disc stays in a ball.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel

/-- The zero level of the birth of different signs is regular. -/
theorem fderiv_height_ne_zero {p : Space} (hp : height 1 (-1) 0 p = 0) :
    fderiv ℝ (height 1 (-1) 0) p ≠ 0 := by
  have hne : ∀ u : ℝ, u ^ 2 = 1 → p ≠ axisPoint u := fun u hu h => by
    rw [h, height, coeff, cutoff_eq_one (by
      simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu])] at hp
    simp [axisPoint] at hp
    rcases sq_eq_one_iff.1 hu with rfl | rfl <;> norm_num at hp
  have := fderiv_height_field_pos (s := 1) (s' := -1) (m := 0) (one_pow 2) (by norm_num)
    ⟨le_rfl, zero_le_one⟩ (hne 1 (one_pow 2)) (hne (-1) (by norm_num))
  exact fun h => by simp [h] at this

/-- The model without critical points is regular everywhere. -/
theorem fderiv_flat_ne_zero (p : Space) : fderiv ℝ (flat 1 (-1)) p ≠ 0 := fun h => by
  have h1 : HasDerivAt (fun t : ℝ => flat 1 (-1) (p + t • EuclideanSpace.single 0 1))
      (fderiv ℝ (flat 1 (-1)) p (EuclideanSpace.single 0 1)) 0 :=
    ((contDiff_flat 1 (-1)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 0 1 : Space)).const_add p) (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 3 / 3 + (p 0 + t) +
      (1 * p 1 ^ 2 + (-1) * p 2 ^ 2)) (p 0 ^ 2 + 1) 0 := by
    have hl := (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    refine ((((hl.pow 3).div_const 3).add hl).add_const _).congr_deriv ?_
    simp
  have := (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [flat])).unique h2
  rw [h] at this
  simp at this
  nlinarith [sq_nonneg (p 0)]

/-- The linear coefficient of the model as a function of the squared norm. -/
def normCoeff (N : ℝ) : ℝ := 1 - 2 * smoothTransition (2 - N / 1024)

/-- The coefficient of a point is that of its squared norm. -/
theorem coeff_zero_eq (p : Space) : coeff 0 p = normCoeff (‖p‖ ^ 2) := by
  simp [coeff, normCoeff, cutoff]

/-- The coefficient changes slowly with the squared norm. -/
theorem abs_normCoeff_sub_le (a b : ℝ) : |normCoeff b - normCoeff a| ≤ |b - a| / 256 := by
  have hσ : ∀ x : ℝ, ‖deriv smoothTransition x‖ ≤ 2 := fun x => by
    rw [norm_of_nonneg smoothTransition.monotone.deriv_nonneg]
    exact deriv_smoothTransition_le_two x
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := smoothTransition) (s := univ)
    (fun x _ => (smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp))
    (fun x _ => hσ x) (mem_univ (2 - a / 1024)) (mem_univ (2 - b / 1024))
  rw [norm_eq_abs, norm_eq_abs,
    show (2 - b / 1024) - (2 - a / 1024) = -((b - a) / 1024) by ring, abs_neg, abs_div,
    abs_of_pos (show (0 : ℝ) < 1024 by norm_num)] at h
  rw [normCoeff, normCoeff, show (1 - 2 * smoothTransition (2 - b / 1024)) -
    (1 - 2 * smoothTransition (2 - a / 1024)) =
    -2 * (smoothTransition (2 - b / 1024) - smoothTransition (2 - a / 1024)) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  linarith

/-- A real number with the given square root and with the sign of another one. -/
def signSqrt (v x : ℝ) : ℝ := if 0 ≤ v then √x else -√x

/-- The square of `signSqrt`. -/
theorem signSqrt_sq (v : ℝ) {x : ℝ} (hx : 0 ≤ x) : signSqrt v x ^ 2 = x := by
  unfold signSqrt; split <;> simp [sq_sqrt hx]

/-- At the square of the number itself `signSqrt` gives it back. -/
theorem signSqrt_self (v : ℝ) : signSqrt v (v ^ 2) = v := by
  unfold signSqrt
  split <;> rename_i h
  · exact sqrt_sq h
  · rw [sqrt_sq_eq_abs, abs_of_neg (not_le.1 h), neg_neg]

/-- A point of the zero level in the ball of squared radius `8000` is joined in the level and in
that ball to a point of squared norm `8000`. -/
theorem exists_levelPath {p : Space} (hp : height 1 (-1) 0 p = 0) (hp' : ‖p‖ ^ 2 ≤ 8000) :
    ∃ γ : ℝ → Space, ContinuousOn γ (Icc (‖p‖ ^ 2) 8000) ∧ γ (‖p‖ ^ 2) = p ∧
      ∀ N ∈ Icc (‖p‖ ^ 2) 8000, ‖γ N‖ ^ 2 = N ∧ height 1 (-1) 0 (γ N) = 0 := by
  set u := p 0
  set N₀ := ‖p‖ ^ 2
  have hN₀ : N₀ = u ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    simp [N₀, u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  set q : ℝ → ℝ := fun N => -(u ^ 3 / 3 + normCoeff N * u)
  have hq0 : q N₀ = p 1 ^ 2 - p 2 ^ 2 := by
    rw [height, coeff_zero_eq] at hp
    simp only [q, N₀, u]
    linarith
  have hu90 : |u| ≤ 90 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)])
    (by norm_num)
  have hslope : ∀ N, N₀ ≤ N → |q N - q N₀| ≤ N - N₀ := fun N hN => by
    rw [show q N - q N₀ = -((normCoeff N - normCoeff N₀) * u) by simp only [q]; ring, abs_neg,
      abs_mul]
    have h1 := abs_normCoeff_sub_le N₀ N
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ N - N₀)] at h1
    nlinarith [abs_nonneg u, abs_nonneg (normCoeff N - normCoeff N₀)]
  set A : ℝ → ℝ := fun N => (N - u ^ 2 + q N) / 2
  set B : ℝ → ℝ := fun N => (N - u ^ 2 - q N) / 2
  have hA : ∀ N, N₀ ≤ N → 0 ≤ A N := fun N hN => by
    have := abs_le.1 (hslope N hN)
    simp only [A]
    nlinarith [sq_nonneg (p 1)]
  have hB : ∀ N, N₀ ≤ N → 0 ≤ B N := fun N hN => by
    have := abs_le.1 (hslope N hN)
    simp only [B]
    nlinarith [sq_nonneg (p 2)]
  refine ⟨fun N => !₂[u, signSqrt (p 1) (A N), signSqrt (p 2) (B N)], ?_, ?_, fun N hN => ?_⟩
  · have hc : Continuous normCoeff := continuous_const.sub (continuous_const.mul
      ((smoothTransition.continuous).comp (continuous_const.sub (continuous_id.div_const _))))
    have hA' : Continuous A := by fun_prop
    have hB' : Continuous B := by fun_prop
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · simpa using continuousOn_const
    · by_cases h : 0 ≤ p 1 <;> simp [signSqrt, h] <;> fun_prop
    · by_cases h : 0 ≤ p 2 <;> simp [signSqrt, h] <;> fun_prop
  · ext i
    fin_cases i
    · rfl
    · show signSqrt (p 1) (A N₀) = p 1
      rw [show A N₀ = p 1 ^ 2 by simp only [A]; linarith, signSqrt_self]
    · show signSqrt (p 2) (B N₀) = p 2
      rw [show B N₀ = p 2 ^ 2 by simp only [B]; linarith, signSqrt_self]
  · have h1 := signSqrt_sq (p 1) (hA N hN.1)
    have h2 := signSqrt_sq (p 2) (hB N hN.1)
    have hn : ‖(!₂[u, signSqrt (p 1) (A N), signSqrt (p 2) (B N)] : Space)‖ ^ 2 = N := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h1, h2, A, B]
      ring
    refine ⟨hn, ?_⟩
    rw [height, coeff_zero_eq, hn]
    simp [h1, h2]
    simp only [A, B, q]
    ring

/-- The point of the zero level of the model without critical points over a point of the plane. -/
def graphPoint (z : ℝ × ℝ) : Space := !₂[cubicRoot (-(z.1 ^ 2 - z.2 ^ 2)), z.1, z.2]

/-- The graph map is continuous. -/
theorem continuous_graphPoint : Continuous graphPoint := by
  have := contDiff_cubicRoot.continuous
  unfold graphPoint; fun_prop

/-- The zero level of the model without critical points is the graph. -/
theorem flat_eq_zero_iff (p : Space) :
    flat 1 (-1) p = 0 ↔ p = graphPoint (p 1, p 2) := by
  constructor
  · intro h
    ext i
    fin_cases i
    · show p 0 = cubicRoot (-(p 1 ^ 2 - p 2 ^ 2))
      have : p 0 ^ 3 / 3 + p 0 = -(p 1 ^ 2 - p 2 ^ 2) := by
        simp [flat] at h; linarith
      rw [← this, cubicRoot_eq]
    · rfl
    · rfl
  · intro h
    have := cubicRoot_spec (-(p 1 ^ 2 - p 2 ^ 2))
    rw [show cubicRoot (-(p 1 ^ 2 - p 2 ^ 2)) = p 0 from
      (congrArg (fun x : Space => x 0) h).symm] at this
    simp [flat]; linarith

/-- The squared radius of the plane point is at most that of the point over it, and over the
disc of squared radius `10000` the graph lies in the ball of squared radius `12000`. -/
theorem norm_sq_graphPoint_le {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 10000) :
    z.1 ^ 2 + z.2 ^ 2 ≤ ‖graphPoint z‖ ^ 2 ∧ ‖graphPoint z‖ ^ 2 ≤ 12000 := by
  have hn : ‖graphPoint z‖ ^ 2 =
      cubicRoot (-(z.1 ^ 2 - z.2 ^ 2)) ^ 2 + z.1 ^ 2 + z.2 ^ 2 := by
    simp [graphPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hspec := cubicRoot_spec (-(z.1 ^ 2 - z.2 ^ 2))
  set u := cubicRoot (-(z.1 ^ 2 - z.2 ^ 2))
  refine ⟨by nlinarith [sq_nonneg u], ?_⟩
  have h1 : u ≤ 40 := by
    by_contra! h
    nlinarith [mul_le_mul h.le h.le (by norm_num) (by linarith : (0 : ℝ) ≤ u), sq_nonneg z.1,
      sq_nonneg z.2]
  have h2 : -40 ≤ u := by
    by_contra! h
    nlinarith [mul_le_mul (neg_le_neg h.le) (neg_le_neg h.le) (by norm_num)
        (by linarith : (0 : ℝ) ≤ -u),
      sq_nonneg z.1, sq_nonneg z.2]
  nlinarith

/-- Over a plane point near the origin the graph point has squared norm below `8000`. -/
theorem le_sq_add_sq_of_graphPoint {z : ℝ × ℝ} (hz : 8000 ≤ ‖graphPoint z‖ ^ 2) :
    2500 ≤ z.1 ^ 2 + z.2 ^ 2 := by
  by_contra! h
  have hn : ‖graphPoint z‖ ^ 2 =
      cubicRoot (-(z.1 ^ 2 - z.2 ^ 2)) ^ 2 + z.1 ^ 2 + z.2 ^ 2 := by
    simp [graphPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hspec := cubicRoot_spec (-(z.1 ^ 2 - z.2 ^ 2))
  set u := cubicRoot (-(z.1 ^ 2 - z.2 ^ 2))
  have h1 : u ≤ 30 := by
    by_contra! h'
    nlinarith [mul_le_mul h'.le h'.le (by norm_num) (by linarith : (0 : ℝ) ≤ u), sq_nonneg z.1,
      sq_nonneg z.2]
  have h2 : -30 ≤ u := by
    by_contra! h'
    nlinarith [mul_le_mul (neg_le_neg h'.le) (neg_le_neg h'.le) (by norm_num)
        (by linarith : (0 : ℝ) ≤ -u),
      sq_nonneg z.1, sq_nonneg z.2]
  nlinarith

end Bridge.Stable

end
