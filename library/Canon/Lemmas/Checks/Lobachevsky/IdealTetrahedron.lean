/-
The volume of an ideal tetrahedron in terms of the Lobachevsky function.
-/
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# The Lobachevsky function gives the volumes of the ideal tetrahedra

An ideal tetrahedron of hyperbolic 3-space with the dihedral angles `α`, `β`, `γ` has the volume
`Λ(α) + Λ(β) + Λ(γ)`, whether or not all angles are acute.

Seen from a vertex at infinity the tetrahedron is a triangle `0, 1, v` with these angles.  The ray
from `0` in the direction `θ` meets the opposite side at the distance `sin β / sin (β + θ)` and the
circle through the three vertices at the distance `sin (γ + θ) / sin γ`, so that the part of the
volume over this ray is
`½ (log |2 sin (γ + θ)| + log |2 sin (β + θ)| - log |2 sin θ| - log |2 sin (α - θ)|)`.

## Main results

* `Checks.IdealTetrahedronVolume.volume_idealTetrahedronOfAngles`
-/

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real

namespace Checks.IdealTetrahedronVolume

open Hyperbolic Real

variable {α β γ : ℝ}

/-! ### The angular density and its integral -/

/-- The part of the volume of the tetrahedron over the ray from `0` in the direction `θ`. -/
noncomputable def density (α β γ θ : ℝ) : ℝ :=
  1 / 2 * (log |2 * sin (γ + θ)| + log |2 * sin (β + θ)| - log |2 * sin θ| -
    log |2 * sin (α - θ)|)

/-- The function `θ ↦ log |2 sin (c + θ)|` is integrable on every interval. -/
theorem intervalIntegrable_log_add (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => log |2 * sin (c + θ)|) volume a b := by
  have h := (intervalIntegrable_log_abs_two_mul_sin (c + a) (c + b)).comp_add_left c
  simpa using h

/-- The function `θ ↦ log |2 sin (c - θ)|` is integrable on every interval. -/
theorem intervalIntegrable_log_sub (c a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => log |2 * sin (c - θ)|) volume a b := by
  have h := (intervalIntegrable_log_abs_two_mul_sin (c - a) (c - b)).comp_sub_left c
  simpa using h

/-- The angular density is integrable on every interval. -/
theorem intervalIntegrable_density (a b : ℝ) :
    IntervalIntegrable (density α β γ) volume a b :=
  ((((intervalIntegrable_log_add γ a b).add (intervalIntegrable_log_add β a b)).sub
    (intervalIntegrable_log_abs_two_mul_sin a b)).sub
      (intervalIntegrable_log_sub α a b)).const_mul _

/-- The angular density integrates to the sum of the values of the Lobachevsky function at the
three angles. -/
theorem integral_density (h : α + β + γ = π) :
    ∫ θ in (0 : ℝ)..α, density α β γ θ = lobachevsky α + lobachevsky β + lobachevsky γ := by
  have h1 : ∫ θ in (0 : ℝ)..α, log |2 * sin (γ + θ)| = lobachevsky γ + lobachevsky β := by
    rw [integral_comp_add_left (fun θ : ℝ => log |2 * sin θ|) γ,
      integral_log_abs_two_mul_sin_eq_sub, add_zero, show γ + α = -β + π by linarith,
      lobachevsky_add_pi, lobachevsky_neg, sub_neg_eq_add]
  have h2 : ∫ θ in (0 : ℝ)..α, log |2 * sin (β + θ)| = lobachevsky β + lobachevsky γ := by
    rw [integral_comp_add_left (fun θ : ℝ => log |2 * sin θ|) β,
      integral_log_abs_two_mul_sin_eq_sub, add_zero, show β + α = -γ + π by linarith,
      lobachevsky_add_pi, lobachevsky_neg, sub_neg_eq_add]
  have h3 : ∫ θ in (0 : ℝ)..α, log |2 * sin θ| = -lobachevsky α := by
    rw [integral_log_abs_two_mul_sin_eq_sub, lobachevsky_zero, zero_sub]
  have h4 : ∫ θ in (0 : ℝ)..α, log |2 * sin (α - θ)| = -lobachevsky α := by
    rw [integral_comp_sub_left (fun θ : ℝ => log |2 * sin θ|) α, sub_self, sub_zero, h3]
  have i1 := intervalIntegrable_log_add γ 0 α
  have i2 := intervalIntegrable_log_add β 0 α
  have i3 := intervalIntegrable_log_abs_two_mul_sin 0 α
  have i4 := intervalIntegrable_log_sub α 0 α
  unfold density
  rw [intervalIntegral.integral_const_mul, integral_sub ((i1.add i2).sub i3) i4,
    integral_sub (i1.add i2) i3, integral_add i1 i2, h1, h2, h3, h4]
  ring

/-! ### The radial integral -/

/-- The integral of `1 / (2 (L - r))` over `(0, R]` is `½ (log L - log (L - R))`, for
`0 ≤ R < L`. -/
theorem lintegral_Ioc_one_div {R L : ℝ} (h0 : 0 ≤ R) (h1 : R < L) :
    ∫⁻ r in Ioc 0 R, ENNReal.ofReal (1 / (2 * (L - r))) =
      ENNReal.ofReal (1 / 2 * (log L - log (L - R))) := by
  have hlt : ∀ x ∈ uIcc 0 R, 0 < L - x := fun x hx => by
    rw [uIcc_of_le h0] at hx
    linarith [hx.2]
  have hderiv : ∀ x ∈ uIcc 0 R, HasDerivAt (fun r : ℝ => -(1 / 2) * log (L - r))
      (1 / (2 * (L - x))) x := fun x hx => by
    have h := (((hasDerivAt_id x).const_sub L).log (hlt x hx).ne').const_mul (-(1 / 2) : ℝ)
    have e : 1 / (2 * (L - x)) = -(1 / 2) * (-1 / (L - id x)) := by
      have := (hlt x hx).ne'
      simp only [id]
      field_simp
    rw [e]
    exact h
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (2 * (L - x))) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have := hlt x hx
    positivity
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le h0] at hval
  have hpos : ∀ x ∈ Ioc 0 R, (0 : ℝ) ≤ 1 / (2 * (L - x)) := fun x hx => by
    have := hlt x (by rw [uIcc_of_le h0]; exact Ioc_subset_Icc_self hx)
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hint)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hpos)), hval]
  congr 1
  rw [sub_zero]
  ring

/-! ### The triangle seen from the vertex at infinity -/

/-- The triangle with vertices `0` and `1`, the angle `α` at `0` and the angle `β` at `1`, cut out
by its three sides. -/
def triangle (α β : ℝ) : Set ℂ :=
  {w | 0 ≤ w.im ∧ 0 ≤ w.re * sin α - w.im * cos α ∧ w.re * sin β + w.im * cos β ≤ sin β}

/-- The square of the height over `w` of the hemisphere through `0`, `1` and the third vertex of
the triangle. -/
noncomputable def heightSq (γ : ℝ) (w : ℂ) : ℝ :=
  w.re + w.im * (cos γ / sin γ) - Complex.normSq w

/-- The sine of an angle of a triangle from the sines and cosines of the two others. -/
theorem sin_eq_of_angles (h : α + β + γ = π) :
    sin γ = sin α * cos β + cos α * sin β := by
  rw [← sin_add, ← sin_pi_sub, show π - γ = α + β by linarith]

/-- With `K` the length of the side from `0` to the third vertex, a point of the triangle is
`a + b K e^{iα}` for nonnegative numbers `a` and `b` of sum at most one, and only such points
are. -/
theorem mem_triangle_iff (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {K : ℝ}
    (hK : K * sin γ = sin β) (w : ℂ) :
    w ∈ triangle α β ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1 - a - b ∧
      w.re = a + b * (K * cos α) ∧ w.im = b * (K * sin α) := by
  have sa : 0 < sin α := sin_pos_of_pos_of_lt_pi hα (by linarith)
  have sb : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hK0 : 0 < K := pos_of_mul_pos_left (hK ▸ sb) sc.le
  have e : sin γ = sin α * cos β + cos α * sin β := sin_eq_of_angles h
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨b, ky, hb⟩ : ∃ b, w.im = b * (K * sin α) ∧ 0 ≤ b :=
      ⟨w.im / (K * sin α), (div_mul_cancel₀ _ (by positivity)).symm, div_nonneg h1 (by positivity)⟩
    obtain ⟨a, kx⟩ : ∃ a, w.re = a + b * (K * cos α) := ⟨_, (sub_add_cancel _ _).symm⟩
    refine ⟨a, b, ?_, hb, ?_, kx, ky⟩
    · have : w.re * sin α - w.im * cos α = a * sin α := by
        rw [kx, ky]
        ring
      exact nonneg_of_mul_nonneg_left (this ▸ h2) sa
    · have : sin β - (w.re * sin β + w.im * cos β) = (1 - a - b) * sin β := by
        rw [kx, ky]
        linear_combination b * K * e - b * hK
      exact nonneg_of_mul_nonneg_left (this ▸ sub_nonneg.2 h3) sb
  · rintro ⟨a, b, ha, hb, hc, kx, ky⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [ky]
      positivity
    · have : w.re * sin α - w.im * cos α = a * sin α := by
        rw [kx, ky]
        ring
      rw [this]
      positivity
    · have : sin β - (w.re * sin β + w.im * cos β) = (1 - a - b) * sin β := by
        rw [kx, ky]
        linear_combination b * K * e - b * hK
      nlinarith [mul_nonneg hc sb.le]

/-- The height of the hemisphere over the point `a + b K e^{iα}`. -/
theorem heightSq_eq (hα : 0 < α) (hγ : 0 < γ) (hβ : 0 < β) (h : α + β + γ = π) {K a b : ℝ}
    (hK : K * sin γ = sin β) {w : ℂ} (kx : w.re = a + b * (K * cos α))
    (ky : w.im = b * (K * sin α)) :
    heightSq γ w = a + b * K ^ 2 - Complex.normSq w := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have e : sin β = sin α * cos γ + cos α * sin γ := sin_eq_of_angles (by linarith)
  have : w.im * (cos γ / sin γ) = b * (K ^ 2 - K * cos α) := by
    rw [ky, mul_div_assoc', div_eq_iff sc.ne']
    linear_combination -(b * K * e) - b * K * hK
  rw [heightSq, this, kx]
  ring

/-- The ideal tetrahedron `Δ(α, β, γ)` consists of the points over the triangle that are not below
the hemisphere. -/
theorem mem_idealTetrahedronOfAngles_iff (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) (p : UpperHalfSpace) :
    p ∈ idealTetrahedronOfAngles α β γ ↔
      p.z ∈ triangle α β ∧ heightSq γ p.z ≤ p.t ^ 2 := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  obtain ⟨K, hK, hKs⟩ : ∃ K, sin β / sin γ = K ∧ K * sin γ = sin β :=
    ⟨_, rfl, div_mul_cancel₀ _ sc.ne'⟩
  have hre : (angleVertex α β γ).re = K * cos α := by
    rw [angleVertex, hK, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (angleVertex α β γ).im = K * sin α := by
    rw [angleVertex, hK, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hn : Complex.normSq (angleVertex α β γ) = K ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    linear_combination K ^ 2 * sin_sq_add_cos_sq α
  rw [idealTetrahedronOfAngles, mem_idealSimplex_infty_iff, hn, map_zero, map_one,
    mem_triangle_iff hα hβ hγ h hKs]
  constructor
  · rintro ⟨w, hw, hw1, hz, hle⟩
    rw [Fin.sum_univ_three] at hw1
    have kx : p.z.re = w 1 + w 2 * (K * cos α) := by rw [hz]; simp [hre]
    have ky : p.z.im = w 2 * (K * sin α) := by rw [hz]; simp [him]
    refine ⟨⟨w 1, w 2, hw 1, hw 2, by linarith [hw 0], kx, ky⟩, ?_⟩
    rw [heightSq_eq hα hγ hβ h hKs kx ky]
    linarith
  · rintro ⟨⟨a, b, ha, hb, hc, kx, ky⟩, hle⟩
    rw [heightSq_eq hα hγ hβ h hKs kx ky] at hle
    refine ⟨![1 - a - b, a, b], ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      exacts [hc, ha, hb]
    · simp [Fin.sum_univ_three]
      ring
    · exact Complex.ext (by simp [hre, kx]) (by simp [him, ky])
    · simp
      linarith

/-- The hemisphere is over the triangle. -/
theorem heightSq_nonneg (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {w : ℂ}
    (hw : w ∈ triangle α β) : 0 ≤ heightSq γ w := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hKs : sin β / sin γ * sin γ = sin β := div_mul_cancel₀ _ sc.ne'
  obtain ⟨a, b, ha, hb, hc, kx, ky⟩ := (mem_triangle_iff hα hβ hγ h hKs w).1 hw
  rw [heightSq_eq hα hγ hβ h hKs kx ky, Complex.normSq_apply, kx, ky]
  have hK0 : 0 ≤ sin β / sin γ :=
    div_nonneg (sin_pos_of_pos_of_lt_pi hβ (by linarith)).le sc.le
  generalize sin β / sin γ = K at hK0
  have e : a + b * K ^ 2 - ((a + b * (K * cos α)) * (a + b * (K * cos α)) +
      b * (K * sin α) * (b * (K * sin α))) = a * (1 - a - b) + b * K ^ 2 * (1 - a - b) +
        a * b * ((1 - K) ^ 2 + 2 * K * (1 - cos α)) := by
    linear_combination -(b ^ 2 * K ^ 2) * sin_sq_add_cos_sq α
  rw [e]
  have := sub_nonneg.2 (cos_le_one α)
  positivity

/-! ### The volume as an integral over the triangle -/

/-- The triangle is measurable. -/
theorem measurableSet_triangle : MeasurableSet (triangle α β) := by
  have h : triangle α β = {w : ℂ | 0 ≤ w.im} ∩ ({w | 0 ≤ w.re * sin α - w.im * cos α} ∩
      {w | w.re * sin β + w.im * cos β ≤ sin β}) := rfl
  rw [h]
  refine (measurableSet_le measurable_const Complex.measurable_im).inter
    ((measurableSet_le measurable_const ?_).inter (measurableSet_le ?_ measurable_const))
  · exact (Complex.measurable_re.mul_const _).sub (Complex.measurable_im.mul_const _)
  · exact (Complex.measurable_re.mul_const _).add (Complex.measurable_im.mul_const _)

/-- The square of the height of the hemisphere is a measurable function. -/
theorem measurable_heightSq : Measurable (heightSq γ) :=
  (Complex.measurable_re.add (Complex.measurable_im.mul_const _)).sub
    Complex.continuous_normSq.measurable

/-- The points of the triangle that lie under the hemisphere: all but the three vertices. -/
def base (α β γ : ℝ) : Set ℂ :=
  triangle α β ∩ {w | 0 < heightSq γ w}

/-- The part of the triangle under the hemisphere is measurable. -/
theorem measurableSet_base : MeasurableSet (base α β γ) :=
  measurableSet_triangle.inter (measurableSet_lt measurable_const measurable_heightSq)

/-- The volume of the tetrahedron is the integral of `1 / (2 f²)` over the triangle, where `f` is
the height of the hemisphere. -/
theorem volume_eq_lintegral (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    volume (idealTetrahedronOfAngles α β γ) =
      ∫⁻ w in base α β γ, ENNReal.ofReal (1 / (2 * heightSq γ w)) := by
  set f : ℂ → ℝ := fun w => √(heightSq γ w)
  have hset : idealTetrahedronOfAngles α β γ =
      {p : UpperHalfSpace | p.z ∈ triangle α β ∧ heightSq γ p.z ≤ p.t ^ 2} :=
    Set.ext fun p => mem_idealTetrahedronOfAngles_iff hα hβ hγ h p
  set m : ℂ := ⟨1 / 2, cos γ / sin γ / 2⟩
  have hnull : volume (Metric.sphere m ‖m‖) = 0 := Measure.addHaar_sphere volume m ‖m‖
  have hsub1 : {p : UpperHalfSpace | p.z ∈ base α β γ ∧ f p.z ≤ p.t} ⊆
      idealTetrahedronOfAngles α β γ := by
    rw [hset]
    rintro p ⟨hz, ht⟩
    exact ⟨hz.1, (Real.sqrt_le_left p.t_pos.le).1 ht⟩
  have hsub2 : idealTetrahedronOfAngles α β γ ⊆
      {p : UpperHalfSpace | p.z ∈ base α β γ ∧ f p.z ≤ p.t} ∪
        {p : UpperHalfSpace | p.z ∈ Metric.sphere m ‖m‖} := by
    rw [hset]
    rintro p ⟨hz, ht⟩
    rcases (heightSq_nonneg hα hβ hγ h hz).lt_or_eq with h0 | h0
    · exact Or.inl ⟨⟨hz, h0⟩, (Real.sqrt_le_left p.t_pos.le).2 ht⟩
    · refine Or.inr ?_
      rw [mem_ofPred_eq, mem_sphere_iff_norm, Complex.norm_def, Complex.norm_def]
      congr 1
      rw [heightSq, Complex.normSq_apply] at h0
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, m]
      linear_combination h0
  have hvol : volume (idealTetrahedronOfAngles α β γ) =
      volume {p : UpperHalfSpace | p.z ∈ base α β γ ∧ f p.z ≤ p.t} := by
    refine le_antisymm ?_ (measure_mono hsub1)
    refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
    rw [UpperHalfSpace.volume_setOf_z_mem_eq_zero hnull, add_zero]
  rw [hvol, UpperHalfSpace.volume_setOf_mem_and_le measurableSet_base measurable_heightSq.sqrt
    fun w hw => Real.sqrt_pos.2 hw.2]
  refine setLIntegral_congr_fun measurableSet_base fun w hw => ?_
  rw [Real.sq_sqrt (le_of_lt hw.2)]

/-! ### Polar coordinates -/

/-- The distance from `0` to the opposite side and to the circle through the vertices, in the
direction `θ`. -/
theorem circle_sub_side (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) :
    sin (γ + θ) / sin γ - sin β / sin (β + θ) =
      sin θ * sin (α - θ) / (sin γ * sin (β + θ)) := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have sbt : 0 < sin (β + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : α - θ = π - (β + γ + θ) := by linarith
  rw [e, sin_pi_sub, div_sub_div _ _ sc.ne' sbt.ne']
  congr 1
  simp only [Real.sin_add, Real.cos_add]
  have hs := sin_sq_add_cos_sq θ
  linear_combination (sin β * sin γ) * hs

/-- The density is the value of the radial integral. -/
theorem density_eq (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) :
    density α β γ θ = 1 / 2 * (log (sin (γ + θ) / sin γ) -
      log (sin (γ + θ) / sin γ - sin β / sin (β + θ))) := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have sb : 0 < sin (β + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sg : 0 < sin (γ + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sa : 0 < sin (α - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [circle_sub_side hβ hγ h h0 h1, density, abs_of_pos (by positivity),
    abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity),
    log_mul two_ne_zero sg.ne', log_mul two_ne_zero sb.ne', log_mul two_ne_zero st.ne',
    log_mul two_ne_zero sa.ne',
    log_div sg.ne' sc.ne', log_div (by positivity) (by positivity), log_mul st.ne' sa.ne',
    log_mul sc.ne' sb.ne']
  ring

/-- Between the two sides at `0` the angular density is not negative. -/
theorem density_nonneg (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) : 0 ≤ density α β γ θ := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have s0 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sb : 0 < sin (β + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sa : 0 < sin (α - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < sin (γ + θ) / sin γ - sin β / sin (β + θ) := by
    rw [circle_sub_side hβ hγ h h0 h1]
    positivity
  rw [density_eq hβ hγ h h0 h1]
  have hR : 0 < sin β / sin (β + θ) := by positivity
  have := log_le_log hpos (by linarith : _ ≤ sin (γ + θ) / sin γ)
  linarith

/-- The point with the polar coordinates `(r, θ)`. -/
theorem re_im_polar (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = r * cos θ ∧
      ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * sin θ := by
  constructor <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The height of the hemisphere over the point with the polar coordinates `(r, θ)`. -/
theorem heightSq_polar (hγ : sin γ ≠ 0) (r θ : ℝ) :
    heightSq γ ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      r * (sin (γ + θ) / sin γ - r) := by
  obtain ⟨hx, hy⟩ := re_im_polar r θ
  rw [heightSq, Complex.normSq_apply, hx, hy, sin_add]
  field_simp
  linear_combination -(r ^ 2 * sin γ) * sin_sq_add_cos_sq θ

/-- In a direction between the sides at `0` the base reaches from `0` to the opposite side. -/
theorem polar_mem_base_iff (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∈ base α β γ ↔ r ≤ sin β / sin (β + θ) := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have sb : 0 < sin (β + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sa : 0 < sin (α - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨hx, hy⟩ := re_im_polar r θ
  have e3 : r * cos θ * sin β + r * sin θ * cos β = r * sin (β + θ) := by
    rw [sin_add]
    ring
  constructor
  · rintro ⟨⟨-, -, h3⟩, -⟩
    rw [hx, hy, e3] at h3
    exact (le_div_iff₀ sb).2 h3
  · intro hle
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hy]
      positivity
    · have : r * cos θ * sin α - r * sin θ * cos α = r * sin (α - θ) := by
        rw [sin_sub]
        ring
      rw [hx, hy, this]
      positivity
    · rw [hx, hy, e3]
      exact (le_div_iff₀ sb).1 hle
    · have hpos : 0 < sin (γ + θ) / sin γ - sin β / sin (β + θ) := by
        rw [circle_sub_side hβ hγ h h0 h1]
        positivity
      rw [mem_ofPred_eq, heightSq_polar sc.ne']
      exact mul_pos hr (by linarith)

/-- In every other direction, up to two of them, there are no points of the base. -/
theorem polar_notMem_base (hα : 0 < α) {θ : ℝ} (h0 : -π < θ) (h1 : θ < π)
    (h2 : θ ∉ Icc 0 α) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∉ base α β γ := by
  obtain ⟨hx, hy⟩ := re_im_polar r θ
  rintro ⟨⟨h3, h4, -⟩, -⟩
  rw [hy] at h3
  rw [hx, hy] at h4
  rcases lt_or_ge θ 0 with h5 | h5
  · have := sin_neg_of_neg_of_neg_pi_lt h5 h0
    nlinarith
  · have h6 : α < θ := not_le.1 fun h => h2 ⟨h5, h⟩
    have e : r * cos θ * sin α - r * sin θ * cos α = -(r * sin (θ - α)) := by
      rw [sin_sub]
      ring
    have := mul_pos hr (sin_pos_of_pos_of_lt_pi (sub_pos.2 h6) (by linarith))
    linarith

/-- The integral over the part of a ray inside the triangle. -/
theorem lintegral_ray (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < α) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (base α β γ).indicator
        (fun w : ℂ => ENNReal.ofReal (1 / (2 * heightSq γ w)))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      ENNReal.ofReal (density α β γ θ) := by
  have sc : 0 < sin γ := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have s0 : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have sb : 0 < sin (β + θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have st : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have sa : 0 < sin (α - θ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos : 0 < sin (γ + θ) / sin γ - sin β / sin (β + θ) := by
    rw [circle_sub_side hβ hγ h h0 h1]
    positivity
  have hR : 0 ≤ sin β / sin (β + θ) := by positivity
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * (base α β γ).indicator
        (fun w : ℂ => ENNReal.ofReal (1 / (2 * heightSq γ w)))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      (Ioc 0 (sin β / sin (β + θ))).indicator
        (fun r : ℝ => ENNReal.ofReal (1 / (2 * (sin (γ + θ) / sin γ - r)))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hrR : r ≤ sin β / sin (β + θ)
    · rw [indicator_of_mem ((polar_mem_base_iff hβ hγ h h0 h1 hr0).2 hrR),
        indicator_of_mem (show r ∈ Ioc 0 _ from ⟨hr0, hrR⟩), heightSq_polar sc.ne',
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      have : 0 < sin (γ + θ) / sin γ - r := by linarith
      generalize sin (γ + θ) / sin γ - r = x at this
      field_simp
    · rw [indicator_of_notMem fun hm => hrR ((polar_mem_base_iff hβ hγ h h0 h1 hr0).1 hm),
        indicator_of_notMem fun hm : r ∈ Ioc 0 _ => hrR hm.2, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_Ioc_one_div hR (by linarith),
    density_eq hβ hγ h h0 h1]

/-- The integral over the triangle is the sum of the three values of the Lobachevsky function. -/
theorem lintegral_base (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (h : α + β + γ = π) :
    ∫⁻ w in base α β γ, ENNReal.ofReal (1 / (2 * heightSq γ w)) =
      ENNReal.ofReal (lobachevsky α + lobachevsky β + lobachevsky γ) := by
  have hpi := Real.pi_pos
  set G : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (1 / (2 * heightSq γ w)) with hG
  have hGm : Measurable G := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.mul measurable_heightSq))
  have hFm : Measurable ((base α β γ).indicator G) := hGm.indicator measurableSet_base
  have hsymm : Measurable fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ) := by
    have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p
      exact Complex.polarCoord_symm_apply p
    rw [this]
    fun_prop
  have hKm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (base α β γ).indicator G (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hFm.comp hsymm)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← lintegral_indicator measurableSet_base, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable]
  have hae : ∀ᵐ θ ∂(volume.restrict (Ioo (-π) π)),
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • (base α β γ).indicator G
        (Complex.polarCoord.symm (r, θ))) =
      (Ioo 0 α).indicator (fun θ => ENNReal.ofReal (density α β γ θ)) θ := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume,
      (Set.countable_singleton α).ae_notMem volume] with θ hθ0 hθα hθ
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
    by_cases hm : θ ∈ Ioo 0 α
    · rw [indicator_of_mem hm, ← lintegral_ray hβ hγ h hm.1 hm.2]
    · rw [indicator_of_notMem hm]
      refine (setLIntegral_congr_fun (g := 0) measurableSet_Ioi fun r hr => ?_).trans lintegral_zero
      rw [indicator_of_notMem (polar_notMem_base hα hθ.1 hθ.2 (fun hI => hm
        ⟨lt_of_le_of_ne hI.1 (Ne.symm hθ0), lt_of_le_of_ne hI.2 hθα⟩) hr), mul_zero]
      rfl
  have hint : IntegrableOn (density α β γ) (Ioo 0 α) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hα.le).1 (intervalIntegrable_density 0 α)
  rw [lintegral_congr_ae hae, setLIntegral_indicator measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Ioo (by linarith) (by linarith)),
    ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun θ hθ => density_nonneg hβ hγ h hθ.1 hθ.2)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα.le, integral_density h]

/-- **The volume of an ideal tetrahedron.**  The ideal tetrahedron with the dihedral angles `α`,
`β`, `γ` has the hyperbolic volume `Λ(α) + Λ(β) + Λ(γ)`. -/
theorem volume_idealTetrahedronOfAngles (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) :
    volume (idealTetrahedronOfAngles α β γ) =
      ENNReal.ofReal (lobachevsky α + lobachevsky β + lobachevsky γ) := by
  rw [volume_eq_lintegral hα hβ hγ h, lintegral_base hα hβ hγ h]

end Checks.IdealTetrahedronVolume
