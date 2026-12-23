/-
The model neighbourhood of a basic clasper, laid closely around its two leaves and its edge.
-/
import Canon.Topology.Knot.Clasper.Basic

/-!
# A thin copy of the model of a basic clasper

The model neighbourhood of a basic clasper is a thick disc with two holes, much larger than the two
leaves and the edge in it.  Here it is mapped into a thin neighbourhood of them: everything outside
is squeezed, the first leaf becomes a thin ring, and the edge is made longer.  Maps of space that
are injective near such thin copies then give basic claspers whose neighbourhoods are disjoint
although their leaves are linked.

## Main definitions

* `ComplementaryLemmas.ThinClasper.thin K`: the map of the model, with an edge longer by `K`.

## Main results

* `ComplementaryLemmas.ThinClasper.thin_injOn`: it is injective on the model.
* `ComplementaryLemmas.ThinClasper.thin_image_leaf_zero`, `thin_image_leaf_one`, `thin_image_edge`: the
  images of the leaves and of the edge.
* `ComplementaryLemmas.ThinClasper.thin_bounds`: the image of the model is thin.
-/

noncomputable section

open Set

namespace ComplementaryLemmas.ThinClasper

/-! ### Squeezing the line -/

/-- The point of `[-a, a]` nearest to `x`. -/
def clamp (a x : ℝ) : ℝ := max (-a) (min a x)

/-- The line with everything outside `[-a, a]` squeezed to its hundredth part. -/
def squeeze (a x : ℝ) : ℝ := 99 / 100 * clamp a x + x / 100

/-- The nearest point grows with the point. -/
theorem clamp_mono (a : ℝ) : Monotone (clamp a) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

/-- A point of the interval is its own nearest point. -/
theorem clamp_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clamp a x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clamp, min_eq_right h2, max_eq_right h1]

/-- To the right of the interval the nearest point is its right end. -/
theorem clamp_of_le {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : clamp a x = a := by
  rw [clamp, min_eq_left h, max_eq_right (by linarith)]

/-- To the left of the interval the nearest point is its left end. -/
theorem clamp_of_le_neg {a x : ℝ} (ha : 0 ≤ a) (h : x ≤ -a) : clamp a x = -a := by
  rw [clamp, min_eq_right (by linarith), max_eq_left h]

/-- The nearest point lies in the interval. -/
theorem abs_clamp_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |clamp a x| ≤ a :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Squeezing keeps the order of the line. -/
theorem squeeze_strictMono (a : ℝ) : StrictMono (squeeze a) := fun x y h => by
  have := clamp_mono a h.le
  unfold squeeze
  linarith

/-- Nothing is squeezed in the interval. -/
theorem squeeze_of_abs_le {a x : ℝ} (h : |x| ≤ a) : squeeze a x = x := by
  rw [squeeze, clamp_of_abs_le h]
  ring

/-- What is squeezed stays close to the interval. -/
theorem abs_squeeze_le {a b x : ℝ} (ha : 0 ≤ a) (h : |x| ≤ b) : |squeeze a x| ≤ a + b / 100 := by
  have h1 := abs_le.1 (abs_clamp_le ha x)
  have h2 := abs_le.1 h
  exact abs_le.2 ⟨by unfold squeeze; linarith, by unfold squeeze; linarith⟩

/-- What lies outside the interval stays outside. -/
theorem le_abs_squeeze {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ |x|) : a ≤ |squeeze a x| := by
  rcases le_abs.1 h with h | h
  · refine le_abs.2 (.inl ?_)
    rw [squeeze, clamp_of_le ha h]
    linarith
  · refine le_abs.2 (.inr ?_)
    rw [squeeze, clamp_of_le_neg ha (by linarith)]
    linarith

/-! ### The thin copy -/

/-- The half-width, over the point `x` of the axis, of a region around the leaves and the edge. -/
def width (x : ℝ) : ℝ := max (1 / 4) (min 1 (2 * |x| - 1))

/-- The region is at most as wide as the leaves. -/
theorem width_le_one (x : ℝ) : width x ≤ 1 := max_le (by norm_num) (min_le_left _ _)

/-- The region is at least as wide as the edge. -/
theorem quarter_le_width (x : ℝ) : 1 / 4 ≤ width x := le_max_left _ _

/-- The region has full width around the leaves. -/
theorem width_of_one_le {x : ℝ} (h : 1 ≤ |x|) : width x = 1 := by
  rw [width, min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The region is as narrow as the edge in the middle. -/
theorem width_of_le_half {x : ℝ} (h : |x| ≤ 1 / 2) : width x = 1 / 4 := by
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The squeezed point, seen from the centre of the first leaf, along the edge. -/
def along (w : ℂ) : ℝ := squeeze 3 w.re + 2

/-- The squeezed point, across the edge. -/
def across (w : ℂ) : ℝ := squeeze (width w.re) w.im

/-- The distance of the squeezed point from the centre of the first leaf. -/
def radius (w : ℂ) : ℝ := √(along w ^ 2 + across w ^ 2)

/-- The factor which makes the first leaf a thin ring. -/
def factor (ρ : ℝ) : ℝ := max 1 (4 / (5 * max (1 / 4) ρ) + 1 / 5)

/-- Outside the first leaf the factor is `1`. -/
theorem factor_of_one_le {ρ : ℝ} (h : 1 ≤ ρ) : factor ρ = 1 := by
  rw [factor, max_eq_right (by linarith : 1 / 4 ≤ ρ), max_eq_left]
  have : 4 / (5 * ρ) ≤ 4 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith

/-- In the first leaf the factor moves the point towards the rim. -/
theorem mul_factor {ρ : ℝ} (h : 1 / 4 ≤ ρ) (h1 : ρ ≤ 1) : factor ρ * ρ = 4 / 5 + ρ / 5 := by
  have h0 : 0 < ρ := by linarith
  have : 4 / 5 ≤ 4 / (5 * ρ) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [factor, max_eq_right h, max_eq_right (by linarith)]
  field_simp

/-- The factor never moves a point towards the centre. -/
theorem one_le_factor (ρ : ℝ) : 1 ≤ factor ρ := le_max_left _ _

/-- The model of a basic clasper laid closely around its leaves and its edge.  The coordinates are
seen from the centre of the first leaf: along the edge, across it, and across the surface.  The
edge is longer than in the model by `K`. -/
def thin (K : ℝ) (p : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  (factor (radius p.1) * along p.1 + K * (clamp (1 / 2) (squeeze 3 p.1.re) + 1 / 2),
    factor (radius p.1) * across p.1, p.2 / 100)

/-- The thin copy depends continuously on the point of the model. -/
theorem continuous_thin (K : ℝ) : Continuous (thin K) := by
  have hs : Continuous fun p : ℂ × ℝ => squeeze 3 p.1.re := by
    unfold squeeze clamp
    fun_prop
  have ha : Continuous fun p : ℂ × ℝ => along p.1 := hs.add continuous_const
  have hb : Continuous fun p : ℂ × ℝ => across p.1 := by
    unfold across squeeze clamp width
    fun_prop
  have hr : Continuous fun p : ℂ × ℝ => radius p.1 := by
    unfold radius
    fun_prop
  have hf : Continuous fun p : ℂ × ℝ => factor (radius p.1) := by
    unfold factor
    refine continuous_const.max (Continuous.add (continuous_const.div (by fun_prop) fun p => ?_)
      continuous_const)
    have := le_max_left (1 / 4) (radius p.1)
    intro h
    linarith
  unfold thin
  have hc : Continuous fun p : ℂ × ℝ => clamp (1 / 2) (squeeze 3 p.1.re) := by
    unfold clamp
    fun_prop
  fun_prop

/-! ### The thin copy is embedded -/

/-- The square of the distance of a point of the plane from the origin. -/
theorem norm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A distance is not negative. -/
theorem radius_nonneg (w : ℂ) : 0 ≤ radius w := Real.sqrt_nonneg _

/-- The square of the distance of the squeezed point from the centre of the first leaf. -/
theorem radius_sq (w : ℂ) : radius w ^ 2 = along w ^ 2 + across w ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The squeezed points of the model stay away from the centre of the first leaf. -/
theorem quarter_le_radius {w : ℂ} (h : 1 / 4 ≤ ‖w + 2‖) : 1 / 4 ≤ radius w := by
  have hr := radius_sq w
  have h0 := radius_nonneg w
  by_contra hlt
  have hlt' : radius w < 1 / 4 := not_le.1 hlt
  have h1 : along w ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (across w)]
  have h2 : across w ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (along w)]
  have hre : |w.re| ≤ 3 := by
    by_contra hx
    rcases le_abs.1 (le_abs_squeeze (by norm_num : (0 : ℝ) ≤ 3) (not_le.1 hx).le) with h3 | h3
    · unfold along at h1
      nlinarith
    · unfold along at h1
      nlinarith
  have him : |w.im| ≤ width w.re := by
    by_contra hx
    have h3 := le_abs_squeeze (by linarith [quarter_le_width w.re] : 0 ≤ width w.re)
      (not_le.1 hx).le
    have h4 : 1 / 4 ≤ |across w| := (quarter_le_width _).trans h3
    nlinarith [sq_abs (across w), abs_nonneg (across w)]
  have ha : along w = w.re + 2 := by rw [along, squeeze_of_abs_le hre]
  have hb : across w = w.im := squeeze_of_abs_le him
  have hn := norm_sq (w + 2)
  simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, add_zero] at hn
  rw [ha, hb] at hr
  nlinarith [norm_nonneg (w + 2)]

/-- The squeezed point is known by its distances along and across the edge. -/
theorem eq_of_along_across {w w' : ℂ} (h : along w = along w') (h' : across w = across w') :
    w = w' := by
  have hre : w.re = w'.re := (squeeze_strictMono 3).injective (add_right_cancel h)
  unfold across at h'
  rw [hre] at h'
  exact Complex.ext hre ((squeeze_strictMono _).injective h')

/-- How much a point of the edge is moved forward when the edge is made longer by `1`. -/
def forward (a : ℝ) : ℝ := clamp (1 / 2) (a - 2) + 1 / 2

/-- Later points of the edge are moved further. -/
theorem forward_mono : Monotone forward := fun _ _ h =>
  add_le_add_left (clamp_mono _ (sub_le_sub_right h 2)) _

/-- No point of the edge is moved back. -/
theorem forward_nonneg (a : ℝ) : 0 ≤ forward a := by
  have := (abs_le.1 (abs_clamp_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (a - 2))).1
  unfold forward
  linarith

/-- The beginning of the edge is not moved. -/
theorem forward_eq_zero {a : ℝ} (h : a ≤ 3 / 2) : forward a = 0 := by
  rw [forward, clamp_of_le_neg (by norm_num) (by linarith)]
  norm_num

/-- The end of the edge is moved by the full length. -/
theorem forward_eq_one {a : ℝ} (h : 5 / 2 ≤ a) : forward a = 1 := by
  rw [forward, clamp_of_le (by norm_num) (by linarith)]
  norm_num

/-- The first coordinate of the thin copy. -/
theorem thin_fst (K : ℝ) (p : ℂ × ℝ) :
    (thin K p).1 = factor (radius p.1) * along p.1 + K * forward (along p.1) := by
  rw [thin, forward, along, add_sub_cancel_right]

/-- Near the first leaf the distance from its centre is a function of the distance before. -/
theorem thin_of_radius_le {K : ℝ} {p : ℂ × ℝ} (h : radius p.1 ≤ 1) :
    thin K p = (factor (radius p.1) * along p.1, factor (radius p.1) * across p.1, p.2 / 100) := by
  have h1 := radius_sq p.1
  have h2 := radius_nonneg p.1
  have ha : along p.1 ≤ 3 / 2 := by nlinarith [sq_nonneg (across p.1)]
  refine Prod.ext ?_ rfl
  rw [thin_fst, forward_eq_zero ha, mul_zero, add_zero]

/-- Away from the first leaf the points are moved along the edge only. -/
theorem thin_of_le_radius {K : ℝ} {p : ℂ × ℝ} (h : 1 ≤ radius p.1) :
    thin K p = (along p.1 + K * forward (along p.1), across p.1, p.2 / 100) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [thin_fst, factor_of_one_le h, one_mul]
  · show factor (radius p.1) * across p.1 = _
    rw [factor_of_one_le h, one_mul]

/-- The distance of a point of the thin copy from the centre of the first leaf. -/
theorem thin_sq_of_radius_le {K : ℝ} {p : ℂ × ℝ} (h : 1 / 4 ≤ ‖p.1 + 2‖) (h1 : radius p.1 ≤ 1) :
    (thin K p).1 ^ 2 + (thin K p).2.1 ^ 2 = (4 / 5 + radius p.1 / 5) ^ 2 := by
  rw [thin_of_radius_le h1, ← mul_factor (quarter_le_radius h) h1, mul_pow (factor _) (radius _),
    radius_sq]
  ring

/-- Points outside the first leaf stay outside it. -/
theorem one_le_thin_sq {K : ℝ} (hK : 0 ≤ K) {p : ℂ × ℝ} (h1 : 1 ≤ radius p.1) :
    1 ≤ (thin K p).1 ^ 2 + (thin K p).2.1 ^ 2 := by
  have h2 := radius_sq p.1
  rw [thin_of_le_radius h1]
  rcases le_or_gt (along p.1) (3 / 2) with ha | ha
  · rw [forward_eq_zero ha]
    nlinarith
  · have := mul_nonneg hK (forward_nonneg (along p.1))
    nlinarith [sq_nonneg (across p.1)]

/-- The thin copy of the model is embedded. -/
theorem thin_injOn {K : ℝ} (hK : 0 ≤ K) : InjOn (thin K) BasicClasper.model := by
  intro p hp q hq h
  have c0 : BasicClasper.center 0 = -2 := rfl
  have hp1 : 1 / 4 ≤ ‖p.1 + 2‖ := by simpa [c0] using hp.2.1
  have hq1 : 1 / 4 ≤ ‖q.1 + 2‖ := by simpa [c0] using hq.2.1
  have h3 : p.2 = q.2 := by
    have h3 : p.2 / 100 = q.2 / 100 := congrArg (fun v => v.2.2) h
    linarith
  have key : along p.1 = along q.1 ∧ across p.1 = across q.1 := by
    have hs := congrArg (fun v : ℝ × ℝ × ℝ => v.1 ^ 2 + v.2.1 ^ 2) h
    have hpr := quarter_le_radius hp1
    have hqr := quarter_le_radius hq1
    by_cases h4 : 1 ≤ radius p.1 ∧ 1 ≤ radius q.1
    · rw [thin_of_le_radius h4.1, thin_of_le_radius h4.2] at h
      refine ⟨?_, congrArg (fun v => v.2.1) h⟩
      have h6 : along p.1 + K * forward (along p.1) = along q.1 + K * forward (along q.1) :=
        congrArg Prod.fst h
      have hmono : StrictMono fun a => a + K * forward a := fun a b hab =>
        add_lt_add_of_lt_of_le hab (mul_le_mul_of_nonneg_left (forward_mono hab.le) hK)
      exact hmono.injective h6
    · have h5 : radius p.1 ≤ 1 ∧ radius q.1 ≤ 1 := by
        by_contra h5
        rcases not_and_or.1 h5 with h5 | h5
        · have h6 : radius q.1 < 1 := by
            by_contra h6
            exact h4 ⟨(not_le.1 h5).le, not_lt.1 h6⟩
          have h7 := one_le_thin_sq hK (not_le.1 h5).le
          have h8 := thin_sq_of_radius_le (K := K) hq1 h6.le
          nlinarith
        · have h6 : radius p.1 < 1 := by
            by_contra h6
            exact h4 ⟨not_lt.1 h6, (not_le.1 h5).le⟩
          have h7 := one_le_thin_sq hK (not_le.1 h5).le
          have h8 := thin_sq_of_radius_le (K := K) hp1 h6.le
          nlinarith
      have h6 : radius p.1 = radius q.1 := by
        rw [thin_sq_of_radius_le hp1 h5.1, thin_sq_of_radius_le hq1 h5.2] at hs
        have := (sq_eq_sq₀ (by linarith) (by linarith)).1 hs
        linarith
      rw [thin_of_radius_le h5.1, thin_of_radius_le h5.2, h6] at h
      have h9 : factor (radius q.1) ≠ 0 := by linarith [one_le_factor (radius q.1)]
      exact ⟨mul_left_cancel₀ h9 (congrArg Prod.fst h),
        mul_left_cancel₀ h9 (congrArg (fun v => v.2.1) h)⟩
  exact Prod.ext (eq_of_along_across key.1 key.2) h3

/-! ### The leaves and the edge of the thin copy -/

/-- Around the leaves and the edge nothing is squeezed. -/
theorem along_across_of_le {w : ℂ} (h : |w.re| ≤ 3) (h' : |w.im| ≤ width w.re) :
    along w = w.re + 2 ∧ across w = w.im ∧ radius w = ‖w + 2‖ := by
  have ha : along w = w.re + 2 := by rw [along, squeeze_of_abs_le h]
  have hb : across w = w.im := squeeze_of_abs_le h'
  refine ⟨ha, hb, ?_⟩
  rw [radius, ha, hb, Complex.norm_eq_sqrt_sq_add_sq]
  simp

/-- The first leaf becomes a thin ring. -/
theorem thin_image_leaf_zero (K : ℝ) : thin K '' BasicClasper.modelLeaf 0 =
    {v | v.2.2 = 0 ∧ 81 / 100 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ v.1 ^ 2 + v.2.1 ^ 2 ≤ 1} := by
  have c0 : BasicClasper.center 0 = -2 := rfl
  have hid : ∀ w : ℂ, ‖w + 2‖ ≤ 1 → along w = w.re + 2 ∧ across w = w.im ∧ radius w = ‖w + 2‖ := by
    intro w hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (w + 2)).trans hw)
    have h2 := (Complex.abs_im_le_norm (w + 2)).trans hw
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, add_zero]
      at h1 h2
    refine along_across_of_le (abs_le.2 ⟨by linarith, by linarith⟩) ?_
    rwa [width_of_one_le (le_abs.2 (.inr (by linarith)))]
  ext v
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    rw [c0, sub_neg_eq_add] at h1 h2
    obtain ⟨-, -, hr⟩ := hid p.1 h2
    refine ⟨by show p.2 / 100 = 0; rw [h3, zero_div], ?_⟩
    rw [thin_sq_of_radius_le (by linarith) (hr ▸ h2), hr]
    constructor <;> nlinarith
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 :=
      ⟨√(v.1 ^ 2 + v.2.1 ^ 2), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
    have hr1 : 9 / 10 ≤ r := by nlinarith
    have hr2 : r ≤ 1 := by nlinarith
    have hrne : r ≠ 0 := by linarith
    set w : ℂ := -2 + ⟨(5 * r - 4) / r * v.1, (5 * r - 4) / r * v.2.1⟩ with hw
    have hn : ‖w + 2‖ = 5 * r - 4 := by
      have h3 : ‖w + 2‖ ^ 2 = (5 * r - 4) ^ 2 := by
        rw [norm_sq, hw]
        simp only [neg_add_cancel_comm]
        rw [mul_pow, mul_pow, ← mul_add, ← hr, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hrne)]
      exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 h3
    obtain ⟨ha, hb, hρ⟩ := hid w (by linarith)
    refine ⟨(w, 0), ⟨by rw [c0, sub_neg_eq_add, hn]; linarith,
      by rw [c0, sub_neg_eq_add, hn]; linarith, rfl⟩, ?_⟩
    have hf : factor (radius w) * (5 * r - 4) = r := by
      have := mul_factor (ρ := radius w) (by linarith) (by linarith)
      rw [hρ, hn] at this ⊢
      linarith
    have hf' : factor (radius w) * ((5 * r - 4) / r) = 1 := by
      rw [← mul_div_assoc, hf, div_self hrne]
    rw [thin_of_radius_le (by show radius w ≤ 1; linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show factor (radius w) * along w = v.1
      rw [ha, hw]
      simp
      rw [← mul_assoc, hf', one_mul]
    · show factor (radius w) * across w = v.2.1
      rw [hb, hw]
      simp
      rw [← mul_assoc, hf', one_mul]
    · show (0 : ℝ) / 100 = v.2.2
      rw [h0, zero_div]

/-- The second leaf is moved along the edge. -/
theorem thin_image_leaf_one (K : ℝ) : thin K '' BasicClasper.modelLeaf 1 =
    {v | v.2.2 = 0 ∧ 1 / 4 ≤ (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2 ∧
      (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2 ≤ 1} := by
  have c1 : BasicClasper.center 1 = 2 := rfl
  have key : ∀ w : ℂ, ‖w - 2‖ ≤ 1 → thin K (w, 0) = (w.re + 2 + K, w.im, 0) := by
    intro w hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (w - 2)).trans hw)
    have h2 := (Complex.abs_im_le_norm (w - 2)).trans hw
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero]
      at h1 h2
    obtain ⟨ha, hb, hr⟩ := along_across_of_le (w := w) (abs_le.2 ⟨by linarith, by linarith⟩)
      (by rwa [width_of_one_le (le_abs.2 (.inl (by linarith)))])
    have h3 := (le_abs_self _).trans (Complex.abs_re_le_norm (w + 2))
    simp only [Complex.add_re, Complex.re_ofNat] at h3
    rw [thin_of_le_radius (by show 1 ≤ radius w; linarith), forward_eq_one (by
      show 5 / 2 ≤ along w; linarith), mul_one]
    exact Prod.ext (by show along w + K = _; rw [ha]) (Prod.ext hb (zero_div _))
  ext v
  constructor
  · rintro ⟨⟨w, t⟩, ⟨h1, h2, rfl⟩, rfl⟩
    rw [c1] at h1 h2
    rw [key w h2]
    refine ⟨rfl, ?_⟩
    have h3 := norm_sq (w - 2)
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h3
    have h4 : w.re + 2 + K - (4 + K) = w.re - 2 := by ring
    simp only [h4]
    rw [← h3]
    constructor <;> nlinarith [norm_nonneg (w - 2)]
  · rintro ⟨h0, h1, h2⟩
    set w : ℂ := ⟨v.1 - 2 - K, v.2.1⟩ with hw
    have h3 := norm_sq (w - 2)
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero, hw]
      at h3
    have h4 : v.1 - 2 - K - 2 = v.1 - (4 + K) := by ring
    rw [h4] at h3
    have h5 : ‖w - 2‖ ≤ 1 := by nlinarith [norm_nonneg (w - 2)]
    refine ⟨(w, 0), ⟨?_, ?_, rfl⟩, ?_⟩
    · rw [c1]
      nlinarith [norm_nonneg (w - 2)]
    · rwa [c1]
    · rw [key w h5]
      exact Prod.ext (by show v.1 - 2 - K + 2 + K = v.1; ring) (Prod.ext rfl h0.symm)

/-- The edge is a strip between the two leaves. -/
theorem thin_image_edge {K : ℝ} (hK : 0 ≤ K) : thin K '' BasicClasper.modelEdge =
    {v | v.2.2 = 0 ∧ |v.2.1| ≤ 1 / 4 ∧ 1 / 2 ≤ v.1 ∧ v.1 ≤ 7 / 2 + K ∧
      1 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ 1 ≤ (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2} := by
  have c0 : BasicClasper.center 0 = -2 := rfl
  have c1 : BasicClasper.center 1 = 2 := rfl
  have key : ∀ w : ℂ, |w.im| ≤ 1 / 4 → |w.re| ≤ 3 / 2 → 1 ≤ ‖w + 2‖ →
      thin K (w, 0) = (w.re + 2 + K * forward (w.re + 2), w.im, 0) := by
    intro w h1 h2 h3
    obtain ⟨ha, hb, hr⟩ := along_across_of_le (w := w) (by linarith)
      (h1.trans (quarter_le_width _))
    rw [thin_of_le_radius (by show 1 ≤ radius w; rwa [hr])]
    exact Prod.ext (by show along w + K * forward (along w) = _; rw [ha])
      (Prod.ext hb (zero_div _))
  have hf1 : ∀ a, forward a ≤ 1 := fun a => by
    have := (abs_le.1 (abs_clamp_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (a - 2))).2
    unfold forward
    linarith
  ext v
  constructor
  · rintro ⟨⟨w, t⟩, ⟨h1, h2, h3, h4, rfl⟩, rfl⟩
    rw [c0, sub_neg_eq_add] at h3
    rw [c1] at h4
    have h5 := abs_le.1 h2
    have h6 := norm_sq (w + 2)
    have h7 := norm_sq (w - 2)
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, sub_zero, add_zero] at h6 h7
    have h8 := mul_nonneg hK (forward_nonneg (w.re + 2))
    have h9 := mul_le_mul_of_nonneg_left (hf1 (w.re + 2)) hK
    simp only at h1 h2 h3 h4
    rw [key w h1 h2 h3]
    refine ⟨rfl, h1, by show 1 / 2 ≤ w.re + 2 + _; linarith, by
      show w.re + 2 + _ ≤ _; linarith, ?_, ?_⟩
    · show 1 ≤ (w.re + 2 + K * forward (w.re + 2)) ^ 2 + w.im ^ 2
      nlinarith
    · show 1 ≤ (w.re + 2 + K * forward (w.re + 2) - (4 + K)) ^ 2 + w.im ^ 2
      rcases le_or_gt (5 / 2) (w.re + 2) with ha | ha
      · rw [forward_eq_one ha]
        have : w.re + 2 + K * 1 - (4 + K) = w.re - 2 := by ring
        rw [this]
        nlinarith
      · nlinarith [sq_nonneg w.im]
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hc : Continuous fun a => a + K * forward a := by
      unfold forward clamp
      fun_prop
    obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ : v.1 ∈ (fun a => a + K * forward a) '' Icc (1 / 2) (7 / 2) := by
      refine intermediate_value_Icc (by norm_num) hc.continuousOn ⟨?_, ?_⟩
      · show 1 / 2 + K * forward (1 / 2) ≤ v.1
        rw [forward_eq_zero (by norm_num)]
        linarith
      · show v.1 ≤ 7 / 2 + K * forward (7 / 2)
        rw [forward_eq_one (by norm_num)]
        linarith
    have ha : a + K * forward a = v.1 := ha
    set w : ℂ := ⟨a - 2, v.2.1⟩ with hw
    have h6 := norm_sq (w + 2)
    have h7 := norm_sq (w - 2)
    have e1 : a - 2 + 2 = a := by ring
    have e2 : a - 2 - 2 = a - 4 := by ring
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, sub_zero, add_zero, hw, e1, e2] at h6 h7
    have h8 : 1 ≤ ‖w + 2‖ := by
      rcases le_or_gt a (3 / 2) with hb | hb
      · rw [forward_eq_zero hb] at ha
        have : v.1 = a := by linarith
        rw [this] at h4
        nlinarith [norm_nonneg (w + 2)]
      · nlinarith [norm_nonneg (w + 2), sq_nonneg v.2.1]
    have h9 : 1 ≤ ‖w - 2‖ := by
      rcases le_or_gt (5 / 2) a with hb | hb
      · rw [forward_eq_one hb] at ha
        have : v.1 - (4 + K) = a - 4 := by linarith
        rw [this] at h5
        nlinarith [norm_nonneg (w - 2)]
      · nlinarith [norm_nonneg (w - 2), sq_nonneg v.2.1]
    have h10 : |w.re| ≤ 3 / 2 := abs_le.2 ⟨by show _ ≤ a - 2; linarith, by show a - 2 ≤ _; linarith⟩
    refine ⟨(w, 0), ⟨h1, h10, by rwa [c0, sub_neg_eq_add], by rwa [c1], rfl⟩, ?_⟩
    rw [key w h1 h10 h8]
    refine Prod.ext ?_ (Prod.ext rfl h0.symm)
    show a - 2 + 2 + K * forward (a - 2 + 2) = v.1
    rw [e1, ha]

/-! ### The thin copy is thin -/

/-- The thin copy of the model lies in a slab of height `1 / 50`, outside a disc about the centre of
the first leaf, between `-21 / 20` and `K + 101 / 20` along the edge, at most `21 / 20` across it,
and at most `3 / 10` across it in the middle of the edge. -/
theorem thin_bounds {K : ℝ} (hK : 0 ≤ K) {p : ℂ × ℝ} (hp : p ∈ BasicClasper.model) :
    |(thin K p).2.2| ≤ 1 / 100 ∧ (17 / 20) ^ 2 ≤ (thin K p).1 ^ 2 + (thin K p).2.1 ^ 2 ∧
      -(21 / 20) ≤ (thin K p).1 ∧ (thin K p).1 ≤ 101 / 20 + K ∧ |(thin K p).2.1| ≤ 21 / 20 ∧
      (3 / 2 ≤ (thin K p).1 → (thin K p).1 ≤ 5 / 2 + K → |(thin K p).2.1| ≤ 3 / 10) := by
  have c0 : BasicClasper.center 0 = -2 := rfl
  have hp1 : 1 / 4 ≤ ‖p.1 + 2‖ := by simpa [c0] using hp.2.1
  have hre := (Complex.abs_re_le_norm p.1).trans hp.1
  have him := (Complex.abs_im_le_norm p.1).trans hp.1
  have hx := abs_le.1 (abs_squeeze_le (by norm_num : (0 : ℝ) ≤ 3) hre)
  have hw := width_le_one p.1.re
  have hw' := quarter_le_width p.1.re
  have hy : |across p.1| ≤ width p.1.re + 5 / 100 := abs_squeeze_le (by linarith) him
  have hr := quarter_le_radius hp1
  refine ⟨?_, ?_⟩
  · show |p.2 / 100| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    linarith [hp.2.2.2]
  rcases le_total (radius p.1) 1 with h1 | h1
  · have h2 := thin_sq_of_radius_le (K := K) hp1 h1
    have h3 : (4 / 5 + radius p.1 / 5) ^ 2 ≤ 1 := by nlinarith
    have h4 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (thin K p).2.1] :
      (thin K p).1 ^ 2 ≤ 1 ^ 2) zero_le_one
    have h5 : |(thin K p).2.1| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (thin K p).1] :
      (thin K p).2.1 ^ 2 ≤ 1 ^ 2) zero_le_one
    refine ⟨by rw [h2]; nlinarith, by linarith, by linarith, by linarith, fun h6 _ => ?_⟩
    linarith
  · have h2 := one_le_thin_sq hK h1
    have h3 := forward_nonneg (along p.1)
    have h4 := mul_nonneg hK h3
    have h5 : forward (along p.1) ≤ 1 := by
      have := (abs_le.1 (abs_clamp_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (along p.1 - 2))).2
      unfold forward
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 hK
    have ha : along p.1 = squeeze 3 p.1.re + 2 := rfl
    rw [thin_of_le_radius h1] at h2 ⊢
    refine ⟨le_trans (by norm_num) h2, by show _ ≤ along p.1 + _; linarith,
      by show along p.1 + _ ≤ _; linarith, by show |across p.1| ≤ _; linarith, fun h7 h8 => ?_⟩
    have h7 : 3 / 2 ≤ along p.1 + K * forward (along p.1) := h7
    have h8 : along p.1 + K * forward (along p.1) ≤ 5 / 2 + K := h8
    show |across p.1| ≤ 3 / 10
    have h9 : 3 / 2 ≤ along p.1 := by
      by_contra h9
      rw [forward_eq_zero (not_le.1 h9).le] at h7
      linarith
    have h10 : along p.1 ≤ 5 / 2 := by
      by_contra h10
      rw [forward_eq_one (not_le.1 h10).le] at h8
      linarith
    have h11 : |p.1.re| ≤ 3 := by
      by_contra h11
      have := le_abs_squeeze (by norm_num : (0 : ℝ) ≤ 3) (not_le.1 h11).le
      rcases le_abs.1 this with h12 | h12 <;> linarith
    rw [squeeze_of_abs_le h11] at ha
    rw [width_of_le_half (abs_le.2 ⟨by linarith, by linarith⟩)] at hy
    linarith

/-- Near the far end of the model the thin copy is affine. -/
theorem thin_far (K : ℝ) {w : ℂ} (t : ℝ) (h1 : 3 ≤ w.re) (h2 : |w.im| ≤ 1) :
    thin K (w, t) = (497 / 100 + K + w.re / 100, w.im, t / 100) := by
  have ha : along w = 497 / 100 + w.re / 100 := by
    rw [along, squeeze, clamp_of_le (by norm_num) h1]
    ring
  have hb : across w = w.im := by
    rw [across, squeeze_of_abs_le]
    rwa [width_of_one_le (le_abs.2 (.inl (by linarith)))]
  have hr : 1 ≤ radius w := by
    have := radius_sq w
    nlinarith [radius_nonneg w, sq_nonneg (across w)]
  rw [thin_of_le_radius hr, forward_eq_one (by show 5 / 2 ≤ along w; linarith), mul_one]
  refine Prod.ext ?_ (Prod.ext hb rfl)
  show along w + K = _
  rw [ha]
  ring

/-- On the small cube of the model the thin copy is affine. -/
theorem thin_modelChart (K : ℝ) (q : SkeinCube) : thin K (BasicClasper.modelChart q) =
    (501 / 100 + K + (q : ℝ × ℝ × ℝ).1 / 1000, (q : ℝ × ℝ × ℝ).2.1 / 10,
      (q : ℝ × ℝ × ℝ).2.2 / 1000) := by
  obtain ⟨⟨a, b, c⟩, ⟨h1, h2, h3⟩, h4, h5, h6⟩ := q
  have h1 : -1 ≤ a := h1
  have h2 : -1 ≤ b := h2
  have h4 : a ≤ 1 := h4
  have h5 : b ≤ 1 := h5
  have hre : (((4 + a / 10 : ℝ) : ℂ) + ((b / 10 : ℝ) : ℂ) * Complex.I).re = 4 + a / 10 := by simp
  have him : (((4 + a / 10 : ℝ) : ℂ) + ((b / 10 : ℝ) : ℂ) * Complex.I).im = b / 10 := by simp
  refine (thin_far K (c / 10) (by rw [hre]; linarith)
    (by rw [him]; exact abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
  rw [hre, him]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show 497 / 100 + K + (4 + a / 10) / 100 = 501 / 100 + K + a / 1000
    ring
  · show c / 10 / 100 = c / 1000
    ring

end ComplementaryLemmas.ThinClasper
