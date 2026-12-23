/-
A zigzag is put into a string of a plane curve.
-/
import Canon.Lemmas.AnnularIsotopy.Zigzag
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.LocalCurves

/-!
# Putting a zigzag into a string

Near a point of a plane curve that is the graph of a function over the vertical axis, the points of
the curve are moved on straight segments such that the curve gets a zigzag there.  First the string
leans to one side; then its points change their heights.  At no time two points meet.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.ZigzagPlace`: a place on a curve for a zigzag.
* `ComparisonTheorems.AnnularIsotopy.ZigzagPlace.map`: the final positions of the points of the curve.
-/

open Set Filter PlanarAlgebra IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The points where the height of a string that gets a zigzag takes the same value. -/
theorem IsZigzag.abs_le_of_eq {ζ : ℝ → ℝ} (h : IsZigzag ζ) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    {t t' : ℝ} (ht : t < t') (e : t + σ * (ζ t - t) = t' + σ * (ζ t' - t')) :
    |t| ≤ 1 ∧ |t'| ≤ 1 ∧ 1 / 2 ≤ σ := by
  have hmono : Monotone fun t => ζ t + t := by
    refine monotone_of_deriv_nonneg ((h.contDiff.differentiable (by simp)).add differentiable_id)
      fun t => ?_
    have h1 : HasDerivAt (fun t => ζ t + t) (deriv ζ t + 1) t :=
      ((h.contDiff.differentiable (by simp)) t).hasDerivAt.add (hasDerivAt_id t)
    rw [h1.deriv]
    linarith [h.neg_one_le_deriv t]
  have h1 : ζ t + t ≤ ζ t' + t' := hmono ht.le
  have hle : ∀ t, |t| ≤ 1 → t + σ * (ζ t - t) ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    have h2 := (convex_Icc (-1 : ℝ) 1).add_smul_sub_mem (abs_le.1 ht)
      (abs_le.1 (h.abs_apply_le t ht)) hσ
    simpa using h2
  have hself : ∀ t, 1 < |t| → t + σ * (ζ t - t) = t := fun t ht => by
    rw [h.eq_self t ht.le]
    ring
  have h2 : |t'| ≤ 1 := by
    by_contra! h2
    rw [hself t' h2] at e
    rcases le_or_gt |t| 1 with h3 | h3
    · have h4 := hle t h3
      rw [e] at h4
      exact h2.not_ge (abs_le.2 h4)
    · rw [hself t h3] at e
      exact ht.ne e
  have h3 : |t| ≤ 1 := by
    by_contra! h3
    have h4 := hle t' h2
    rw [← e, hself t h3] at h4
    exact h3.not_ge (abs_le.2 h4)
  refine ⟨h3, h2, ?_⟩
  by_contra! h4
  nlinarith [mul_le_mul_of_nonneg_left h1 hσ.1,
    mul_pos (sub_pos.2 ht) (show 0 < 1 - 2 * σ by linarith)]

/-- From the half way on the larger summand wins. -/
theorem mul_add_mul_ne_zero {d δ σ : ℝ} (hσ : σ ≤ 1) (h : 1 / 2 ≤ σ) (hd : |d| < |δ|) :
    (1 - σ) * d + σ * δ ≠ 0 := by
  intro e
  have h1 := congrArg abs (show σ * δ = -((1 - σ) * d) by linarith)
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ σ by linarith),
    abs_of_nonneg (sub_nonneg.2 hσ)] at h1
  nlinarith [abs_nonneg d]

/-- A place on the curve `T` for a zigzag.  Around the point `c` there is a rectangle in which the
curve is the graph of `g` over the vertical axis.  The zigzag has the height `h` and leans by `δ`;
it is so low that the string is steep compared with it. -/
structure ZigzagPlace (T : Set ℂ) where
  /-- The profile. -/
  ζ : ℝ → ℝ
  /-- The string. -/
  g : ℝ → ℝ
  /-- The middle of the zigzag. -/
  c : ℂ
  /-- The height. -/
  h : ℝ
  /-- Half of the width. -/
  δ : ℝ
  /-- Half of the width of the rectangle. -/
  r : ℝ
  isZigzag : IsZigzag ζ
  contDiff : ContDiff ℝ ∞ g
  h_pos : 0 < h
  δ_ne : δ ≠ 0
  δ_lt : 2 * |δ| < r
  mem_iff : ∀ z : ℂ, |z.im - c.im| < 3 * h → |z.re - c.re| < r → (z ∈ T ↔ z.re = g z.im)
  abs_sub_lt : ∀ y, |y - c.im| < 3 * h → |g y - c.re| < r
  abs_deriv_lt : ∀ y, |y - c.im| < 3 * h → |deriv g y * h| < |δ|

namespace ZigzagPlace

variable {T : Set ℂ} (Z : ZigzagPlace T)

/-- The parameter of the profile at a height. -/
noncomputable def time (y : ℝ) : ℝ := (y - Z.c.im) / Z.h

/-- The final height of the point of the string at the height `y`. -/
noncomputable def height (y : ℝ) : ℝ := Z.c.im + Z.h * Z.ζ (Z.time y)

/-- The final abscissa of the point of the string at the height `y`. -/
noncomputable def abscissa (y : ℝ) : ℝ :=
  Z.g y + Real.smoothTransition ((4 - Z.time y ^ 2) / 3) * (Z.c.re + Z.δ * Z.time y - Z.g y)

open Classical in
/-- The final position of a point of the curve. -/
noncomputable def map (z : ℂ) : ℂ :=
  if z.re = Z.g z.im then ⟨Z.abscissa z.im, Z.height z.im⟩ else z

/-- The height at which the parameter of the profile is `Z.time y` is `y`. -/
theorem im_add_mul_time (y : ℝ) : Z.c.im + Z.h * Z.time y = y := by
  rw [time, mul_div_cancel₀ _ Z.h_pos.ne', add_sub_cancel]

/-- At the height `Z.c.im + Z.h * t` the parameter of the profile is `t`. -/
theorem time_im_add (t : ℝ) : Z.time (Z.c.im + Z.h * t) = t := by
  rw [time, add_sub_cancel_left, mul_div_cancel_left₀ _ Z.h_pos.ne']

/-- The parameter is small at the heights near the middle of the zigzag. -/
theorem abs_time_lt_iff {y a : ℝ} : |Z.time y| < a ↔ |y - Z.c.im| < a * Z.h := by
  rw [time, abs_div, abs_of_pos Z.h_pos, div_lt_iff₀ Z.h_pos]

/-- The parameter grows with the height. -/
theorem time_lt_time_iff {y y' : ℝ} : Z.time y < Z.time y' ↔ y < y' := by
  rw [time, time, div_lt_div_iff_of_pos_right Z.h_pos, sub_lt_sub_iff_right]

/-- The parameter is a smooth function of the height. -/
theorem contDiff_time : ContDiff ℝ ∞ Z.time := by
  unfold time
  fun_prop

/-- The final height is a smooth function of the height. -/
theorem contDiff_height : ContDiff ℝ ∞ Z.height :=
  contDiff_const.add (contDiff_const.mul (Z.isZigzag.contDiff.comp Z.contDiff_time))

/-- The final abscissa is a smooth function of the height. -/
theorem contDiff_abscissa : ContDiff ℝ ∞ Z.abscissa := by
  have h1 := Z.contDiff_time
  have h2 := Z.contDiff
  have h3 : ContDiff ℝ ∞ fun y => Real.smoothTransition ((4 - Z.time y ^ 2) / 3) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (h1.pow 2)).div_const 3)
  exact h2.add (h3.mul ((contDiff_const.add (contDiff_const.mul h1)).sub h2))

/-- The heights change only near the middle. -/
theorem height_eq {y : ℝ} (hy : 1 ≤ |Z.time y|) : Z.height y = y := by
  rw [height, Z.isZigzag.eq_self _ hy, im_add_mul_time]

/-- Near the middle the string leans with constant speed. -/
theorem abscissa_eq {y : ℝ} (hy : |Z.time y| ≤ 1) : Z.abscissa y = Z.c.re + Z.δ * Z.time y := by
  have h1 : Z.time y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 hy
  rw [abscissa, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Far from the middle nothing changes. -/
theorem abscissa_eq_self {y : ℝ} (hy : 2 ≤ |Z.time y|) : Z.abscissa y = Z.g y := by
  have h1 : 4 ≤ Z.time y ^ 2 := by
    rw [← sq_abs]
    nlinarith
  rw [abscissa, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The final position of a point of the string. -/
theorem map_of_eq {z : ℂ} (hz : z.re = Z.g z.im) :
    Z.map z = ⟨Z.abscissa z.im, Z.height z.im⟩ :=
  if_pos hz

/-- Points off the string do not move. -/
theorem map_of_ne {z : ℂ} (hz : z.re ≠ Z.g z.im) : Z.map z = z :=
  if_neg hz

/-- Points far above or below the middle of the zigzag do not move. -/
theorem map_of_le {z : ℂ} (hz : 2 ≤ |Z.time z.im|) : Z.map z = z := by
  by_cases h : z.re = Z.g z.im
  · rw [Z.map_of_eq h, Z.abscissa_eq_self hz, Z.height_eq (by linarith), ← h]
  · exact Z.map_of_ne h

/-- The rectangle in which the curve changes. -/
def box : Set ℂ := {z | |z.im - Z.c.im| < 3 * Z.h ∧ |z.re - Z.c.re| < Z.r}

/-- The rectangle in which the curve changes is convex. -/
theorem convex_box : Convex ℝ Z.box :=
  ((convex_ball Z.c.im (3 * Z.h)).linear_preimage Complex.imLm).inter
    ((convex_ball Z.c.re Z.r).linear_preimage Complex.reLm)

/-- The rectangle in which the curve changes is open. -/
theorem isOpen_box : IsOpen Z.box :=
  (Metric.isOpen_ball.preimage Complex.continuous_im).inter
    (Metric.isOpen_ball.preimage Complex.continuous_re)

/-- A point of the string is in the rectangle when its height is. -/
theorem mem_box {z : ℂ} (hz : z.re = Z.g z.im) : z ∈ Z.box ↔ |Z.time z.im| < 3 := by
  rw [abs_time_lt_iff]
  exact ⟨And.left, fun h => ⟨h, hz ▸ Z.abs_sub_lt _ h⟩⟩

/-- The points of the string stay in the rectangle. -/
theorem mk_mem_box {y : ℝ} (hy : |Z.time y| < 3) : (⟨Z.abscissa y, Z.height y⟩ : ℂ) ∈ Z.box := by
  have hg : |Z.g y - Z.c.re| < Z.r := Z.abs_sub_lt y (Z.abs_time_lt_iff.1 hy)
  constructor
  · show |Z.height y - Z.c.im| < 3 * Z.h
    rcases le_total 1 |Z.time y| with h | h
    · rw [Z.height_eq h]
      exact Z.abs_time_lt_iff.1 hy
    · rw [height, add_sub_cancel_left, abs_mul, abs_of_pos Z.h_pos]
      nlinarith [Z.isZigzag.abs_apply_le _ h, Z.h_pos]
  · show |Z.abscissa y - Z.c.re| < Z.r
    rcases le_total 2 |Z.time y| with h | h
    · rwa [Z.abscissa_eq_self h]
    · have h1 : |Z.c.re + Z.δ * Z.time y - Z.c.re| < Z.r := by
        rw [add_sub_cancel_left, abs_mul]
        nlinarith [Z.δ_lt, abs_nonneg Z.δ]
      have h2 := (convex_ball Z.c.re Z.r).add_smul_sub_mem (x := Z.g y) hg h1
        (t := Real.smoothTransition ((4 - Z.time y ^ 2) / 3))
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      exact h2

/-- A point of the curve is in the rectangle and on the string, or it does not move. -/
theorem cases {z : ℂ} (hz : z ∈ T) : z ∈ Z.box ∧ z.re = Z.g z.im ∨ z ∉ Z.box ∧ Z.map z = z := by
  by_cases hb : z ∈ Z.box
  · exact Or.inl ⟨hb, (Z.mem_iff z hb.1 hb.2).1 hz⟩
  · refine Or.inr ⟨hb, ?_⟩
    by_cases h : z.re = Z.g z.im
    · rw [Z.mem_box h, not_lt] at hb
      exact Z.map_of_le (by linarith)
    · exact Z.map_of_ne h

/-- At no time two points of the curve meet. -/
theorem injOn {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) : InjOn (fun z => z + σ • (Z.map z - z)) T := by
  intro z hz z' hz' e
  have e' : z + σ • (Z.map z - z) = z' + σ • (Z.map z' - z') := e
  have hbox : ∀ {z}, z ∈ Z.box → z.re = Z.g z.im → z + σ • (Z.map z - z) ∈ Z.box := fun hb h =>
    Z.convex_box.add_smul_sub_mem hb (by
      rw [Z.map_of_eq h]
      exact Z.mk_mem_box ((Z.mem_box h).1 hb)) hσ
  rcases Z.cases hz with ⟨hb, h⟩ | ⟨hb, h⟩ <;> rcases Z.cases hz' with ⟨hb', h'⟩ | ⟨hb', h'⟩
  · rw [Z.map_of_eq h, Z.map_of_eq h'] at e'
    have him : z.im + σ * (Z.height z.im - z.im) = z'.im + σ * (Z.height z'.im - z'.im) := by
      simpa using congrArg Complex.im e'
    have hre : Z.g z.im + σ * (Z.abscissa z.im - Z.g z.im) =
        Z.g z'.im + σ * (Z.abscissa z'.im - Z.g z'.im) := by
      rw [← h, ← h']
      simpa using congrArg Complex.re e'
    have key : ∀ {y y'}, |y - Z.c.im| < 3 * Z.h → |y' - Z.c.im| < 3 * Z.h → y < y' →
        y + σ * (Z.height y - y) = y' + σ * (Z.height y' - y') →
        Z.g y + σ * (Z.abscissa y - Z.g y) ≠ Z.g y' + σ * (Z.abscissa y' - Z.g y') := by
      intro y y' hy hy' hyy e1 e2
      have ht : Z.time y < Z.time y' := div_lt_div_of_pos_right (by linarith) Z.h_pos
      have hy1 := Z.im_add_mul_time y
      have hy2 := Z.im_add_mul_time y'
      obtain ⟨h1, h2, h3⟩ := Z.isZigzag.abs_le_of_eq hσ ht (by
        refine mul_left_cancel₀ Z.h_pos.ne' ?_
        rw [height, height] at e1
        linear_combination e1 + (1 - σ) * hy1 - (1 - σ) * hy2)
      obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope Z.g hyy Z.contDiff.continuous.continuousOn
        (Z.contDiff.differentiable (by simp)).differentiableOn
      have hξ' : |ξ - Z.c.im| < 3 * Z.h :=
        abs_lt.2 ⟨by linarith [(abs_lt.1 hy).1, hξ.1], by linarith [(abs_lt.1 hy').2, hξ.2]⟩
      refine mul_add_mul_ne_zero hσ.2 h3 (Z.abs_deriv_lt ξ hξ') ?_
      rw [Z.abscissa_eq h1, Z.abscissa_eq h2] at e2
      rw [eq_div_iff (sub_ne_zero.2 hyy.ne')] at hd
      refine (mul_eq_zero.1 (?_ : (Z.time y' - Z.time y) * _ = 0)).resolve_left
        (sub_ne_zero.2 ht.ne')
      linear_combination (1 - σ) * hd - e2 + (1 - σ) * deriv Z.g ξ * (hy2 - hy1)
    have him' : z.im = z'.im := by
      rcases lt_trichotomy z.im z'.im with h1 | h1 | h1
      · exact absurd hre (key hb.1 hb'.1 h1 him)
      · exact h1
      · exact absurd hre.symm (key hb'.1 hb.1 h1 him.symm)
    exact Complex.ext (by rw [h, h', him']) him'
  · rw [h', sub_self, smul_zero, add_zero] at e'
    exact absurd (e' ▸ hbox hb h) hb'
  · rw [h, sub_self, smul_zero, add_zero] at e'
    exact absurd (e' ▸ hbox hb' h') hb
  · rwa [h, h', sub_self, sub_self, smul_zero, add_zero, add_zero] at e'

/-- The parameter is linear in the height, with slope `Z.h⁻¹`. -/
theorem hasDerivAt_time (y : ℝ) : HasDerivAt Z.time Z.h⁻¹ y := by
  have h1 := ((hasDerivAt_id y).sub_const Z.c.im).div_const Z.h
  rwa [one_div] at h1

/-- The slope of the final height is the slope of the profile at the parameter. -/
theorem deriv_height (y : ℝ) : deriv Z.height y = deriv Z.ζ (Z.time y) := by
  have h1 : HasDerivAt Z.ζ (deriv Z.ζ (Z.time y)) (Z.time y) :=
    (Z.isZigzag.contDiff.differentiable (by simp) _).hasDerivAt
  have h2 := ((h1.comp y (Z.hasDerivAt_time y)).const_mul Z.h).const_add Z.c.im
  refine (h2.congr_deriv ?_).deriv
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ Z.h_pos.ne', mul_one]

/-- In the middle part the final abscissa is linear in the height. -/
theorem deriv_abscissa {y : ℝ} (hy : |Z.time y| < 1) : deriv Z.abscissa y = Z.δ * Z.h⁻¹ := by
  have h1 : Z.abscissa =ᶠ[𝓝 y] fun y => Z.c.re + Z.δ * Z.time y := by
    filter_upwards [Z.contDiff_time.continuous.abs.continuousAt.eventually_lt_const hy] with y hy
    exact Z.abscissa_eq (le_of_lt hy)
  rw [h1.deriv_eq]
  exact (((Z.hasDerivAt_time y).const_mul Z.δ).const_add Z.c.re).deriv

/-- The string has non-zero velocity at all times. -/
theorem velocity_ne_zero {y : ℝ} (hy : |Z.time y| < 3) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    (⟨deriv Z.g y + σ * (deriv Z.abscissa y - deriv Z.g y),
      1 + σ * (deriv Z.height y - 1)⟩ : ℂ) ≠ 0 := by
  intro e
  have him : 1 + σ * (deriv Z.height y - 1) = 0 := congrArg Complex.im e
  have hre : deriv Z.g y + σ * (deriv Z.abscissa y - deriv Z.g y) = 0 := congrArg Complex.re e
  rw [deriv_height] at him
  have h1 := Z.isZigzag.neg_one_le_deriv (Z.time y)
  have h2 : |Z.time y| < 1 := by
    by_contra! h2
    nlinarith [Z.isZigzag.one_le_deriv _ h2, hσ.1]
  refine mul_add_mul_ne_zero hσ.2 (by nlinarith [hσ.1, hσ.2])
    (Z.abs_deriv_lt y (Z.abs_time_lt_iff.1 hy)) ?_
  rw [Z.deriv_abscissa h2] at hre
  have h3 : Z.h⁻¹ * Z.h = 1 := inv_mul_cancel₀ Z.h_pos.ne'
  linear_combination Z.h * hre - σ * Z.δ * h3

/-- Near a point off the rectangle nothing moves. -/
theorem eventually_map_eq {p : ℂ} (hp : p ∉ Z.box) : ∀ᶠ q in 𝓝 p, Z.map q = q := by
  by_cases h : p.re = Z.g p.im
  · rw [Z.mem_box h, not_lt] at hp
    have h1 : Continuous fun q : ℂ => |Z.time q.im| :=
      (Z.contDiff_time.continuous.comp Complex.continuous_im).abs
    filter_upwards [h1.continuousAt.eventually_const_lt (show 2 < |Z.time p.im| by linarith)] with
      q hq
    exact Z.map_of_le hq.le
  · have h1 : Continuous fun q : ℂ => q.re - Z.g q.im :=
      Complex.continuous_re.sub (Z.contDiff.continuous.comp Complex.continuous_im)
    filter_upwards [h1.continuousAt.eventually_ne (sub_ne_zero.2 h)] with q hq
    exact Z.map_of_ne (sub_ne_zero.1 hq)

/-- **A zigzag is put into a string by an isotopy.** -/
theorem exists_isAmbientIsotopyRel {j k : ℕ} {P : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (hb : ∀ z ∈ Z.box, z ∉ frontier (annulus j k)) :
    ∃ H, IsAmbientIsotopyRel (annulus j k) H ∧ ∀ p ∈ T, H 1 p = Z.map p := by
  refine exists_isAmbientIsotopyRel_of_segments (isClosed_annulus j k) h.isCompact
    (fun σ hσ => Z.injOn hσ) fun p hp => ?_
  rcases Z.cases hp with ⟨hpb, hpg⟩ | ⟨hpb, -⟩
  · have hx : ContDiff ℝ ∞ fun t => p.im + t := contDiff_const.add contDiff_id
    have him : ∀ ε > 0, ∀ᶠ z in 𝓝 p, |z.im - p.im| < ε := fun ε hε =>
      Complex.continuous_im.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
    refine ⟨fun t => ⟨Z.g (p.im + t), p.im + t⟩,
      fun t => ⟨Z.abscissa (p.im + t), Z.height (p.im + t)⟩, contDiff_mk (Z.contDiff.comp hx) hx,
      contDiff_mk (Z.contDiff_abscissa.comp hx) (Z.contDiff_height.comp hx), ?_, ?_,
      fun ε hε => ?_, fun σ hσ => Or.inl ⟨?_, ?_⟩⟩
    · simp [← hpg]
    · simp [Z.map_of_eq hpg]
    · filter_upwards [him ε hε, Z.isOpen_box.mem_nhds hpb] with z h1 h2 hz
      have h3 := (Z.mem_iff z h2.1 h2.2).1 hz
      refine ⟨z.im - p.im, h1, ?_, ?_⟩
      · simp only [add_sub_cancel]
        rw [← h3]
      · simp only [add_sub_cancel]
        rw [Z.map_of_eq h3]
    · have h1 := deriv_mk_add_smul_sub (Z.contDiff.comp hx) hx (Z.contDiff_abscissa.comp hx)
        (Z.contDiff_height.comp hx) σ 0
      have h2 : deriv (fun t => p.im + t) 0 = 1 := by simp
      have h3 : ∀ f : ℝ → ℝ, deriv (f ∘ fun t => p.im + t) 0 = deriv f p.im := fun f =>
        (deriv_comp_const_add f p.im 0).trans (by rw [add_zero])
      simp only [Function.comp_apply] at h1
      rw [h1, h2, h3, h3, h3]
      exact Z.velocity_ne_zero ((Z.mem_box hpg).1 hpb) hσ
    · refine hb _ (Z.convex_box.add_smul_sub_mem hpb ?_ hσ)
      rw [Z.map_of_eq hpg]
      exact Z.mk_mem_box ((Z.mem_box hpg).1 hpb)
  · obtain ⟨γ, hγ, hγ0, hcov, hd, hf⟩ := h.exists_localCurve hp
    have hpp : Z.map p = p := (Z.eventually_map_eq hpb).self_of_nhds
    refine ⟨γ, γ, hγ, hγ, hγ0, hγ0.trans hpp.symm, fun ε hε => ?_, fun σ hσ => ?_⟩
    · filter_upwards [hcov ε hε, Z.eventually_map_eq hpb] with q h1 h2 hq
      obtain ⟨t, ht, h3⟩ := h1 hq
      exact ⟨t, ht, h3, h3.trans h2.symm⟩
    · rw [sub_self, smul_zero, add_zero, hpp, sub_self, smul_zero, add_zero]
      by_cases hpf : p ∈ frontier (annulus j k)
      · exact Or.inr ⟨rfl, Complex.imCLM, hf hpf,
          eventually_im_eq_of_mem_frontier (h.inter_frontier.subset ⟨hp, hpf⟩)⟩
      · exact Or.inl ⟨hd, hpf⟩

end ZigzagPlace

end ComparisonTheorems.AnnularIsotopy
