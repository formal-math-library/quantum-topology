/-
The strings of a box that is turned.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Turns
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Spiral

/-!
# The strings of a box that is turned

When a standard box is turned by a right angle, slowly compared with the distance from its centre,
the strings from its lower edge are led up on the right of the box. Each of them has one maximum,
and the other strings have none.

## Main definitions

* `Checks.BoxTangle.Unwind.strand`: the strings.
* `Checks.BoxTangle.Unwind.turned`: their union.

## Main results

* `Checks.BoxTangle.Unwind.exists_events`: the extrema of the strings.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle.Unwind

/-! ### The angles of the strings -/

/-- A small angle, less than the angles between the horizontal line and the marked points of a
standard `m`-box after a quarter turn. -/
def bend (m : ℕ) : ℝ := Real.pi / (8 * (2 * m + 1))

/-- The small angle is positive. -/
theorem bend_pos (m : ℕ) : 0 < bend m := by
  have := Real.pi_pos
  rw [bend]
  positivity

/-- The small angle is at most an eighth of a half turn. -/
theorem bend_le (m : ℕ) : bend m ≤ Real.pi / 8 := by
  rw [bend]
  have := Real.pi_pos
  gcongr
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- The directions of the marked points after a quarter turn clockwise. -/
theorem markAngle_sub (m j : ℕ) :
    markAngle (2 * m) j - Real.pi / 2 = 2 * bend m * (2 * ((m : ℝ) - j) - 1) := by
  rw [bend, markAngle]
  push_cast
  field_simp
  ring

variable {m i j : ℕ} {v : ℝ}

/-- After a quarter turn clockwise the first `m` directions point upwards. -/
theorem markAngle_sub_mem_of_lt (h : j < m) :
    markAngle (2 * m) j - Real.pi / 2 ∈ Ico (2 * bend m) (Real.pi / 4) := by
  have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
  refine ⟨?_, by linarith [(markAngle_mem (show j < 2 * m by omega)).2]⟩
  rw [markAngle_sub]
  nlinarith [bend_pos m]

/-- After a quarter turn clockwise the last `m` directions point downwards. -/
theorem markAngle_sub_mem_of_le (h : m ≤ j) (h' : j < 2 * m) :
    markAngle (2 * m) j - Real.pi / 2 ∈ Ioc (-(Real.pi / 4)) (-(2 * bend m)) := by
  have hj : (m : ℝ) ≤ j := by exact_mod_cast h
  have h1 := (markAngle_mem h').1
  have h2 : 0 < Real.pi / (4 * ((2 * m : ℕ) + 1)) := by have := Real.pi_pos; positivity
  refine ⟨by linarith, ?_⟩
  rw [markAngle_sub]
  nlinarith [bend_pos m]

/-- The first `m` marked points of a standard box lie on its upper edge. -/
theorem spokeAngle_mem_of_lt (h : j < m) : -spokeAngle m j ∈ Ioo 0 Real.pi := by
  refine ⟨?_, by linarith [(abs_lt.1 (abs_spokeAngle_lt m j)).1]⟩
  rw [spokeAngle, if_pos h]
  linarith [Real.arctan_lt_pi_div_two (2 * j + 1 - m)]

/-- The last `m` marked points of a standard box lie on its lower edge. -/
theorem spokeAngle_mem_of_le (h : m ≤ j) : -spokeAngle m j ∈ Ioo (-Real.pi) 0 := by
  refine ⟨by linarith [(abs_lt.1 (abs_spokeAngle_lt m j)).2], ?_⟩
  rw [spokeAngle, if_neg h.not_gt]
  linarith [Real.arctan_lt_pi_div_two (3 * m - 2 * j - 1)]

/-- The angle of the string `j` while its ends on the box are brought to the right of the box. -/
def slideAngle (m j : ℕ) (v : ℝ) : ℝ :=
  (1 - smoothStep (-1) 0 v) * (markAngle (2 * m) j - Real.pi / 2) +
    smoothStep (-1) 0 v * -spokeAngle m j

/-- Near the box the strings have the directions of a picture, after a quarter turn clockwise. -/
theorem slideAngle_of_le (h : v ≤ -1) : slideAngle m j v = markAngle (2 * m) j - Real.pi / 2 := by
  rw [slideAngle, smoothStep_of_le (by norm_num) h]
  ring

/-- Far from the box the strings have the directions of a standard box. -/
theorem slideAngle_of_ge (h : 0 ≤ v) : slideAngle m j v = -spokeAngle m j := by
  rw [slideAngle, smoothStep_of_ge (by norm_num) h]
  ring

/-- A convex set that contains both directions of a string contains all its directions. -/
theorem slideAngle_mem {s : Set ℝ} (hs : Convex ℝ s) (h : markAngle (2 * m) j - Real.pi / 2 ∈ s)
    (h' : -spokeAngle m j ∈ s) (v : ℝ) : slideAngle m j v ∈ s :=
  hs h h' (sub_nonneg.2 (smoothStep_le_one _ _ v)) (smoothStep_nonneg _ _ v) (by ring)

/-- The angle of the string `j`, when the box is turned, at the distance `exp (v / δ)` from the
centre of the box. -/
def stringAngle (m j : ℕ) (v : ℝ) : ℝ :=
  slideAngle m j v + twistAngle (Real.pi / 2) (bend m) (-2) v

/-- The direction of a string is a smooth function of the distance. -/
theorem contDiff_stringAngle (m j : ℕ) : ContDiff ℝ ∞ (stringAngle m j) :=
  (((contDiff_const.sub (contDiff_smoothStep _ _)).mul contDiff_const).add
    ((contDiff_smoothStep _ _).mul contDiff_const)).add (contDiff_twistAngle _ _ _)

/-- Far from the centre the strings have the directions of a standard box. -/
theorem stringAngle_of_ge (h : 0 ≤ v) : stringAngle m j v = -spokeAngle m j := by
  rw [stringAngle, slideAngle_of_ge h, twistAngle_of_ge (bend_pos m) (by positivity)
    (by linarith [bend_le m, Real.pi_le_four]), add_zero]

/-- Near the centre the strings have the directions of a picture. -/
theorem stringAngle_of_le (h : v ≤ -5) : stringAngle m j v = markAngle (2 * m) j := by
  rw [stringAngle, slideAngle_of_le (by linarith), twistAngle_of_le (bend_pos m) (by positivity)
    (by linarith [bend_le m, Real.pi_le_four]), sub_add_cancel]

/-- In the middle the strings are turned with constant speed. -/
theorem stringAngle_of_mem (h : -2 - Real.pi / 2 + bend m ≤ v) (h' : v ≤ -2 - bend m) :
    stringAngle m j v = markAngle (2 * m) j - Real.pi / 2 + (-2 - v) := by
  rw [stringAngle, slideAngle_of_le (by linarith [bend_pos m]), twistAngle_of_mem (bend_pos m) h h']

/-- The upper strings lie above the horizontal line. -/
theorem stringAngle_mem_of_lt (h : j < m) (v : ℝ) : stringAngle m j v ∈ Ioo 0 Real.pi := by
  have hb := bend_pos m
  have h1 := markAngle_sub_mem_of_lt h
  have hpi := Real.pi_pos
  have h2 := twistAngle_mem hb (by positivity : 0 ≤ Real.pi / 2) (-2) v
  rcases le_total v (-1) with hv | hv
  · rw [stringAngle, slideAngle_of_le hv]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  · rw [stringAngle, twistAngle_of_ge hb (by positivity) (by linarith [bend_le m,
      Real.pi_le_four]), add_zero]
    exact slideAngle_mem (convex_Ioo _ _) ⟨by linarith [h1.1], by linarith [h1.2]⟩
      (spokeAngle_mem_of_lt h) v

/-- Outside, the lower strings lie below the horizontal line. -/
theorem stringAngle_mem_outer (h : m ≤ j) (h' : j < 2 * m) (hv : -2 - bend m ≤ v) :
    stringAngle m j v ∈ Ioo (-Real.pi) 0 := by
  have hb := bend_pos m
  have h1 := markAngle_sub_mem_of_le h h'
  have hpi := Real.pi_pos
  have hb' := bend_le m
  rcases le_total v (-1) with hv1 | hv1
  · have h2 := twistAngle_mem hb (by positivity : 0 ≤ Real.pi / 2) (-2) v
    have h3 := antitone_twistAngle hb (by positivity : 0 ≤ Real.pi / 2) (-2) hv
    rw [twistAngle_of_mem hb (by linarith) le_rfl] at h3
    rw [stringAngle, slideAngle_of_le hv1]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2]⟩
  · rw [stringAngle, twistAngle_of_ge hb (by positivity) (by linarith [Real.pi_le_four]), add_zero]
    exact slideAngle_mem (convex_Ioo _ _) ⟨by linarith [h1.1], by linarith [h1.2]⟩
      (spokeAngle_mem_of_le h) v

/-- Inside, the lower strings lie above the horizontal line. -/
theorem stringAngle_mem_inner (h : m ≤ j) (h' : j < 2 * m)
    (hv : v ≤ -2 - Real.pi / 2 + bend m) : stringAngle m j v ∈ Ioo 0 Real.pi := by
  have hb := bend_pos m
  have h1 := markAngle_sub_mem_of_le h h'
  have hpi := Real.pi_pos
  have hb' := bend_le m
  have h2 := twistAngle_mem hb (by positivity : 0 ≤ Real.pi / 2) (-2) v
  have h3 := antitone_twistAngle hb (by positivity : 0 ≤ Real.pi / 2) (-2) hv
  rw [twistAngle_of_mem hb le_rfl (by linarith)] at h3
  rw [stringAngle, slideAngle_of_le (by linarith)]
  exact ⟨by linarith [h1.1], by linarith [h1.2, h2.2]⟩

/-- The strings do not meet. -/
theorem stringAngle_sub_mem (h : i < j) (h' : j < 2 * m) (v : ℝ) :
    stringAngle m i v - stringAngle m j v ∈ Ioo 0 (2 * Real.pi) := by
  have h1 := markAngle_lt (n := 2 * m) h
  have h2 : spokeAngle m i < spokeAngle m j :=
    strictMono_spokeAngle m (show (⟨i, h.trans h'⟩ : Fin (2 * m)) < ⟨j, h'⟩ from h)
  have h3 := abs_lt.1 (abs_spokeAngle_lt m i)
  have h4 := abs_lt.1 (abs_spokeAngle_lt m j)
  have h5 := (markAngle_mem (h.trans h')).2
  have h6 := (markAngle_mem h').1
  have h7 : 0 < Real.pi / (4 * ((2 * m : ℕ) + 1)) := by have := Real.pi_pos; positivity
  have h8 : stringAngle m i v - stringAngle m j v =
      (1 - smoothStep (-1) 0 v) * (markAngle (2 * m) i - markAngle (2 * m) j) +
        smoothStep (-1) 0 v * (spokeAngle m j - spokeAngle m i) := by
    rw [stringAngle, stringAngle, slideAngle, slideAngle]
    ring
  rw [h8]
  exact (convex_Ioo 0 (2 * Real.pi)) ⟨by linarith, by linarith [Real.pi_pos]⟩
    ⟨by linarith, by linarith⟩ (sub_nonneg.2 (smoothStep_le_one _ _ v)) (smoothStep_nonneg _ _ v)
    (by ring)

/-- On a compact set where the curve does not meet the horizontal line, the angle changes slowly
when `δ` is small. -/
theorem eventually_mul_lt_sin {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {K : Set ℝ} (hK : IsCompact K)
    (h : ∀ v ∈ K, Real.sin (θ v) ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ v ∈ K, δ * (1 + |deriv θ v|) < |Real.sin (θ v)| := by
  refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
  have h1 : Continuous fun q : ℝ × ℝ => |Real.sin (θ q.2)| - q.1 * (1 + |deriv θ q.2|) :=
    ((Real.continuous_sin.comp (hθ.continuous.comp continuous_snd)).abs).sub
      (continuous_fst.mul (continuous_const.add
        ((hθ.continuous_deriv (by simp)).comp continuous_snd).abs))
  exact (h1.continuousAt.eventually (lt_mem_nhds (by simpa using h v hv))).mono
    fun q hq => sub_pos.1 hq

/-- With respect to the number `δ` the angles of the strings change slowly, except for the lower
strings near the horizontal line. -/
structure IsSlow (m : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  arctan_lt : Real.arctan δ < bend m
  lt_sin : ∀ j < 2 * m, ∀ v, j < m ∨ v ≤ -2 - Real.pi / 2 + bend m ∨ -2 - bend m ≤ v →
    δ * (1 + |deriv (stringAngle m j) v|) < |Real.sin (stringAngle m j v)|

/-- The angles change slowly with respect to some number. -/
theorem exists_isSlow (m : ℕ) : ∃ δ, IsSlow m δ := by
  have hb := bend_pos m
  have hb' := bend_le m
  have hpi := Real.pi_pos
  have hpi' := Real.pi_le_four
  set K : ℕ → Set ℝ := fun j => Icc (-5 : ℝ) 0 ∩
    {v | j < m ∨ v ≤ -2 - Real.pi / 2 + bend m ∨ -2 - bend m ≤ v} with hKdef
  have key : ∀ j < 2 * m, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ v ∈ K j,
      δ * (1 + |deriv (stringAngle m j) v|) < |Real.sin (stringAngle m j v)| := fun j hj => by
    refine eventually_mul_lt_sin (contDiff_stringAngle m j) (isCompact_Icc.inter_right
      (isClosed_const.union (isClosed_Iic.union isClosed_Ici))) fun v hv => ?_
    rcases lt_or_ge j m with h | h
    · exact (Real.sin_pos_of_mem_Ioo (stringAngle_mem_of_lt h v)).ne'
    · rcases hv.2.resolve_left h.not_gt with h1 | h1
      · exact (Real.sin_pos_of_mem_Ioo (stringAngle_mem_inner h hj h1)).ne'
      · have h2 := stringAngle_mem_outer h hj h1
        exact (Real.sin_neg_of_neg_of_neg_pi_lt h2.2 h2.1).ne
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.arctan δ < bend m ∧ ∀ j ∈ Finset.range (2 * m), ∀ v ∈ K j,
      δ * (1 + |deriv (stringAngle m j) v|) < |Real.sin (stringAngle m j v)| :=
    nhdsWithin_le_nhds ((Real.continuous_arctan.continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))).and
      ((Finset.eventually_all _).2 fun j hj => key j (Finset.mem_range.1 hj)))
  obtain ⟨δ, ⟨h3, h4⟩, h5⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ, h5, h3, fun j hj v hv => ?_⟩
  have h6 : ∀ w ∈ K j, (∀ᶠ t in 𝓝 v, stringAngle m j t = stringAngle m j w) →
      δ * (1 + |deriv (stringAngle m j) v|) < |Real.sin (stringAngle m j v)| := fun w hw h => by
    have h7 := h4 j (Finset.mem_range.2 hj) w hw
    rw [h.self_of_nhds, Filter.EventuallyEq.deriv_eq h, deriv_const, abs_zero]
    linarith [mul_nonneg (le_of_lt h5) (abs_nonneg (deriv (stringAngle m j) w))]
  rcases lt_or_ge v (-5) with h | h
  · exact h6 (-5) ⟨⟨le_rfl, by norm_num⟩, Or.inr (Or.inl (by linarith))⟩ ((gt_mem_nhds h).mono
      fun w hw => by rw [stringAngle_of_le (le_of_lt hw), stringAngle_of_le le_rfl])
  rcases lt_or_ge 0 v with h' | h'
  · exact h6 0 ⟨⟨by norm_num, le_rfl⟩, Or.inr (Or.inr (by linarith))⟩ ((lt_mem_nhds h').mono
      fun w hw => by rw [stringAngle_of_ge (le_of_lt hw), stringAngle_of_ge le_rfl])
  · exact h4 j (Finset.mem_range.2 hj) v ⟨⟨h, h'⟩, hv⟩

/-! ### The strings -/

variable {δ u : ℝ}

/-- The string `j` of a box that is turned. -/
def strand (m : ℕ) (δ : ℝ) (j : ℕ) : ℝ → ℂ :=
  spiral (fun u => stringAngle m j (δ * u)) 0

/-- The horizontal coordinate on a string. -/
theorem strand_re (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) :
    (strand m δ j u).re = Real.exp u * Real.cos (stringAngle m j (δ * u)) := by
  rw [strand, spiral_re, zero_add]

/-- The height on a string. -/
theorem strand_im (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) :
    (strand m δ j u).im = Real.exp u * Real.sin (stringAngle m j (δ * u)) := by
  rw [strand, spiral_im, zero_add]

/-- The strings are smooth. -/
theorem contDiff_strand (m : ℕ) (δ : ℝ) (j : ℕ) : ContDiff ℝ ∞ (strand m δ j) :=
  contDiff_spiral ((contDiff_stringAngle m j).comp (contDiff_const.mul contDiff_id)) 0

/-- The velocity along a string. -/
theorem hasDerivAt_strand (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) :
    HasDerivAt (strand m δ j)
      ((1 + (δ * deriv (stringAngle m j) (δ * u) : ℝ) * Complex.I) * strand m δ j u) u := by
  have h1 := ((contDiff_stringAngle m j).differentiable (by simp) (δ * u)).hasDerivAt
  have h2 : HasDerivAt (fun u => stringAngle m j (δ * u))
      (-(-(δ * deriv (stringAngle m j) (δ * u)))) u :=
    (h1.comp u ((hasDerivAt_id u).const_mul δ)).congr_deriv (by ring)
  refine (hasDerivAt_spiral h2 0).congr_deriv ?_
  rw [strand]
  push_cast
  ring

/-- The slope of the height along a string. -/
theorem deriv_strand_im (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) :
    deriv (fun u => (strand m δ j u).im) u = Real.exp u * (Real.sin (stringAngle m j (δ * u)) +
      δ * deriv (stringAngle m j) (δ * u) * Real.cos (stringAngle m j (δ * u))) := by
  refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_strand m δ j u)).deriv.trans ?_
  simp only [Complex.imCLM_apply, Complex.mul_im, strand_re, strand_im]
  simp
  ring

/-- The place of the maximum of the lower string `j`. -/
def peak (m : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  markAngle (2 * m) j - Real.pi / 2 - 2 - Real.arctan δ

/-- Where a string turns slowly and is not horizontal, the height rises above the centre and falls
below it. -/
theorem strand_steep (hδ : 0 < δ)
    (h : δ * (1 + |deriv (stringAngle m j) (δ * u)|) < |Real.sin (stringAngle m j (δ * u))|) :
    (0 < Real.sin (stringAngle m j (δ * u)) → 0 < (strand m δ j u).im ∧
      δ * (strand m δ j u).re < (strand m δ j u).im ∧
      0 < deriv (fun u => (strand m δ j u).im) u) ∧
    (Real.sin (stringAngle m j (δ * u)) < 0 → (strand m δ j u).im < δ * (strand m δ j u).re ∧
      deriv (fun u => (strand m δ j u).im) u < 0) := by
  rw [deriv_strand_im, strand_re, strand_im]
  set θ := stringAngle m j (δ * u)
  set t := deriv (stringAngle m j) (δ * u)
  have h0 := Real.exp_pos u
  have h1 : |δ * t * Real.cos θ| ≤ δ * |t| := by
    rw [abs_mul, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
  have h2 : |δ * Real.cos θ| ≤ δ := by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one θ)
  rw [abs_le] at h1 h2
  have h3 : 0 ≤ δ * |t| := by positivity
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · rw [abs_of_pos hs] at h
    exact ⟨mul_pos h0 hs, by nlinarith, mul_pos h0 (by linarith)⟩
  · rw [abs_of_neg hs] at h
    exact ⟨by nlinarith, mul_neg_of_pos_of_neg h0 (by linarith)⟩

/-- Near the horizontal line the strings are turned with constant speed. -/
theorem hasDerivAt_stringAngle (j : ℕ)
    (hv : v ∈ Ioo (-2 - Real.pi / 2 + bend m) (-2 - bend m)) :
    HasDerivAt (stringAngle m j) (-1) v := by
  refine (((hasDerivAt_id v).const_sub (-2)).const_add
    (markAngle (2 * m) j - Real.pi / 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v hv using stringAngle_of_mem hv.1.le hv.2.le

/-- Near the horizontal line the height moves except at one place. -/
theorem strand_middle (j : ℕ)
    (hu : δ * u ∈ Ioo (-2 - Real.pi / 2 + bend m) (-2 - bend m)) :
    stringAngle m j (δ * u) = Real.arctan δ + (peak m δ j - δ * u) ∧
      deriv (fun u => (strand m δ j u).im) u = (strand m δ j u).im - δ * (strand m δ j u).re ∧
      ((strand m δ j u).im - δ * (strand m δ j u).re) * Real.cos (Real.arctan δ) =
        Real.exp u * Real.sin (peak m δ j - δ * u) := by
  have h1 : stringAngle m j (δ * u) = Real.arctan δ + (peak m δ j - δ * u) := by
    rw [stringAngle_of_mem hu.1.le hu.2.le, peak]
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [deriv_strand_im, strand_re, strand_im, (hasDerivAt_stringAngle j hu).deriv]
    ring
  · have h3 : δ * Real.cos (Real.arctan δ) = Real.sin (Real.arctan δ) := by
      conv_lhs => rw [← Real.tan_arctan δ, Real.arctan_tan (Real.neg_pi_div_two_lt_arctan δ)
        (Real.arctan_lt_pi_div_two δ), Real.tan_mul_cos (Real.cos_arctan_pos δ).ne']
    rw [strand_re, strand_im, show peak m δ j - δ * u = stringAngle m j (δ * u) - Real.arctan δ by
      rw [h1]; ring, Real.sin_sub, ← h3]
    ring

/-- The upper strings rise, and the lower strings rise up to their maximum. -/
theorem strand_rise (hδ : IsSlow m δ) (hj : j < 2 * m) (h : j < m ∨ δ * u < peak m δ j) :
    0 < (strand m δ j u).im ∧ δ * (strand m δ j u).re < (strand m δ j u).im ∧
      0 < deriv (fun u => (strand m δ j u).im) u := by
  rcases lt_or_ge j m with h1 | h1
  · exact (strand_steep hδ.pos (hδ.lt_sin j hj _ (Or.inl h1))).1
      (Real.sin_pos_of_mem_Ioo (stringAngle_mem_of_lt h1 _))
  · have h2 := h.resolve_left h1.not_gt
    have h3 := markAngle_sub_mem_of_le h1 hj
    have hb := bend_pos m
    have hκ := Real.arctan_pos.2 hδ.pos
    have hpi := Real.pi_pos
    rcases le_or_gt (δ * u) (-2 - Real.pi / 2 + bend m) with h4 | h4
    · exact (strand_steep hδ.pos (hδ.lt_sin j hj _ (Or.inr (Or.inl h4)))).1
        (Real.sin_pos_of_mem_Ioo (stringAngle_mem_inner h1 hj h4))
    · have h5 : δ * u < -2 - bend m := by
        rw [peak] at h2
        linarith [h3.2]
      obtain ⟨h6, h7, h8⟩ := strand_middle (δ := δ) j ⟨h4, h5⟩
      have h9 : peak m δ j - δ * u < Real.pi / 2 := by
        rw [peak]
        linarith [h3.2]
      have h10 : 0 < (strand m δ j u).im - δ * (strand m δ j u).re := by
        refine pos_of_mul_pos_left (h8 ▸ mul_pos (Real.exp_pos u)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))) (Real.cos_arctan_pos δ).le
      refine ⟨?_, by linarith, h7 ▸ h10⟩
      rw [strand_im, h6]
      exact mul_pos (Real.exp_pos u) (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [Real.arctan_lt_pi_div_two δ]))

/-- Beyond its maximum, a lower string falls. -/
theorem strand_fall (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) (h' : peak m δ j < δ * u) :
    (strand m δ j u).im < δ * (strand m δ j u).re ∧
      deriv (fun u => (strand m δ j u).im) u < 0 := by
  have h3 := markAngle_sub_mem_of_le h hj
  have hb := bend_pos m
  have hb' := bend_le m
  have hκ := hδ.arctan_lt
  have hpi := Real.pi_pos
  rcases le_or_gt (-2 - bend m) (δ * u) with h4 | h4
  · have h5 := stringAngle_mem_outer h hj h4
    exact (strand_steep hδ.pos (hδ.lt_sin j hj _ (Or.inr (Or.inr h4)))).2
      (Real.sin_neg_of_neg_of_neg_pi_lt h5.2 h5.1)
  · rw [peak] at h'
    obtain ⟨h6, h7, h8⟩ := strand_middle (δ := δ) j ⟨by linarith [h3.1], h4⟩
    have h9 : -Real.pi < peak m δ j - δ * u := by
      rw [peak]
      linarith [h3.1]
    have h10 : (strand m δ j u).im - δ * (strand m δ j u).re < 0 := by
      refine neg_of_mul_neg_left (h8 ▸ mul_neg_of_pos_of_neg (Real.exp_pos u)
        (Real.sin_neg_of_neg_of_neg_pi_lt (by rw [peak]; linarith) h9)) (Real.cos_arctan_pos δ).le
    exact ⟨by linarith, h7 ▸ h10⟩

/-- The distance from the centre. -/
theorem norm_strand (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) : ‖strand m δ j u‖ = Real.exp u := by
  rw [strand, spiral, Complex.norm_exp]
  simp

/-- The parameter on a string is the logarithm of the distance from the centre. -/
theorem log_norm_strand (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) : Real.log ‖strand m δ j u‖ = u := by
  rw [norm_strand, Real.log_exp]

/-- The strings do not pass through the centre. -/
theorem strand_ne_zero (m : ℕ) (δ : ℝ) (j : ℕ) (u : ℝ) : strand m δ j u ≠ 0 :=
  norm_pos_iff.1 (norm_strand m δ j u ▸ Real.exp_pos u)

/-- Different strings do not meet. -/
theorem strand_ne (h : i < j) (hj : j < 2 * m) (δ u : ℝ) : strand m δ i u ≠ strand m δ j u :=
    fun he => by
  have h1 := stringAngle_sub_mem h hj (δ * u)
  have h2 : Real.cos (stringAngle m i (δ * u) - stringAngle m j (δ * u)) = 1 := by
    have h3 := congrArg Complex.re he
    have h4 := congrArg Complex.im he
    rw [strand_re, strand_re, mul_right_inj' (Real.exp_pos u).ne'] at h3
    rw [strand_im, strand_im, mul_right_inj' (Real.exp_pos u).ne'] at h4
    rw [Real.cos_sub, h3, h4, ← pow_two, ← pow_two, Real.cos_sq_add_sin_sq]
  exact h1.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h1.1, Real.pi_pos]) h1.2).1 h2)

/-- The strings of a box that is turned. -/
def turned (m : ℕ) (δ : ℝ) : Set ℂ :=
  {w | w = 0 ∨ ∃ (j : Fin (2 * m)) (u : ℝ), strand m δ j u = w}

/-- A point lies on one string only. -/
theorem strand_injective {i j : Fin (2 * m)} (h : strand m δ i u = strand m δ j u) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd h (strand_ne h1 j.2 δ u)
  · exact h1
  · exact absurd h.symm (strand_ne h1 i.2 δ u)

/-- The strings parametrise their union. -/
theorem map_strand (j : Fin (2 * m)) (δ u : ℝ) :
    map (strand m δ j) (𝓝 u) = 𝓝[turned m δ] (strand m δ j u) := by
  have h0 := strand_ne_zero m δ j u
  refine map_nhds_eq_of_family (J := Fin (2 * m)) (γ := fun j => strand m δ j)
    (r := fun w => Real.log ‖w‖) (fun j => (contDiff_strand m δ j).continuous)
    (fun j u => log_norm_strand m δ j u)
    ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt)
    (fun i hi => strand_injective hi) ?_
  filter_upwards [eventually_ne_nhds h0] with w hw
  exact or_iff_right hw

/-- The union of the strings and the centre is closed. -/
theorem isClosed_turned (m : ℕ) (δ : ℝ) : IsClosed (turned m δ) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun w hw => ?_)
  have h0 : w ≠ 0 := fun h => hw (Or.inl h)
  have h1 : ∀ᶠ z in 𝓝 w, ∀ j : Fin (2 * m), strand m δ j (Real.log ‖z‖) - z ≠ 0 :=
    eventually_all.2 fun j => (((contDiff_strand m δ j).continuous.continuousAt.comp
      ((Real.continuousAt_log (norm_ne_zero_iff.2 h0)).comp continuous_norm.continuousAt)).sub
      continuousAt_id).eventually_ne fun h => hw (Or.inr ⟨j, _, sub_eq_zero.1 h⟩)
  filter_upwards [h1, eventually_ne_nhds h0] with z hz hz0
  rintro (h | ⟨j, u, rfl⟩)
  · exact hz0 h
  · exact hz j (by rw [log_norm_strand, sub_self])

/-! ### The maxima -/

/-- The maximum of the lower string `j`. -/
def top (m : ℕ) (δ : ℝ) (j : ℕ) : ℂ := strand m δ j (peak m δ j / δ)

/-- The maximum lies where the strings are turned with constant speed. -/
theorem peak_mem (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) :
    δ * (peak m δ j / δ) = peak m δ j ∧
      δ * (peak m δ j / δ) ∈ Ioo (-2 - Real.pi / 2 + bend m) (-2 - bend m) := by
  have h1 := markAngle_sub_mem_of_le h hj
  have h2 := Real.arctan_pos.2 hδ.pos
  have h3 := mul_div_cancel₀ (peak m δ j) hδ.pos.ne'
  refine ⟨h3, ?_, ?_⟩ <;> rw [h3, peak]
  · linarith [h1.1, hδ.arctan_lt, bend_le m]
  · linarith [h1.2, bend_pos m]

/-- The coordinates of the maximum. -/
theorem top_im (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) :
    (top m δ j).im = Real.exp (peak m δ j / δ) * Real.sin (Real.arctan δ) ∧
      (top m δ j).im = δ * (top m δ j).re := by
  obtain ⟨h1, h2⟩ := peak_mem hδ hj h
  obtain ⟨h3, -, h4⟩ := strand_middle j h2
  rw [h1, sub_self, Real.sin_zero, mul_zero] at h4
  rw [h1, sub_self, add_zero] at h3
  refine ⟨?_, sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (Real.cos_arctan_pos δ).ne')⟩
  rw [top, strand_im, h1, h3]

/-- The maxima lie above the centre. -/
theorem top_im_pos (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) : 0 < (top m δ j).im := by
  rw [(top_im hδ hj h).1, Real.sin_arctan]
  have := hδ.pos
  positivity

/-- The maxima are nondegenerate. -/
theorem isMaxAt_top (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) :
    IsMaxAt (turned m δ) (top m δ j) := by
  obtain ⟨-, h2⟩ := peak_mem hδ hj h
  have h3 := (top_im hδ hj h).2
  have h4 := top_im_pos hδ hj h
  have h5 := hδ.pos
  have d1 : ∀ᶠ t in 𝓝 (peak m δ j / δ),
      HasDerivAt (strand m δ j) ((1 - δ * Complex.I) * strand m δ j t) t := by
    have h6 : ∀ᶠ t in 𝓝 (peak m δ j / δ),
        δ * t ∈ Ioo (-2 - Real.pi / 2 + bend m) (-2 - bend m) :=
      (continuous_const_mul δ).continuousAt.eventually (Ioo_mem_nhds h2.1 h2.2)
    filter_upwards [h6] with t ht
    refine (hasDerivAt_strand m δ j t).congr_deriv ?_
    rw [(hasDerivAt_stringAngle j ht).deriv]
    push_cast
    ring
  have d2 : HasDerivAt (deriv (strand m δ j))
      ((1 - δ * Complex.I) * ((1 - δ * Complex.I) * top m δ j)) (peak m δ j / δ) :=
    (d1.self_of_nhds.const_mul (1 - δ * Complex.I)).congr_of_eventuallyEq
      (d1.mono fun t ht => ht.deriv)
  have d3 : deriv (strand m δ j) (peak m δ j / δ) = (1 - δ * Complex.I) * top m δ j :=
    d1.self_of_nhds.deriv
  have h6 : 0 < (top m δ j).re := pos_of_mul_pos_right (h3 ▸ h4) h5.le
  refine isMaxAt_of_map_nhds (contDiff_strand m δ j) (map_strand ⟨j, hj⟩ δ _) ?_ ?_ ?_
  · rw [d3]
    simpa using (by positivity : 0 < (top m δ j).re + δ * (top m δ j).im).ne'
  · rw [d3]
    simp
    linarith
  · rw [d2.deriv]
    simp
    nlinarith [mul_pos h5 (mul_pos h5 h4)]

/-- The height increases along a string up to its maximum. -/
theorem strictMonoOn_strand (hδ : IsSlow m δ) (hi : i < 2 * m) :
    StrictMonoOn (fun u => (strand m δ i u).im) {u | i < m ∨ u ≤ peak m δ i / δ} := by
  have hc : Continuous fun u => (strand m δ i u).im :=
    Complex.continuous_im.comp (contDiff_strand m δ i).continuous
  rcases lt_or_ge i m with h | h
  · exact (strictMono_of_deriv_pos fun u => (strand_rise hδ hi (Or.inl h)).2.2).strictMonoOn _
  · rw [show {u | i < m ∨ u ≤ peak m δ i / δ} = Iic (peak m δ i / δ) by ext; simp [h.not_gt]]
    refine strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun u hu => ?_
    rw [interior_Iic, mem_Iio, lt_div_iff₀' hδ.pos] at hu
    exact (strand_rise hδ hi (Or.inr hu)).2.2

/-- The points on the left of a maximum belong to the rising parts of the strings. -/
theorem left_top_iff (hδ : IsSlow m δ) (hi : i < 2 * m) (hj : j < 2 * m) (h : m ≤ j)
    (hu : (strand m δ i u).im = (top m δ j).im) :
    (strand m δ i u).re < (top m δ j).re ↔ i < m ∨ u < peak m δ i / δ := by
  rw [← mul_lt_mul_iff_right₀ hδ.pos, ← (top_im hδ hj h).2, ← hu, lt_div_iff₀' hδ.pos]
  refine ⟨fun h1 => ?_, fun h1 => (strand_rise hδ hi h1).2.1⟩
  by_contra! h2
  rcases h2.2.eq_or_lt with h3 | h3
  · have h4 := (top_im hδ hi h2.1).2
    rw [top, h3, mul_div_cancel_left₀ _ hδ.pos.ne'] at h4
    exact h1.ne' h4
  · exact lt_asymm h1 (strand_fall hδ hi h2.1 h3).1

/-- The maxima of the later strings are lower. -/
theorem top_im_lt (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ i) (h' : i < j) :
    (top m δ j).im < (top m δ i).im := by
  rw [(top_im hδ hj (h.trans h'.le)).1, (top_im hδ (h'.trans hj) h).1, Real.sin_arctan]
  have h1 := hδ.pos
  have h2 := markAngle_lt (n := 2 * m) h'
  gcongr
  rw [peak, peak]
  linarith

/-- Every string has at most one point on the left of a maximum. -/
theorem subsingleton_left_top (hδ : IsSlow m δ) (hi : i < 2 * m) (hj : j < 2 * m) (h : m ≤ j) :
    {u | (strand m δ i u).im = (top m δ j).im ∧
      (strand m δ i u).re < (top m δ j).re}.Subsingleton := fun _ ht _ hu =>
  (strictMonoOn_strand hδ hi).injOn (((left_top_iff hδ hi hj h ht.1).1 ht.2).imp_right le_of_lt)
    (((left_top_iff hδ hi hj h hu.1).1 hu.2).imp_right le_of_lt) (ht.1.trans hu.1.symm)

/-- The strings with a point on the left of a maximum are those before it. -/
theorem ncard_left_top (hδ : IsSlow m δ) (hi : i < 2 * m) (hj : j < 2 * m) (h : m ≤ j) :
    {u | (strand m δ i u).im = (top m δ j).im ∧ (strand m δ i u).re < (top m δ j).re}.ncard =
      if i < j then 1 else 0 := by
  have hpos := top_im_pos hδ hj h
  have hc : Continuous fun u => (strand m δ i u).im :=
    Complex.continuous_im.comp (contDiff_strand m δ i).continuous
  split_ifs with hij
  · obtain ⟨U, hU, hU'⟩ : ∃ U ∈ {u | i < m ∨ u ≤ peak m δ i / δ},
        (top m δ j).im < (strand m δ i U).im := by
      rcases lt_or_ge i m with h1 | h1
      · have h2 := Real.sin_pos_of_mem_Ioo (spokeAngle_mem_of_lt h1)
        obtain ⟨U, hU, hU0⟩ := (((Real.tendsto_exp_atTop.atTop_mul_const h2).eventually_gt_atTop
          (top m δ j).im).and (eventually_ge_atTop 0)).exists
        refine ⟨U, Or.inl h1, ?_⟩
        rwa [strand_im, stringAngle_of_ge (mul_nonneg hδ.pos.le hU0)]
      · exact ⟨_, Or.inr le_rfl, top_im_lt hδ hj h1 hij⟩
    obtain ⟨V, hV, hVU⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const hpos).and
      (eventually_le_atBot U)).exists
    have hV' : (strand m δ i V).im < (top m δ j).im :=
      ((Complex.im_le_norm _).trans_eq (norm_strand m δ i V)).trans_lt hV
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Ioo hVU hc.continuousOn ⟨hV', hU'⟩
    have hlt : i < m ∨ u < peak m δ i / δ := hU.imp_right fun h => hu.2.trans_le h
    exact ncard_eq_one.2 ((subsingleton_left_top hδ hi hj h).eq_empty_or_singleton.resolve_left
      (nonempty_iff_ne_empty.1 ⟨u, hu', (left_top_iff hδ hi hj h hu').2 hlt⟩))
  · have him : m ≤ i := h.trans (not_lt.1 hij)
    convert ncard_empty ℝ
    refine eq_empty_of_forall_notMem fun u hu => ?_
    have h1 := (left_top_iff hδ hi hj h hu.1).1 hu.2
    have h2 := strictMonoOn_strand hδ hi (h1.imp_right le_of_lt) (Or.inr le_rfl)
      (h1.resolve_left him.not_gt)
    have h3 : (top m δ i).im ≤ (top m δ j).im := by
      rcases (not_lt.1 hij).eq_or_lt with rfl | h4
      · exact le_rfl
      · exact (top_im_lt hδ hi h h4).le
    exact (h2.trans_le h3).ne hu.1

/-- The number of strings on the left of a maximum. -/
theorem leftCount_top (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) :
    leftCount (turned m δ) (top m δ j) = j := by
  rw [leftCount_eq_sum (S := turned m δ) (J := Fin (2 * m)) (γ := fun i => strand m δ i)
    (r := fun w => Real.log ‖w‖) (fun i u => log_norm_strand m δ i u)
    (fun i j u hu => strand_injective hu) (fun w hw _ => or_iff_right fun h0 => ?_) fun i =>
      (subsingleton_left_top hδ i.2 hj h).finite]
  · simp_rw [ncard_left_top hδ (Fin.is_lt _) hj h]
    rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hj.le, Nat.cast_id]
  · rw [h0] at hw
    exact (top_im_pos hδ hj h).ne hw

/-- All other points of the strings are regular. -/
theorem isRegularAt_strand (hδ : IsSlow m δ) (hj : j < 2 * m) (h : j < m ∨ u ≠ peak m δ j / δ) :
    IsRegularAt (turned m δ) (strand m δ j u) := by
  refine isRegularAt_of_map_nhds (contDiff_strand m δ j) (map_strand ⟨j, hj⟩ δ u) ?_
  have h1 : deriv (fun u => (strand m δ j u).im) u = (deriv (strand m δ j) u).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
      ((contDiff_strand m δ j).differentiable (by simp) u).hasDerivAt).deriv
  rw [← h1]
  rcases lt_or_ge j m with h2 | h2
  · exact (strand_rise hδ hj (Or.inl h2)).2.2.ne'
  · rcases (h.resolve_left h2.not_gt).lt_or_gt with h3 | h3
    · exact (strand_rise hδ hj (Or.inr ((lt_div_iff₀' hδ.pos).1 h3))).2.2.ne'
    · exact (strand_fall hδ hj h2 ((div_lt_iff₀' hδ.pos).1 h3)).2.ne

/-- At the height of a maximum the strings lie in the unit disc. -/
theorem norm_lt_one_of_im_eq (hδ : IsSlow m δ) (hj : j < 2 * m) (h : m ≤ j) {w : ℂ}
    (hw : w ∈ turned m δ) (hwj : w.im = (top m δ j).im) : ‖w‖ < 1 := by
  have hpos := top_im_pos hδ hj h
  obtain ⟨i, u, rfl⟩ := hw.resolve_left fun h0 => by
    rw [h0] at hwj
    exact hpos.ne hwj
  rw [norm_strand, Real.exp_lt_one_iff]
  by_contra! hu
  have hu' := mul_nonneg hδ.pos.le hu
  rcases lt_or_ge (i : ℕ) m with hi | hi
  · have h1 := hδ.lt_sin i i.2 (δ * u) (Or.inl hi)
    have h2 : (top m δ j).im ≤ δ := by
      have h3 : peak m δ j / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by linarith [(peak_mem hδ hj h).1 ▸ (peak_mem hδ hj h).2.2, bend_pos m]) hδ.pos.le
      rw [(top_im hδ hj h).1, Real.sin_arctan]
      exact (mul_le_of_le_one_left (div_nonneg hδ.pos.le (Real.sqrt_nonneg _))
        (Real.exp_le_one_iff.2 h3)).trans (div_le_self hδ.pos.le
          (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg δ))))
    rw [abs_of_pos (Real.sin_pos_of_mem_Ioo (stringAngle_mem_of_lt hi _))] at h1
    rw [strand_im] at hwj
    nlinarith [Real.one_le_exp hu, mul_nonneg hδ.pos.le (abs_nonneg
      (deriv (stringAngle m i) (δ * u))), hδ.pos]
  · have h1 := spokeAngle_mem_of_le hi
    rw [strand_im, stringAngle_of_ge hu'] at hwj
    exact absurd hwj ((mul_neg_of_pos_of_neg (Real.exp_pos u)
      (Real.sin_neg_of_neg_of_neg_pi_lt h1.2 h1.1)).trans hpos).ne

/-- On the horizontal line the strings lie on the right. -/
theorem re_nonneg_of_im_eq_zero (hδ : IsSlow m δ) {w : ℂ} (hw : w ∈ turned m δ) (h : w.im = 0) :
    0 ≤ w.re := by
  obtain rfl | ⟨j, u, rfl⟩ := hw
  · exact le_rfl
  by_cases h1 : (j : ℕ) < m ∨ δ * u < peak m δ j
  · exact absurd h (strand_rise hδ j.2 h1).1.ne'
  push Not at h1
  rcases h1.2.eq_or_lt with h2 | h2
  · have h3 := top_im_pos hδ j.2 h1.1
    rw [top, h2, mul_div_cancel_left₀ _ hδ.pos.ne'] at h3
    exact absurd h h3.ne'
  · have h3 := (strand_fall hδ j.2 h1.1 h2).1
    rw [h] at h3
    exact (pos_of_mul_pos_right h3 hδ.pos.le).le

/-- Near the centre the strings are rays to the marked points of a picture. -/
theorem mem_turned_iff (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-5 / δ)) :
    w ∈ turned m δ ↔ w ∈ cone (2 * m) := by
  have h1 : ∀ z, stretch 1 z = z := fun z => Complex.ext (by simp) (by simp)
  have h2 : ∀ (j : ℕ) (u : ℝ), u ≤ -5 / δ →
      Complex.exp (u + markAngle (2 * m) j * Complex.I) = strand m δ j u := fun j u hu => by
    rw [strand, spiral, zero_add, stringAngle_of_le ((le_div_iff₀' hδ).1 hu)]
  simp only [mem_cone_iff (Or.inl rfl), h1]
  refine or_congr_right (exists_congr fun j => exists_congr fun u => ⟨?_, ?_⟩)
  · rintro rfl
    rw [norm_strand, Real.exp_le_exp] at hw
    exact (h2 j u hw).symm
  · rintro rfl
    refine (h2 j u ?_).symm
    rw [Complex.norm_exp] at hw
    simpa using hw

/-- **The strings of a turned box, scanned upwards.** There are only maxima, as in a picture in
which the lower strings of a disc are led up on its right. -/
theorem exists_events (hδ : IsSlow m δ) :
    ∃ e : List ℂ, e.Pairwise (fun a b => a.im < b.im) ∧
    List.Forall₂ (fun g z => z ∈ turned m δ ∧ leftCount (turned m δ) z = g.pos ∧
      IsMaxAt (turned m δ) z) (ShadedPlanar.maxes (ι := ℕ) m m) e ∧
    (∀ z ∈ e, 0 < z.im ∧ ∀ w ∈ turned m δ, w.im = z.im → ‖w‖ < 1) ∧
    ∀ w ∈ turned m δ, w = 0 ∨ w ∈ e ∨ IsRegularAt (turned m δ) w := by
  refine ⟨(List.range m).reverse.map fun t => top m δ (m + t), ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine List.pairwise_lt_range.imp_of_mem fun ha hb hab => ?_
    rw [List.mem_range] at ha hb
    exact top_im_lt hδ (by omega) (by omega) (by omega)
  · rw [ShadedPlanar.maxes, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro t ht
    rw [List.mem_reverse, List.mem_range] at ht
    exact ⟨Or.inr ⟨⟨m + t, by omega⟩, _, rfl⟩, leftCount_top hδ (by omega) (by omega),
      isMaxAt_top hδ (by omega) (by omega)⟩
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_reverse, List.mem_range] at ht
    exact ⟨top_im_pos hδ (by omega) (by omega), fun w hw => norm_lt_one_of_im_eq hδ (by omega)
      (by omega) hw⟩
  · rintro w (rfl | ⟨j, u, rfl⟩)
    · exact Or.inl rfl
    refine Or.inr ?_
    by_cases h : (j : ℕ) < m ∨ u ≠ peak m δ j / δ
    · exact Or.inr (isRegularAt_strand hδ j.2 h)
    · push Not at h
      refine Or.inl (List.mem_map.2 ⟨j - m, ?_, ?_⟩)
      · rw [List.mem_reverse, List.mem_range]
        omega
      · rw [Nat.add_sub_cancel' h.1, h.2]
        rfl

end Checks.BoxTangle.Unwind
