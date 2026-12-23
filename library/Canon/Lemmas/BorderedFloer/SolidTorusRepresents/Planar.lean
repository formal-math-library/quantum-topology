/-
The polygonal disc with two holes as a round annulus with a band, and turns of a square.
-/
import Canon.Lemmas.Manifold3.HeegaardSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

/-!
# An annulus with a band

The polygonal disc with two holes is the union of its part `re ≤ 3/4`, an annulus swept out by
the directions about the first hole, and a band that runs round the second hole from one foot on
the line `re = 3/4` to the other.

## Main results

* `BorderedFloer.PlanarBand.annulus_spec`, `BorderedFloer.PlanarBand.exists_annulusPoint`: the
  annulus.
* `BorderedFloer.PlanarBand.band_spec`, `BorderedFloer.PlanarBand.exists_bandPoint`: the band.
* `BorderedFloer.PlanarBand.squareTurn`: the turns of a square.
-/

open scoped Real Topology
open Set Complex Filter Manifold3.SphereSplitting

noncomputable section

namespace BorderedFloer.PlanarBand

/-! ### Turns of a square -/

/-- The larger of the absolute values of the two coordinates. -/
def side (w : ℂ) : ℝ := max |w.re| |w.im|

/-- The turn by `b` that carries every square about the origin onto itself. -/
def squareTurn (b : ℝ) (w : ℂ) : ℂ :=
  ((side w / side (exp ((b : ℂ) * I) * w) : ℝ) : ℂ) * (exp ((b : ℂ) * I) * w)

/-- Only the origin has no size. -/
theorem side_pos {w : ℂ} (hw : w ≠ 0) : 0 < side w := by
  by_contra h
  refine hw (Complex.ext ?_ ?_) <;>
    exact abs_eq_zero.1 (le_antisymm (by
      have := not_lt.1 h
      have := le_max_left |w.re| |w.im|
      have := le_max_right |w.re| |w.im|
      simp only [side] at *
      linarith) (abs_nonneg _))

/-- Positive factors pass through the size. -/
theorem side_smul {c : ℝ} (hc : 0 ≤ c) (w : ℂ) : side ((c : ℂ) * w) = c * side w := by
  simp only [side, re_ofReal_mul, im_ofReal_mul, abs_mul, abs_of_nonneg hc]
  exact (mul_max_of_nonneg _ _ hc).symm

/-- The size is at most the norm. -/
theorem side_le_norm (w : ℂ) : side w ≤ ‖w‖ := max_le (abs_re_le_norm w) (abs_im_le_norm w)

/-- The norm is at most twice the size. -/
theorem norm_le_side (w : ℂ) : ‖w‖ ≤ 2 * side w := by
  have := norm_le_abs_re_add_abs_im w
  have := le_max_left |w.re| |w.im|
  have := le_max_right |w.re| |w.im|
  simp only [side]
  linarith

/-- Size depends continuously on the point. -/
theorem continuous_side : Continuous side := continuous_re.abs.max continuous_im.abs

/-- A turn keeps the size. -/
theorem side_squareTurn (b : ℝ) (w : ℂ) : side (squareTurn b w) = side w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [squareTurn, side]
  have h := side_pos (mul_ne_zero (exp_ne_zero ((b : ℂ) * I)) hw)
  rw [squareTurn, side_smul (div_nonneg (side_pos hw).le h.le), div_mul_cancel₀ _ h.ne']

/-- The opposite turn undoes a turn. -/
theorem squareTurn_neg_squareTurn (b : ℝ) (w : ℂ) : squareTurn (-b) (squareTurn b w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [squareTurn]
  have h := side_pos (mul_ne_zero (exp_ne_zero ((b : ℂ) * I)) hw)
  have hw' := side_pos hw
  set c : ℝ := side w / side (exp ((b : ℂ) * I) * w) with hc
  have hc0 : 0 < c := div_pos hw' h
  have he : exp (((-b : ℝ) : ℂ) * I) * squareTurn b w = (c : ℂ) * w := by
    rw [squareTurn, ← hc, show exp (((-b : ℝ) : ℂ) * I) * ((c : ℂ) * (exp ((b : ℂ) * I) * w)) =
      (c : ℂ) * w * (exp (((-b : ℝ) : ℂ) * I) * exp ((b : ℂ) * I)) by ring, ← exp_add]
    push_cast
    simp
  have hr : side (squareTurn b w) / side ((c : ℂ) * w) * c = 1 := by
    rw [side_squareTurn, side_smul hc0.le]
    field_simp
  calc squareTurn (-b) (squareTurn b w)
      = ((side (squareTurn b w) / side ((c : ℂ) * w) : ℝ) : ℂ) * ((c : ℂ) * w) := by
        rw [← he]; rfl
    _ = w := by rw [← mul_assoc, ← ofReal_mul, hr, ofReal_one, one_mul]

/-- The turn by zero does nothing. -/
theorem squareTurn_zero (w : ℂ) : squareTurn 0 w = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [squareTurn]
  · simp [squareTurn, (side_pos hw).ne']

/-- The turn by a half turn is the negative. -/
theorem squareTurn_pi (w : ℂ) : squareTurn π w = -w := by
  have h : side (-w) = side w := by simp [side]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [squareTurn]
  · simp [squareTurn, exp_pi_mul_I, h, (side_pos hw).ne']

/-- A turn depends continuously on the angle and the point. -/
theorem continuous_squareTurn : Continuous fun p : ℝ × ℂ => squareTurn p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨b, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : squareTurn b 0 = 0 := by simp [squareTurn]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun q : ℝ × ℂ => 2 * ‖q.2‖) (fun q => (norm_le_side _).trans
      (by rw [side_squareTurn]; exact mul_le_mul_of_nonneg_left (side_le_norm _) two_pos.le)) ?_
    simpa using ((continuous_snd.norm).tendsto ((b, (0 : ℂ)))).const_mul (2 : ℝ)
  · unfold squareTurn
    have he : Continuous fun q : ℝ × ℂ => exp ((q.1 : ℂ) * I) * q.2 := by fun_prop
    have hd : (side ∘ fun q : ℝ × ℂ => exp ((q.1 : ℂ) * I) * q.2) (b, w) ≠ 0 :=
      (side_pos (mul_ne_zero (exp_ne_zero _) hw)).ne'
    exact (continuous_ofReal.continuousAt.comp
        (((continuous_side.comp continuous_snd).continuousAt).div
      ((continuous_side.comp he).continuousAt) hd)).mul he.continuousAt

/-! ### The angles of the feet -/

/-- Half the angle of a foot. -/
def footHalf : ℝ := (π / 4 - Real.arctan (1 / 3)) / 2

/-- The angle in the middle of a foot. -/
def footMid : ℝ := (π / 4 + Real.arctan (1 / 3)) / 2

/-- The feet are short and in the first quarter. -/
theorem footHalf_pos : 0 < footHalf ∧ footHalf < π / 4 ∧ footMid + footHalf = π / 4 ∧
    footMid - footHalf = Real.arctan (1 / 3) := by
  have h1 : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
  have h2 : Real.arctan (1 / 3) < π / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num)
  unfold footHalf footMid
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]

/-- The height on the line `re = 3/4` at a proportion of the foot, from one quarter. -/
def footStep (η : ℝ) : ℝ := (3 * Real.tan (footMid + footHalf * η) - 1) / 2

/-- Across the foot the angle is in the first quarter. -/
theorem footAngle_mem {η : ℝ} (h : η ∈ Icc (-1 : ℝ) 1) :
    footMid + footHalf * η ∈ Icc (Real.arctan (1 / 3)) (π / 4) := by
  obtain ⟨h1, -, h3, h4⟩ := footHalf_pos
  constructor <;> nlinarith [h.1, h.2]

/-- The tangent at the two ends and between them. -/
theorem footStep_spec {η : ℝ} (h : η ∈ Icc (-1 : ℝ) 1) :
    footStep η ∈ Icc (0 : ℝ) 1 ∧ (footStep η = 0 ↔ η = -1) ∧ (footStep η = 1 ↔ η = 1) ∧
      (∀ η' ∈ Icc (-1 : ℝ) 1, footStep η = footStep η' → η = η') := by
  obtain ⟨h1, -, h3, h4⟩ := footHalf_pos
  have hmono : StrictMonoOn footStep (Icc (-1 : ℝ) 1) := fun a ha b hb hab => by
    have hA : ∀ c ∈ Icc (-1 : ℝ) 1, footMid + footHalf * c ∈
        Ioo (-(π / 2)) (π / 2) := fun c hc => by
      obtain ⟨u1, u2⟩ := footAngle_mem hc
      have : 0 < Real.arctan (1 / 3) := Real.arctan_pos.2 (by norm_num)
      constructor <;> linarith [Real.pi_pos]
    have := Real.strictMonoOn_tan (hA a ha) (hA b hb) (by nlinarith)
    simp only [footStep]
    linarith
  have e0 : footStep (-1) = 0 := by
    rw [footStep, show footMid + footHalf * -1 = footMid - footHalf by ring, h4, Real.tan_arctan]
    norm_num
  have e1 : footStep 1 = 1 := by
    rw [footStep, mul_one, h3, Real.tan_pi_div_four]
    norm_num
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨⟨e0 ▸ hmono.monotoneOn hl h h.1, e1 ▸ hmono.monotoneOn h hr h.2⟩,
    ⟨fun e => hmono.injOn h hl (e.trans e0.symm), fun e => e ▸ e0⟩,
    ⟨fun e => hmono.injOn h hr (e.trans e1.symm), fun e => e ▸ e1⟩,
    fun η' h' e => hmono.injOn h h' e⟩

/-- Every step between zero and one is that of a proportion of the foot. -/
theorem exists_footStep {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ η ∈ Icc (-1 : ℝ) 1, footStep η = s := by
  obtain ⟨h1, -, h3, h4⟩ := footHalf_pos
  have ha : Real.arctan (1 / 3) ≤ Real.arctan ((2 * s + 1) / 3) :=
    Real.arctan_strictMono.monotone (by linarith [hs.1])
  have hb : Real.arctan ((2 * s + 1) / 3) ≤ π / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone (by linarith [hs.2])
  refine ⟨(Real.arctan ((2 * s + 1) / 3) - footMid) / footHalf,
    ⟨(le_div_iff₀ h1).2 (by linarith), (div_le_iff₀ h1).2 (by linarith)⟩, ?_⟩
  rw [footStep, mul_div_cancel₀ _ h1.ne', add_sub_cancel, Real.tan_arctan]
  ring

/-! ### The annulus about the first hole -/

/-- The gauge of the square about the first hole. -/
def inner (q : ℂ) : ℝ := 4 * side q

/-- The gauge of the trapezoid cut off at `re = 3/4`. -/
def outer (q : ℂ) : ℝ :=
  max (max (-4 / 9 * q.re) (4 / 3 * q.re))
    (max (4 / 9 * (q.re + 2 * q.im)) (4 / 9 * (q.re - 2 * q.im)))

/-- Positive factors pass through the outer gauge. -/
theorem outer_smul {c : ℝ} (hc : 0 ≤ c) (q : ℂ) : outer ((c : ℂ) * q) = c * outer q := by
  simp only [outer, re_ofReal_mul, im_ofReal_mul, mul_max_of_nonneg _ _ hc]
  ring_nf

/-- The outer gauge is positive and below the inner one. -/
theorem outer_lt_inner {q : ℂ} (hq : q ≠ 0) : 0 < outer q ∧ outer q < inner q := by
  have hs := side_pos hq
  have h1 := le_max_left |q.re| |q.im|
  have h2 := le_max_right |q.re| |q.im|
  simp only [side] at hs
  refine ⟨?_, ?_⟩
  · by_contra h
    simp only [outer, not_lt, max_le_iff] at h
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := h
    exact hq (Complex.ext (by simp; linarith) (by simp; linarith))
  · simp only [outer, inner, side, max_lt_iff]
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The outer gauge is at most one on the trapezoid left of `re = 3/4`. -/
theorem outer_le_one_iff (q : ℂ) :
    outer q ≤ 1 ↔ q ∈ trapezoid 2 ∧ q.re ≤ 3 / 4 := by
  simp only [outer, max_le_iff, trapezoid, mem_ofPred_eq, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨u1, u2⟩, u3, u4⟩
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨u1, u2, u3, u4⟩, u5⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The inner gauge is below one in the open square. -/
theorem inner_lt_one_iff (q : ℂ) : inner q < 1 ↔ |q.re| < 1 / 4 ∧ |q.im| < 1 / 4 := by
  rw [inner, side, ← max_lt_iff]
  constructor <;> intro h <;> linarith

/-- The point of the annulus in the direction `U` at the proportion `s`. -/
def annulusPoint (U : ℂ) (s : ℝ) : ℂ := (((1 - s) / inner U + s / outer U : ℝ) : ℂ) * U

/-- The annulus: its gauges. -/
theorem annulus_spec {U : ℂ} (hU : ‖U‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 ≤ inner (annulusPoint U s) ∧ (inner (annulusPoint U s) = 1 ↔ s = 0)) ∧
      (outer (annulusPoint U s) ≤ 1 ∧ (outer (annulusPoint U s) = 1 ↔ s = 1)) ∧
      ∀ V, ∀ s' ∈ Icc (0 : ℝ) 1, ‖V‖ = 1 → annulusPoint U s = annulusPoint V s' →
        U = V ∧ s = s' := by
  have pos : ∀ {U : ℂ}, ‖U‖ = 1 → 0 < outer U ∧ outer U < inner U ∧ 0 < inner U := fun {U} hU =>
    have h := outer_lt_inner (q := U) fun h => by simp [h] at hU
    ⟨h.1, h.2, h.1.trans h.2⟩
  have cpos : ∀ {U : ℂ}, ‖U‖ = 1 → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      0 < (1 - s) / inner U + s / outer U := fun {U} hU {s} hs => by
    obtain ⟨ho, -, hi⟩ := pos hU
    rcases hs.1.eq_or_lt with rfl | h
    · simp [hi]
    · exact add_pos_of_nonneg_of_pos (div_nonneg (by linarith [hs.2]) hi.le) (div_pos h ho)
  obtain ⟨ho, hlt, hi⟩ := pos hU
  have hc := cpos hU hs
  set c : ℝ := (1 - s) / inner U + s / outer U with hcdef
  have hd : 0 < 1 / outer U - 1 / inner U := by
    have := one_div_lt_one_div_of_lt ho hlt
    linarith
  have ei : inner (annulusPoint U s) = 1 + s * (inner U * (1 / outer U - 1 / inner U)) := by
    have hin : inner ((c : ℂ) * U) = c * inner U := by
      simp only [inner, side_smul hc.le]
      ring
    rw [annulusPoint, ← hcdef, hin, hcdef]
    field_simp
    ring
  have eo : outer (annulusPoint U s) = 1 - (1 - s) * (outer U * (1 / outer U - 1 / inner U)) := by
    rw [annulusPoint, ← hcdef, outer_smul hc.le, hcdef]
    field_simp
    ring
  have k1 : 0 < inner U * (1 / outer U - 1 / inner U) := mul_pos hi hd
  have k2 : 0 < outer U * (1 / outer U - 1 / inner U) := mul_pos ho hd
  refine ⟨⟨by rw [ei]; linarith [mul_nonneg hs.1 k1.le], ?_⟩,
    ⟨by rw [eo]; nlinarith [hs.2], ?_⟩, fun V s' hs' hV e => ?_⟩
  · rw [ei]
    exact ⟨fun h => (mul_eq_zero.1 (by linarith)).resolve_right k1.ne', fun h => by simp [h]⟩
  · rw [eo]
    exact ⟨fun h => by
      have := (mul_eq_zero.1 (show (1 - s) * _ = 0 by linarith)).resolve_right k2.ne'
      linarith, fun h => by simp [h]⟩
  · rw [annulusPoint, annulusPoint, ← hcdef] at e
    have hn := congrArg (fun q : ℂ => ‖q‖) e
    simp only [norm_mul, norm_real, hU, hV, mul_one, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (cpos hV hs').le] at hn
    have hUV : U = V := mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') (e.trans (by rw [← hn]))
    subst hUV
    refine ⟨rfl, ?_⟩
    by_contra hne
    have : (s - s') * (1 / outer U - 1 / inner U) = 0 := by
      rw [hcdef] at hn
      field_simp at hn ⊢
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hne (sub_eq_zero.1 h)
    · exact hd.ne' h

/-- The annulus fills what lies between the gauges. -/
theorem exists_annulusPoint {q : ℂ} (hi : 1 ≤ inner q) (ho : outer q ≤ 1) :
    ∃ U, ∃ s ∈ Icc (0 : ℝ) 1, ‖U‖ = 1 ∧ annulusPoint U s = q := by
  have hq : q ≠ 0 := fun h => by
    rw [h] at hi
    simp [inner, side] at hi
    linarith
  have hn := norm_pos_iff.2 hq
  set U : ℂ := ((‖q‖⁻¹ : ℝ) : ℂ) * q with hUdef
  have hU : ‖U‖ = 1 := by
    rw [hUdef, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne']
  obtain ⟨o0, olt⟩ := outer_lt_inner (q := U) fun h => by simp [h] at hU
  have i0 := o0.trans olt
  have eq : q = (‖q‖ : ℂ) * U := by
    rw [hUdef, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hn.ne', ofReal_one, one_mul]
  rw [eq, inner, side_smul hn.le, ← mul_assoc, mul_comm (4 : ℝ), mul_assoc, ← inner] at hi
  rw [eq, outer_smul hn.le] at ho
  set d := 1 / outer U - 1 / inner U with hd
  have hd0 : 0 < d := by
    have := one_div_lt_one_div_of_lt o0 olt
    rw [hd]
    linarith
  have l1 : 1 / inner U ≤ ‖q‖ := (div_le_iff₀ i0).2 hi
  have l2 : ‖q‖ ≤ 1 / outer U := (le_div_iff₀ o0).2 ho
  refine ⟨U, (‖q‖ - 1 / inner U) / d,
    ⟨div_nonneg (by linarith) hd0.le, (div_le_one hd0).2 (by rw [hd]; linarith)⟩, hU, ?_⟩
  conv_rhs => rw [eq]
  rw [annulusPoint]
  congr 2
  rw [show (1 - (‖q‖ - 1 / inner U) / d) / inner U + (‖q‖ - 1 / inner U) / d / outer U =
    1 / inner U + (‖q‖ - 1 / inner U) / d * d by rw [hd]; ring, div_mul_cancel₀ _ hd0.ne']
  ring

/-- Towards the right the outer gauge is that of the line `re = 3/4`. -/
theorem annulusPoint_foot {U : ℂ} (h : |U.im| ≤ U.re) (h0 : 0 < U.re) :
    annulusPoint U 1 = ⟨3 / 4, 3 / 4 * (U.im / U.re)⟩ := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have e : outer U = 4 / 3 * U.re := by
    simp only [outer]
    rw [max_eq_right (show -4 / 9 * U.re ≤ 4 / 3 * U.re by linarith)]
    refine max_eq_left (max_le ?_ ?_) <;> linarith
  rw [annulusPoint, e]
  apply Complex.ext <;> simp only [re_ofReal_mul, im_ofReal_mul, sub_self, zero_div, zero_add] <;>
    field_simp

/-! ### The band round the second hole -/

/-- How far along the band a point has got towards the far side, from either end. -/
def bandReach (σ : ℝ) : ℝ := min 1 (min (3 * σ) (3 * (1 - σ)))

/-- The point of the band at the proportion `σ` along and `s` across. -/
def bandPoint (σ s : ℝ) : ℂ :=
  ⟨3 / 4 + bandReach σ * (1 + s) / 2,
    max (-1) (min 1 (3 - 6 * σ)) / 4 + (max 0 (1 - 3 * σ) - max 0 (3 * σ - 2)) * s / 2⟩

/-- The band in its three parts. -/
theorem bandPoint_cases {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (σ ≤ 1 / 3 → bandPoint σ s = ⟨3 / 4 + 3 * σ * (1 + s) / 2, 1 / 4 + (1 - 3 * σ) * s / 2⟩) ∧
    (1 / 3 ≤ σ → σ ≤ 2 / 3 → bandPoint σ s = ⟨5 / 4 + s / 2, (3 - 6 * σ) / 4⟩) ∧
    (2 / 3 ≤ σ → bandPoint σ s =
      ⟨3 / 4 + 3 * (1 - σ) * (1 + s) / 2, -(1 / 4) - (3 * σ - 2) * s / 2⟩) := by
  obtain ⟨h0, h1⟩ := hσ
  simp only [bandPoint, bandReach]
  refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [min_eq_left (show 3 * σ ≤ 3 * (1 - σ) by linarith), min_eq_right (by linarith),
      max_eq_right (show 0 ≤ 1 - 3 * σ by linarith), max_eq_left (show 3 * σ - 2 ≤ 0 by linarith),
      min_eq_left (show 1 ≤ 3 - 6 * σ by linarith), max_eq_right (by norm_num), sub_zero]
  · rw [min_eq_left (show 1 ≤ min (3 * σ) (3 * (1 - σ)) from le_min (by linarith) (by linarith)),
      max_eq_left (show 1 - 3 * σ ≤ 0 by linarith), max_eq_left (show 3 * σ - 2 ≤ 0 by linarith),
      min_eq_right (show 3 - 6 * σ ≤ 1 by linarith),
      max_eq_right (show -1 ≤ 3 - 6 * σ by linarith)]
    congr 1 <;> ring
  · rw [min_eq_right (show 3 * (1 - σ) ≤ 3 * σ by linarith), min_eq_right (by linarith),
      max_eq_left (show 1 - 3 * σ ≤ 0 by linarith), max_eq_right (show 0 ≤ 3 * σ - 2 by linarith),
      min_eq_right (show 3 - 6 * σ ≤ 1 by linarith),
      max_eq_left (show 3 - 6 * σ ≤ -1 by linarith)]
    congr 1
    ring

/-- Coordinates `(t (1 + l), l (1 - t))` on the unit square determine the point. -/
theorem bilinear_inj {t l t' l' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hl : l ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hl' : l' ∈ Icc (0 : ℝ) 1)
    (e1 : t * (1 + l) = t' * (1 + l')) (e2 : l * (1 - t) = l' * (1 - t')) : t = t' ∧ l = l' := by
  have hs : t + l = t' + l' := by linarith
  have h : (l - l') * (l + l' + 1 - (t + l)) = 0 := by
    linear_combination e2 + l' * hs
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨by linarith, by linarith⟩
  · obtain ⟨a, b⟩ : t = 1 + l' ∧ t' = 1 + l := ⟨by linarith, by linarith⟩
    exact ⟨by linarith [ht.2, ht'.2, hl.1, hl'.1], by linarith [ht.2, ht'.2, hl.1, hl'.1]⟩

/-- Every point of the triangle `A + 2 B ≤ 2` has such coordinates. -/
theorem exists_bilinear {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A + 2 * B ≤ 2) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ l ∈ Icc (0 : ℝ) 1, t * (1 + l) = A ∧ l * (1 - t) = B := by
  set c := A + B with hc
  set l := (c - 1 + √((1 - c) ^ 2 + 4 * B)) / 2 with hl
  have hsq := Real.sq_sqrt (show 0 ≤ (1 - c) ^ 2 + 4 * B by positivity)
  have hs0 := Real.sqrt_nonneg ((1 - c) ^ 2 + 4 * B)
  have root : l * l + (1 - c) * l = B := by
    rw [hl]
    linear_combination hsq / 4
  have hge : |1 - c| ≤ √((1 - c) ^ 2 + 4 * B) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  obtain ⟨g1, g2⟩ := abs_le.1 hge
  have l0 : 0 ≤ l := by rw [hl]; linarith
  have l1 : c - 1 ≤ l := by rw [hl]; linarith
  have l2 : l ≤ 1 := by
    rw [hl, div_le_one two_pos]
    have : √((1 - c) ^ 2 + 4 * B) ≤ 3 - c := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have l3 : l ≤ c := by
    rw [hl]
    have : √((1 - c) ^ 2 + 4 * B) ≤ 1 + c := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  exact ⟨c - l, ⟨by linarith, by linarith⟩, l, ⟨l0, l2⟩, by linarith, by linarith⟩

/-- The band: where it lies, what its edges are, and that it does not overlap itself. -/
theorem band_spec {σ s : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (bandPoint σ s ∈ trapezoid 2 ∧ 3 / 4 ≤ (bandPoint σ s).re ∧
      ¬(|(bandPoint σ s).re - 1| < 1 / 4 ∧ |(bandPoint σ s).im| < 1 / 4)) ∧
    ((bandPoint σ s).re = 3 / 4 ↔ σ = 0 ∨ σ = 1) ∧
    (bandPoint σ s ∉ interior (trapezoid 2) ↔ s = 1) ∧
    (|(bandPoint σ s).re - 1| ≤ 1 / 4 ∧ |(bandPoint σ s).im| ≤ 1 / 4 ↔ s = 0) := by
  obtain ⟨h0, h1⟩ := hσ
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨c1, c2, c3⟩ := bandPoint_cases ⟨h0, h1⟩ s
  rw [interior_trapezoid]
  simp only [mem_ofPred_eq, trapezoid, Nat.cast_ofNat]
  rcases le_total σ (1 / 3) with h | h
  · rw [c1 h]
    have p1 : 0 ≤ (1 - 3 * σ) * s := mul_nonneg (by linarith) s0
    have p2 : 0 ≤ σ * (1 + s) := mul_nonneg h0 (by linarith)
    have p3 : σ * (1 + s) ≤ 1 / 3 * (1 + s) := mul_le_mul_of_nonneg_right h (by linarith)
    have p4 : (1 - 3 * σ) * s ≤ 1 - 3 * σ := mul_le_of_le_one_right (by linarith) s1
    refine ⟨⟨⟨by linarith, by linarith, by nlinarith, by linarith⟩, by linarith,
      fun e => ?_⟩, ?_, ?_, ?_⟩
    · have := (abs_lt.1 e.2).2
      linarith
    · constructor
      · intro e
        left
        have : σ * (1 + s) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      · rintro (rfl | rfl) <;> linarith
    · constructor
      · intro e
        by_contra hne
        have s1' : s < 1 := s1.lt_of_ne hne
        exact e ⟨by linarith, by nlinarith, by nlinarith, by linarith⟩
      · rintro rfl ⟨-, e2, e3, -⟩
        nlinarith
    · constructor
      · rintro ⟨e1, e2⟩
        have e1 := (abs_le.1 e1).2
        have e2 := (abs_le.1 e2).2
        by_contra hne
        have : 0 < s := s0.lt_of_ne (Ne.symm hne)
        have h3 : 1 - 3 * σ = 0 := (mul_eq_zero.1
            (show (1 - 3 * σ) * s = 0 by linarith)).resolve_right
          this.ne'
        nlinarith
      · rintro rfl
        simp only [mul_zero, add_zero, zero_div, mul_one]
        constructor <;> rw [abs_le] <;> constructor <;> linarith
  rcases le_total σ (2 / 3) with h' | h'
  · rw [c2 h h']
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith,
      fun e => ?_⟩, ?_, ?_, ?_⟩
    · have := (abs_lt.1 e.1).2
      linarith
    · constructor
      · intro e; linarith
      · rintro (rfl | rfl) <;> linarith
    · constructor
      · intro e
        by_contra hne
        exact e ⟨by linarith, by linarith [s1.lt_of_ne hne], by linarith [s1.lt_of_ne hne],
          by linarith [s1.lt_of_ne hne]⟩
      · rintro rfl ⟨-, e2, -, -⟩
        linarith
    · constructor
      · rintro ⟨e1, -⟩
        linarith [(abs_le.1 e1).2]
      · rintro rfl
        constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [c3 h']
    have p1 : 0 ≤ (3 * σ - 2) * s := mul_nonneg (by linarith) s0
    have p2 : 0 ≤ (1 - σ) * (1 + s) := mul_nonneg (by linarith) (by linarith)
    have p3 : (1 - σ) * (1 + s) ≤ 1 / 3 * (1 + s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have p4 : (3 * σ - 2) * s ≤ 3 * σ - 2 := mul_le_of_le_one_right (by linarith) s1
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by nlinarith⟩, by linarith,
      fun e => ?_⟩, ?_, ?_, ?_⟩
    · have := (abs_lt.1 e.2).1
      linarith
    · constructor
      · intro e
        right
        have : (1 - σ) * (1 + s) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right (by linarith)]
      · rintro (rfl | rfl) <;> linarith
    · constructor
      · intro e
        by_contra hne
        have s1' : s < 1 := s1.lt_of_ne hne
        exact e ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩
      · rintro rfl ⟨-, e2, -, e4⟩
        nlinarith
    · constructor
      · rintro ⟨e1, e2⟩
        have e1 := (abs_le.1 e1).2
        have e2 := (abs_le.1 e2).1
        by_contra hne
        have : 0 < s := s0.lt_of_ne (Ne.symm hne)
        have h3 : 3 * σ - 2 = 0 := (mul_eq_zero.1
            (show (3 * σ - 2) * s = 0 by linarith)).resolve_right
          this.ne'
        nlinarith
      · rintro rfl
        simp only [mul_zero, sub_zero, zero_div, mul_one, add_zero]
        constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The band does not overlap itself. -/
theorem bandPoint_inj {σ s σ' s' : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hσ' : σ' ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (e : bandPoint σ s = bandPoint σ' s') :
    σ = σ' ∧ s = s' := by
  obtain ⟨a1, a2, a3⟩ := bandPoint_cases hσ s
  obtain ⟨b1, b2, b3⟩ := bandPoint_cases hσ' s'
  have hr := congrArg re e
  have hi := congrArg im e
  obtain ⟨σ0, σ1⟩ := hσ
  obtain ⟨τ0, τ1⟩ := hσ'
  have ps : 0 ≤ s ∧ s ≤ 1 := hs
  have ps' : 0 ≤ s' ∧ s' ≤ 1 := hs'
  rcases lt_or_ge σ (1 / 3) with h | h
  · rcases le_total σ' (1 / 3) with h' | h'
    · rw [a1 h.le, b1 h'] at hr hi
      obtain ⟨p, q⟩ := bilinear_inj (t := 3 * σ) (t' := 3 * σ') ⟨by linarith, by linarith⟩ hs
        ⟨by linarith, by linarith⟩ hs' (by linarith) (by linarith)
      exact ⟨by linarith, q⟩
    · exfalso
      rw [a1 h.le] at hr hi
      have p1 : 0 ≤ (1 - 3 * σ) * s := mul_nonneg (by linarith) ps.1
      rcases le_total σ' (2 / 3) with h'' | h''
      · rw [b2 h' h''] at hr hi
        have : s = 0 := (mul_eq_zero.1 (show (1 - 3 * σ) * s = 0 by linarith)).resolve_left
          (by linarith)
        subst this
        linarith
      · rw [b3 h''] at hi
        linarith [mul_nonneg (show 0 ≤ 3 * σ' - 2 by linarith) ps'.1]
  rcases le_or_gt σ (2 / 3) with h1 | h1
  · rw [a2 h h1] at hr hi
    rcases lt_or_ge σ' (1 / 3) with h' | h'
    · exfalso
      rw [b1 h'.le] at hr hi
      have : s' = 0 := (mul_eq_zero.1 (show (1 - 3 * σ') * s' = 0 by
        linarith [mul_nonneg (show 0 ≤ 1 - 3 * σ' by linarith) ps'.1])).resolve_left (by linarith)
      subst this
      linarith
    rcases le_or_gt σ' (2 / 3) with h'' | h''
    · rw [b2 h' h''] at hr hi
      exact ⟨by linarith, by linarith⟩
    · exfalso
      rw [b3 h''.le] at hr hi
      have : s' = 0 := (mul_eq_zero.1 (show (3 * σ' - 2) * s' = 0 by
        linarith [mul_nonneg (show 0 ≤ 3 * σ' - 2 by linarith) ps'.1])).resolve_left (by linarith)
      subst this
      linarith
  · rcases le_total (2 / 3) σ' with h' | h'
    · rw [a3 h1.le, b3 h'] at hr hi
      obtain ⟨p, q⟩ := bilinear_inj (t := 3 * (1 - σ)) (t' := 3 * (1 - σ'))
        ⟨by linarith, by linarith⟩ hs ⟨by linarith, by linarith⟩ hs' (by linarith) (by linarith)
      exact ⟨by linarith, q⟩
    · exfalso
      rw [a3 h1.le] at hr hi
      have p1 : 0 ≤ (3 * σ - 2) * s := mul_nonneg (by linarith) ps.1
      rcases le_total (1 / 3) σ' with h'' | h''
      · rw [b2 h'' h'] at hr hi
        have : s = 0 := (mul_eq_zero.1 (show (3 * σ - 2) * s = 0 by linarith)).resolve_left
          (by linarith)
        subst this
        linarith
      · rw [b1 h''] at hi
        linarith [mul_nonneg (show 0 ≤ 1 - 3 * σ' by linarith) ps'.1]

/-- The band fills what is left of the polygonal disc right of `re = 3/4`. -/
theorem exists_bandPoint {q : ℂ} (hq : q ∈ trapezoid 2) (h : 3 / 4 ≤ q.re)
    (hh : 1 / 4 ≤ |q.im| ∨ 5 / 4 ≤ q.re) :
    ∃ σ ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, bandPoint σ s = q := by
  simp only [trapezoid, mem_ofPred_eq, Nat.cast_ofNat] at hq
  obtain ⟨-, q2, q3, q4⟩ := hq
  rcases le_or_gt (1 / 4) q.im with hp | hp
  · obtain ⟨t, ht, l, hl, e1, e2⟩ := exists_bilinear (A := 2 * (q.re - 3 / 4))
      (B := 2 * (q.im - 1 / 4)) (by linarith) (by linarith) (by linarith)
    refine ⟨t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, l, hl, ?_⟩
    rw [(bandPoint_cases ⟨by linarith [ht.1], by linarith [ht.2]⟩ l).1 (by linarith [ht.2])]
    apply Complex.ext <;> simp only <;> linarith
  rcases le_or_gt q.im (-(1 / 4)) with hm | hm
  · obtain ⟨t, ht, l, hl, e1, e2⟩ := exists_bilinear (A := 2 * (q.re - 3 / 4))
      (B := 2 * (-q.im - 1 / 4)) (by linarith) (by linarith) (by linarith)
    refine ⟨1 - t / 3, ⟨by linarith [ht.2], by linarith [ht.1]⟩, l, hl, ?_⟩
    rw [(bandPoint_cases ⟨by linarith [ht.2], by linarith [ht.1]⟩ l).2.2 (by linarith [ht.2])]
    apply Complex.ext <;> simp only <;> linarith
  · have hr : 5 / 4 ≤ q.re := by
      rcases hh with h4 | h4
      · rcases abs_cases q.im with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h4 <;>
          linarith
      · exact h4
    refine ⟨(3 - 4 * q.im) / 6, ⟨by linarith, by linarith⟩, 2 * (q.re - 5 / 4),
      ⟨by linarith, by linarith⟩, ?_⟩
    rw [(bandPoint_cases ⟨by linarith, by linarith⟩ _).2.1 (by linarith) (by linarith)]
    apply Complex.ext <;> simp only <;> ring

/-- The band depends continuously on its two proportions. -/
theorem continuous_bandPoint : Continuous fun p : ℝ × ℝ => bandPoint p.1 p.2 := by
  unfold bandPoint bandReach
  exact continuous_complex_mk (by fun_prop) (by fun_prop)

end BorderedFloer.PlanarBand
