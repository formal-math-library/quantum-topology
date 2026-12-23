/-
The disc with linear middle onto the reference quadrilateral.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceRow

/-!
# The quadrilateral onto the disc

The map multiplies the rays from the middle of the slots by a positive smooth factor: it is three
times a translation on an oval about the slots, and further out the distance to the circle of
radius `3 g + 2` times a gain that is one on the sides and, for a large exponent, small elsewhere.
Along each ray it is strictly increasing, so it is a smooth bijection of the closed quadrilateral
onto the closed disc, with positive Jacobian inside.

## Main definitions

* `FieldTheoryResults.Orbifold.discMap`: the map, for an exponent.

## Main results

* `FieldTheoryResults.Orbifold.bijOn_discMap`: it is bijective.
* `FieldTheoryResults.Orbifold.det_fderiv_discMap_pos`: it is orientation preserving inside.
* `FieldTheoryResults.Orbifold.discMap_sub_slot`: about the slots it is three times a translation.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-- The radius of the disc. -/
def discRadius (g : ℕ) : ℝ :=
  3 * g + 2

/-- The image of the middle of the slots. -/
def discMiddle (g : ℕ) : ℝ :=
  3 * ((g : ℝ) + 1) / 2

/-- A vector out of the image of the middle reaches the circle times this number. -/
def rayRoot (g : ℕ) (w : ℂ) : ℝ :=
  (-(discMiddle g * w.re) + √((discMiddle g * w.re) ^ 2 +
    (w.re ^ 2 + w.im ^ 2) * (discRadius g ^ 2 - discMiddle g ^ 2))) / (w.re ^ 2 + w.im ^ 2)

/-- The square of the gauge of the ovals about the slots. -/
def ovalSq (g : ℕ) (z : ℂ) : ℝ :=
  (z.re - regionMiddle g) ^ 2 + (1 + (g : ℝ) / 10) * z.im ^ 2

/-- Zero on the inner oval, one from the outer on. -/
def ovalCut (g : ℕ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((ovalSq g z - ((g : ℝ) / 2 + 1 / 60) ^ 2) /
    (((g : ℝ) / 2 + 1 / 30) ^ 2 - ((g : ℝ) / 2 + 1 / 60) ^ 2))

/-- Positive inside the quadrilateral, zero on its sides. -/
def quadBump (g : ℕ) (z : ℂ) : ℝ :=
  (1 - (quadAcross g z + quadUp g z) ^ 2) * (1 - (quadAcross g z - quadUp g z) ^ 2)

/-- The least gain. -/
def gainFloor (g : ℕ) : ℝ :=
  (3 * (g : ℝ) / 2 + 1 / 10) / (3 * g / 2 + 1 / 2)

/-- The gain: one on the sides, near its least value further in for a large exponent. -/
def quadGain (g N : ℕ) (z : ℂ) : ℝ :=
  gainFloor g + (1 - gainFloor g) * (1 - quadBump g z) ^ (N + 1)

/-- The factor of the rays. -/
def discScale (g N : ℕ) (z : ℂ) : ℝ :=
  3 * (1 - ovalCut g z) + ovalCut g z * (rayRoot g (z - regionMiddle g) * quadGain g N z)

/-- **The quadrilateral onto the disc.** -/
def discMap (g N : ℕ) (z : ℂ) : ℂ :=
  discMiddle g + discScale g N z • (z - regionMiddle g)

theorem discMiddle_lt (g : ℕ) : 0 < discMiddle g ∧ discMiddle g < discRadius g := by
  have : (0 : ℝ) ≤ g := g.cast_nonneg
  constructor <;> simp only [discMiddle, discRadius] <;> linarith

theorem sq_add_sq_pos {w : ℂ} (hw : w ≠ 0) : 0 < w.re ^ 2 + w.im ^ 2 := by
  have := Complex.normSq_pos.2 hw
  rw [Complex.normSq_apply] at this
  linarith [sq w.re, sq w.im]

/-- The square of the distance from the middle of the disc along a ray. -/
theorem exists_sq_norm_ray (g : ℕ) {w : ℂ} (hw : w ≠ 0) :
    0 < rayRoot g w ∧ ∀ t : ℝ, 0 ≤ t → ∃ k, 0 < k ∧
      ‖(discMiddle g : ℂ) + t • w‖ ^ 2 - discRadius g ^ 2 = (t - rayRoot g w) * k := by
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  have hn := sq_add_sq_pos hw
  set p := discMiddle g with hpdef
  set R := discRadius g with hRdef
  set n := w.re ^ 2 + w.im ^ 2 with hndef
  have hc : 0 < R ^ 2 - p ^ 2 := by nlinarith
  set D := (p * w.re) ^ 2 + n * (R ^ 2 - p ^ 2) with hDdef
  have hD : (p * w.re) ^ 2 < D := lt_add_of_pos_right _ (mul_pos hn hc)
  have hs : |p * w.re| < √D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  obtain ⟨hs₁, hs₂⟩ := abs_lt.1 hs
  have hmul : rayRoot g w * n = -(p * w.re) + √D := div_mul_cancel₀ _ hn.ne'
  have hpos : 0 < rayRoot g w := div_pos (by linarith) hn
  refine ⟨hpos, fun t ht => ⟨n * (t + rayRoot g w) + 2 * p * w.re, ?_, ?_⟩⟩
  · nlinarith [mul_nonneg hn.le ht]
  · have hsq : √D ^ 2 = D := Real.sq_sqrt (by nlinarith [sq_nonneg (p * w.re)])
    rw [show ‖(p : ℂ) + t • w‖ ^ 2 = (p + t * w.re) ^ 2 + (t * w.im) ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring]
    refine mul_right_cancel₀ hn.ne' ?_
    linear_combination (-(n * t ^ 2)) * hndef + (rayRoot g w * n + √D + p * w.re) * hmul + hsq +
      hDdef

/-- The factor to the circle is monotone against the distance to the middle of the disc. -/
theorem norm_ray_le_iff (g : ℕ) {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖(discMiddle g : ℂ) + t • w‖ ≤ discRadius g ↔ t ≤ rayRoot g w) ∧
      (‖(discMiddle g : ℂ) + t • w‖ < discRadius g ↔ t < rayRoot g w) := by
  obtain ⟨k, hk, e⟩ := (exists_sq_norm_ray g hw).2 t ht
  have hR : 0 ≤ discRadius g := by linarith [discMiddle_lt g]
  rw [← sq_le_sq₀ (norm_nonneg _) hR, ← sq_lt_sq₀ (norm_nonneg _) hR]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hlt; nlinarith
  · nlinarith
  · by_contra hlt; nlinarith
  · nlinarith

/-- The circle is at least `R - p` from the image of the middle. -/
theorem le_rayRoot_mul_norm (g : ℕ) {w : ℂ} (hw : w ≠ 0) :
    discRadius g - discMiddle g ≤ rayRoot g w * ‖w‖ := by
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_contra hlt
  push Not at hlt
  set t := (discRadius g - discMiddle g) / ‖w‖
  have ht : rayRoot g w < t := (lt_div_iff₀ hn).2 hlt
  have ht0 : 0 ≤ t := (exists_sq_norm_ray g hw).1.le.trans ht.le
  refine ((norm_ray_le_iff g hw ht0).1.not.2 ht.not_ge) ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
    abs_of_nonneg ht0, div_mul_cancel₀ _ hn.ne']
  linarith

/-- The factor to the circle is homogeneous of degree minus one. -/
theorem rayRoot_smul (g : ℕ) {w : ℂ} {t : ℝ} (ht : 0 < t) :
    t * rayRoot g (t • w) = rayRoot g w := by
  simp only [rayRoot, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [show ((discMiddle g * (t * w.re)) ^ 2 + ((t * w.re) ^ 2 + (t * w.im) ^ 2) *
      (discRadius g ^ 2 - discMiddle g ^ 2)) = t ^ 2 * ((discMiddle g * w.re) ^ 2 +
        (w.re ^ 2 + w.im ^ 2) * (discRadius g ^ 2 - discMiddle g ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  by_cases hn : w.re ^ 2 + w.im ^ 2 = 0
  · rw [show (t * w.re) ^ 2 + (t * w.im) ^ 2 = t ^ 2 * (w.re ^ 2 + w.im ^ 2) by ring, hn]
    simp
  · field_simp

theorem contDiffAt_rayRoot (g : ℕ) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (rayRoot g) w := by
  obtain ⟨hp, hpR⟩ := discMiddle_lt g
  have hn := sq_add_sq_pos hw
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold rayRoot
  refine ((contDiff_const.mul hre).neg.contDiffAt.add (ContDiffAt.sqrt
    (((contDiff_const.mul hre).pow 2).add (((hre.pow 2).add (him.pow 2)).mul
      contDiff_const)).contDiffAt ?_)).div ((hre.pow 2).add (him.pow 2)).contDiffAt hn.ne'
  have := mul_pos hn (show 0 < discRadius g ^ 2 - discMiddle g ^ 2 by nlinarith)
  nlinarith [sq_nonneg (discMiddle g * w.re)]

/-- The ovals fit between the slots and the sides. -/
theorem oval_radii (g : ℕ) : 0 < (g : ℝ) / 2 + 1 / 60 ∧
    0 < ((g : ℝ) / 2 + 1 / 30) ^ 2 - ((g : ℝ) / 2 + 1 / 60) ^ 2 := by
  have : (0 : ℝ) ≤ g := g.cast_nonneg
  constructor <;> nlinarith

theorem ovalCut_eq_zero {z : ℂ} (h : ovalSq g z ≤ ((g : ℝ) / 2 + 1 / 60) ^ 2) :
    ovalCut g z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (oval_radii g).2.le)

theorem ovalCut_eq_one {z : ℂ} (h : ((g : ℝ) / 2 + 1 / 30) ^ 2 ≤ ovalSq g z) :
    ovalCut g z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (oval_radii g).2).2 (by linarith))

theorem sq_norm_le_ovalSq (z : ℂ) : ‖z - regionMiddle g‖ ^ 2 ≤ ovalSq g z := by
  rw [Complex.sq_norm, Complex.normSq_apply, ovalSq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith [mul_nonneg (g.cast_nonneg : (0 : ℝ) ≤ g) (sq_nonneg z.im)]

/-- In the oval the factor to the circle is more than three. -/
theorem three_lt_rayRoot {z : ℂ} (hz : z ≠ regionMiddle g)
    (h : ovalSq g z ≤ ((g : ℝ) / 2 + 1 / 30) ^ 2) :
    3 ≤ rayRoot g (z - regionMiddle g) * gainFloor g ∧ 3 < rayRoot g (z - regionMiddle g) := by
  have hw : z - regionMiddle g ≠ (0 : ℂ) := sub_ne_zero.2 hz
  have hl := le_rayRoot_mul_norm g hw
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hn : ‖z - (regionMiddle g : ℂ)‖ ≤ (g : ℝ) / 2 + 1 / 30 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1
      ((sq_norm_le_ovalSq z).trans h)
  have hpos := (exists_sq_norm_ray g hw).1
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hn hpos.le)
  simp only [discRadius, discMiddle] at hl'
  refine ⟨?_, ?_⟩
  · rw [gainFloor, mul_div_assoc', le_div_iff₀ (by linarith)]
    nlinarith
  · nlinarith

/-- The coordinates along a ray. -/
theorem quad_ray (g : ℕ) (z : ℂ) (t : ℝ) :
    quadAcross g (regionMiddle g + t • (z - regionMiddle g)) = t * quadAcross g z ∧
      quadUp g (regionMiddle g + t • (z - regionMiddle g)) = t * quadUp g z ∧
      ovalSq g (regionMiddle g + t • (z - regionMiddle g)) = t ^ 2 * ovalSq g z := by
  have e : quadAcross g (regionMiddle g + t • (z - regionMiddle g)) = t * quadAcross g z := by
    simp [quadAcross]; ring
  refine ⟨e, ?_, ?_⟩
  · rw [quadUp, e, quadUp]; simp; ring
  · simp [ovalSq]; ring

/-- The bump in the two sums. -/
theorem quad_sums_lt {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) :
    (quadAcross g z + quadUp g z) ^ 2 < 1 ∧ (quadAcross g z - quadUp g z) ^ 2 < 1 := by
  constructor
  · rw [sq_lt_one_iff_abs_lt_one]; exact (abs_add_le _ _).trans_lt hz
  · rw [sq_lt_one_iff_abs_lt_one]; exact (abs_sub _ _).trans_lt hz

theorem quad_sums_le {z : ℂ} (hz : z ∈ referenceQuad g) :
    (quadAcross g z + quadUp g z) ^ 2 ≤ 1 ∧ (quadAcross g z - quadUp g z) ^ 2 ≤ 1 := by
  constructor
  · rw [sq_le_one_iff_abs_le_one]; exact (abs_add_le _ _).trans hz
  · rw [sq_le_one_iff_abs_le_one]; exact (abs_sub _ _).trans hz

theorem gainFloor_mem (g : ℕ) : 0 < gainFloor g ∧ gainFloor g < 1 := by
  have : (0 : ℝ) ≤ g := g.cast_nonneg
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem quadBump_mem {z : ℂ} (hz : z ∈ referenceQuad g) : 0 ≤ quadBump g z ∧ quadBump g z ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := quad_sums_le hz
  exact ⟨mul_nonneg (by linarith) (by linarith), mul_le_one₀ (by
    linarith [sq_nonneg (quadAcross g z + quadUp g z)]) (by linarith) (by
    linarith [sq_nonneg (quadAcross g z - quadUp g z)])⟩

theorem quadBump_pos {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) : 0 < quadBump g z := by
  obtain ⟨h₁, h₂⟩ := quad_sums_lt hz
  exact mul_pos (by linarith) (by linarith)

/-- On the sides the bump vanishes. -/
theorem quadBump_eq_zero {z : ℂ} (h : |quadAcross g z| + |quadUp g z| = 1) :
    quadBump g z = 0 := by
  rw [quadBump, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [@eq_comm ℝ 1, sq_eq_one_iff]
  rcases abs_cases (quadAcross g z) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rcases abs_cases (quadUp g z) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] at h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (Or.inr (by linarith))

theorem gainFloor_le_quadGain {z : ℂ} (hz : z ∈ referenceQuad g) :
    gainFloor g ≤ quadGain g N z :=
  le_add_of_nonneg_right (mul_nonneg (by linarith [gainFloor_mem g])
    (pow_nonneg (by linarith [quadBump_mem hz]) _))

theorem quadGain_lt_one {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) :
    quadGain g N z < 1 := by
  obtain ⟨h₀, h₁⟩ := quadBump_mem (show z ∈ referenceQuad g from hz.le)
  have := pow_lt_one₀ (by linarith : 0 ≤ 1 - quadBump g z) (by linarith [quadBump_pos hz])
    (N.add_one_ne_zero)
  rw [quadGain]
  nlinarith [gainFloor_mem g]

/-- The sides are past the outer oval. -/
theorem quad_lt_one_of_oval {z : ℂ} (h : ovalSq g z ≤ ((g : ℝ) / 2 + 1 / 30) ^ 2) :
    |quadAcross g z| + |quadUp g z| < 1 := by
  obtain ⟨hA, hA'⟩ := quadSide_re_im g
  have hH := quadHeight_eq g
  have hA0 := quadSide_re_pos g
  have hH0 := quadHeight_pos g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  rw [ovalSq, ← sq_abs (z.re - _), ← sq_abs z.im] at h
  set X := |z.re - regionMiddle g| with hX
  set Y := |z.im|
  set A := (quadSide g).re
  set H := quadHeight g
  have h₁ : |quadAcross g z| = X / A := by rw [quadAcross, abs_div, abs_of_pos hA0]
  have h₂ : |quadUp g z| ≤ (Y + X / A * (10 / 10001)) / H := by
    rw [quadUp, abs_div, abs_of_pos hH0, hA']
    gcongr
    rw [mul_neg, sub_neg_eq_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, h₁, abs_of_pos (show (0 : ℝ) < 10 / 10001 by norm_num)]
  rw [h₁]
  refine (add_le_add le_rfl h₂).trans_lt ?_
  rw [div_add_div _ _ hA0.ne' hH0.ne', div_lt_one (mul_pos hA0 hH0)]
  field_simp
  have hX0 : 0 ≤ X := abs_nonneg _
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hsum : X * (H + 10 / 10001) + Y * A < A * H := by
    set r := (g : ℝ) / 2 + 1 / 30
    set κ := 1 + (g : ℝ) / 10 with hκ
    have hr : 0 < r := by simp only [r]; linarith
    have hκ0 : 0 < κ := by simp only [κ]; linarith
    refine lt_of_mul_lt_mul_left (a := 2 * r * κ * H) ?_ (by positivity)
    have hq : 0 ≤ κ * H * ((H + 10 / 10001) * (r ^ 2 + r ^ 2 - κ * Y ^ 2 - 2 * r * X)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by nlinarith [sq_nonneg (X - r)]))
    have hgap : 41 / 100 ≤ A - r := by simp only [r]; linarith
    have hk : r * A ^ 2 + 2 * (10 / 10001) * r * κ * H < 2 * κ * H * (H * (41 / 100)) := by
      have hG : (0 : ℝ) < g + 1 := by linarith
      have k₁ : r * A ^ 2 ≤ 10 * κ * ((g : ℝ) + 1) ^ 2 :=
        mul_le_mul (by simp only [r, κ]; linarith) (pow_le_pow_left₀ hA0.le (by linarith) 2)
          (sq_nonneg _) (by positivity)
      have k₂ : r * (κ * H) ≤ H * (κ * H) :=
        mul_le_mul_of_nonneg_right (by simp only [r]; linarith) (by positivity)
      have k₃ : κ * (1000000 * ((g : ℝ) + 1) ^ 2) ≤ κ * H ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hκ0.le
      nlinarith [mul_pos hκ0 (mul_pos hH0 hH0)]
    nlinarith [sq_nonneg (κ * H * Y - A * r),
      mul_nonneg (sq_nonneg Y) (show 0 ≤ κ ^ 2 * H * (10 / 10001) by positivity),
      mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 * r * κ * H * H by positivity),
      mul_lt_mul_of_pos_left hk hr]
  nlinarith

theorem contDiff_discMap (g N : ℕ) : ContDiff ℝ ∞ (discMap g N) ∧
    ContDiff ℝ ∞ (discScale g N) := by
  have hscale : ContDiff ℝ ∞ (discScale g N) := contDiff_iff_contDiffAt.2 fun z => by
    have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    have hoval : ContDiff ℝ ∞ (ovalSq g) := by unfold ovalSq; fun_prop
    rcases eq_or_ne z (regionMiddle g) with rfl | hz
    · refine (contDiffAt_const (c := (3 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hoval.continuous.continuousAt.eventually_lt continuousAt_const
        (show ovalSq g (regionMiddle g) < ((g : ℝ) / 2 + 1 / 60) ^ 2 by
          simp [ovalSq]; nlinarith [(oval_radii g).1])] with v hv
      rw [discScale, ovalCut_eq_zero hv.le]
      ring
    · have hcut : ContDiff ℝ ∞ (ovalCut g) :=
        Real.smoothTransition.contDiff.comp ((hoval.sub contDiff_const).div_const _)
      have hgain : ContDiff ℝ ∞ (quadGain g N) := by
        unfold quadGain quadBump quadUp quadAcross; fun_prop
      exact (contDiff_const.mul (contDiff_const.sub hcut)).contDiffAt.add (hcut.contDiffAt.mul
        ((ContDiffAt.comp (g := rayRoot g) (f := fun v => v - (regionMiddle g : ℂ)) z
          (contDiffAt_rayRoot g (sub_ne_zero.2 hz))
          (contDiff_id.sub contDiff_const).contDiffAt).mul hgain.contDiffAt))
  exact ⟨contDiff_const.add (hscale.smul (contDiff_id.sub contDiff_const)), hscale⟩

theorem discScale_pos {z : ℂ} (hz : z ∈ referenceQuad g) : 0 < discScale g N z := by
  have h₀ : 0 ≤ ovalCut g z := Real.smoothTransition.nonneg _
  have h₁ : ovalCut g z ≤ 1 := Real.smoothTransition.le_one _
  rcases eq_or_ne z (regionMiddle g) with rfl | hne
  · rw [discScale, ovalCut_eq_zero (by simp [ovalSq]; positivity)]
    norm_num
  have hl := mul_pos (exists_sq_norm_ray g (sub_ne_zero.2 hne)).1
    ((gainFloor_mem g).1.trans_le (gainFloor_le_quadGain (N := N) hz))
  rw [discScale]
  rcases h₀.lt_or_eq with h | h
  · have := mul_pos h hl
    linarith
  · rw [← h]; norm_num

/-- **Along a ray the image moves outwards.** -/
theorem discScale_add_deriv_pos {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) :
    0 < discScale g N z + fderiv ℝ (discScale g N) z (z - regionMiddle g) := by
  set w := z - (regionMiddle g : ℂ) with hw
  rcases eq_or_ne z (regionMiddle g) with rfl | hne
  · simpa [hw] using discScale_pos (N := N)
      (show (regionMiddle g : ℂ) ∈ referenceQuad g from hz.le)
  have hw0 : w ≠ 0 := sub_ne_zero.2 hne
  have hl := (exists_sq_norm_ray g hw0).1
  set a := (quadAcross g z + quadUp g z) ^ 2 with ha
  set b := (quadAcross g z - quadUp g z) ^ 2 with hb
  obtain ⟨ha1, hb1⟩ := quad_sums_lt hz
  rw [← ha] at ha1; rw [← hb] at hb1
  have hab : 0 < a + b := by
    refine lt_of_le_of_ne (by positivity) fun e => hne ?_
    have e₁ : a = 0 := by
      linarith [sq_nonneg (quadAcross g z - quadUp g z), sq_nonneg (quadAcross g z + quadUp g z)]
    have e₂ : b = 0 := by linarith
    rw [ha, pow_eq_zero_iff two_ne_zero] at e₁
    rw [hb, pow_eq_zero_iff two_ne_zero] at e₂
    obtain ⟨e₃, e₄⟩ := re_im_of_quad g z
    rw [show quadAcross g z = 0 by linarith] at e₃ e₄
    rw [show quadUp g z = 0 by linarith] at e₄
    exact Complex.ext (by simpa using e₃) (by simpa using e₄)
  set D := ((g : ℝ) / 2 + 1 / 30) ^ 2 - ((g : ℝ) / 2 + 1 / 60) ^ 2
  set c₀ := ((g : ℝ) / 2 + 1 / 60) ^ 2
  set q := ovalSq g z
  set lam := rayRoot g w
  set f : ℝ → ℝ := fun t => 3 * t * (1 - Real.smoothTransition ((t ^ 2 * q - c₀) / D)) +
    Real.smoothTransition ((t ^ 2 * q - c₀) / D) * (lam * (gainFloor g + (1 - gainFloor g) *
      (1 - (1 - t ^ 2 * a) * (1 - t ^ 2 * b)) ^ (N + 1)))
  have hf : (fun t : ℝ => t * discScale g N (regionMiddle g + t • w)) =ᶠ[𝓝 1] f := by
    filter_upwards [eventually_gt_nhds one_pos] with t ht
    obtain ⟨e₁, e₂, e₃⟩ := quad_ray g z t
    have er := rayRoot_smul g (w := w) ht
    rw [discScale, add_sub_cancel_left, ovalCut, e₃, quadGain, quadBump, e₁, e₂]
    simp only [f, lam, ← er, ha, hb]
    ring
  have hs := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((q - c₀) / D)).hasDerivAt
  set s' := deriv Real.smoothTransition ((q - c₀) / D)
  have hpoly : ∀ k : ℝ, HasDerivAt (fun t : ℝ => 1 - t ^ 2 * k) (-(2 * k)) 1 := fun k => by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const k).const_sub 1
  have hin : HasDerivAt (fun t : ℝ => (t ^ 2 * q - c₀) / D) (2 * q / D) 1 := by
    simpa using ((((hasDerivAt_id (1 : ℝ)).pow 2).mul_const q).sub_const c₀).div_const D
  have hcut : HasDerivAt (fun t : ℝ => Real.smoothTransition ((t ^ 2 * q - c₀) / D))
      (s' * (2 * q / D)) 1 := hs.comp_of_eq 1 hin (by simp)
  have hgain : HasDerivAt (fun t : ℝ => lam * (gainFloor g + (1 - gainFloor g) *
      (1 - (1 - t ^ 2 * a) * (1 - t ^ 2 * b)) ^ (N + 1)))
      (lam * ((1 - gainFloor g) * ((N + 1 : ℕ) * (1 - (1 - a) * (1 - b)) ^ N *
        (2 * a * (1 - b) + 2 * b * (1 - a))))) 1 := by
    exact ((((((hpoly a).mul (hpoly b)).const_sub 1).pow (N + 1)).const_mul
      (1 - gainFloor g)).const_add (gainFloor g)).const_mul lam |>.congr_deriv
        (by simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring)
  have hd : HasDerivAt f (3 * (1 - ovalCut g z) + s' * (2 * q / D) *
      (lam * quadGain g N z - 3) + ovalCut g z * (lam * ((1 - gainFloor g) *
        ((N + 1 : ℕ) * (1 - (1 - a) * (1 - b)) ^ N *
          (2 * a * (1 - b) + 2 * b * (1 - a)))))) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).const_mul 3).mul (hcut.const_sub 1)).add
      (hcut.mul hgain)).congr_deriv ?_
    simp [ovalCut, quadGain, quadBump, ← ha, ← hb, D, c₀, q]
    ring
  have hd' : HasDerivAt (fun t : ℝ => t * discScale g N (regionMiddle g + t • w))
      (discScale g N z + fderiv ℝ (discScale g N) z w) 1 := by
    have e : HasDerivAt (fun t : ℝ => (regionMiddle g : ℂ) + t • w) w 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const w).const_add (regionMiddle g : ℂ)
    have h := (hasDerivAt_id (1 : ℝ)).mul (((contDiff_discMap g N).2.differentiable (by simp)
      z).hasFDerivAt.comp_hasDerivAt_of_eq 1 e (by simp [hw]))
    exact h.congr_deriv (by simp [hw])
  rw [hd'.unique (hd.congr_of_eventuallyEq hf)]
  have h₀ : 0 ≤ ovalCut g z := Real.smoothTransition.nonneg _
  have h₁ : ovalCut g z ≤ 1 := Real.smoothTransition.le_one _
  have hD : 0 < D := (oval_radii g).2
  have hq : 0 ≤ q := (sq_nonneg _).trans (sq_norm_le_ovalSq z)
  have hterm : 0 ≤ s' * (2 * q / D) * (lam * quadGain g N z - 3) := by
    rcases le_or_gt q (((g : ℝ) / 2 + 1 / 30) ^ 2) with hle | hgt
    · refine mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
        (div_nonneg (by linarith) hD.le)) ?_
      have := mul_le_mul_of_nonneg_left (gainFloor_le_quadGain (N := N) (g := g) hz.le) hl.le
      linarith [(three_lt_rayRoot hne hle).1]
    · have e : s' = 0 := by
        refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const _ (1 : ℝ))
        filter_upwards [eventually_gt_nhds ((one_lt_div hD).2 (show D < q - c₀ by
          simp only [D, c₀]; linarith))] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      simp [e]
  have hlast : 0 < lam * ((1 - gainFloor g) * ((N + 1 : ℕ) * (1 - (1 - a) * (1 - b)) ^ N *
      (2 * a * (1 - b) + 2 * b * (1 - a)))) := by
    have ha₀ : 0 ≤ a := sq_nonneg _
    have hb₀ : 0 ≤ b := sq_nonneg _
    have : 0 < 2 * a * (1 - b) + 2 * b * (1 - a) := by
      rcases ha₀.lt_or_eq with h | h
      · nlinarith [mul_pos h (sub_pos.2 hb1), mul_nonneg hb₀ (sub_nonneg.2 ha1.le)]
      · rw [← h]; linarith
    have : 0 < 1 - (1 - a) * (1 - b) := by nlinarith [mul_nonneg ha₀ hb₀]
    have : 0 < 1 - gainFloor g := by linarith [gainFloor_mem g]
    positivity
  rcases h₁.lt_or_eq with h | h
  · have := mul_nonneg h₀ hlast.le
    linarith
  · rw [h, one_mul]
    linarith

/-- The Jacobian of a radial map about a point. -/
theorem det_fderiv_radial {h : ℂ → ℝ} {a c z : ℂ} (hh : DifferentiableAt ℝ h z) :
    (fderiv ℝ (fun v => a + h v • (v - c)) z).det = h z * (h z + fderiv ℝ h z (z - c)) := by
  set L := fderiv ℝ h z
  set w := z - c
  have hT : HasFDerivAt (fun v => a + h v • (v - c))
      (h z • ContinuousLinearMap.id ℝ ℂ + L.smulRight w) z :=
    (hh.hasFDerivAt.smul ((hasFDerivAt_id z).sub_const c)).const_add a
  have hLw : L w = w.re * L 1 + w.im * L Complex.I := by
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hT.fderiv, det_eq, hLw]
  simp
  ring

/-- **Inside it is orientation preserving.** -/
theorem det_fderiv_discMap_pos {z : ℂ} (hz : |quadAcross g z| + |quadUp g z| < 1) :
    0 < (fderiv ℝ (discMap g N) z).det := by
  rw [show discMap g N = fun v => (discMiddle g : ℂ) + discScale g N v • (v - regionMiddle g)
    from rfl, det_fderiv_radial ((contDiff_discMap g N).2.differentiable (by simp) z)]
  exact mul_pos (discScale_pos (N := N) (show z ∈ referenceQuad g from hz.le))
    (discScale_add_deriv_pos (N := N) hz)

/-- The places along a ray increase. -/
theorem strictMonoOn_ray {z : ℂ} (hz : z ∈ referenceQuad g) :
    StrictMonoOn (fun t : ℝ => t * discScale g N (regionMiddle g + t • (z - regionMiddle g)))
      (Icc 0 1) := by
  have hc := (contDiff_discMap g N).2
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_id.mul (hc.continuous.comp (by fun_prop))).continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  set z' := (regionMiddle g : ℂ) + t • (z - regionMiddle g)
  have hz' : |quadAcross g z'| + |quadUp g z'| < 1 := by
    rw [(quad_ray g z t).1, (quad_ray g z t).2.1, abs_mul, abs_mul, abs_of_pos ht.1, ← mul_add]
    exact (mul_le_of_le_one_right ht.1.le hz).trans_lt ht.2
  have e : HasDerivAt (fun t : ℝ => (regionMiddle g : ℂ) + t • (z - regionMiddle g))
      (z - regionMiddle g) t := by
    simpa using ((hasDerivAt_id t).smul_const (z - (regionMiddle g : ℂ))).const_add
      (regionMiddle g : ℂ)
  refine lt_of_lt_of_eq ?_ ((hasDerivAt_id t).mul
    ((hc.differentiable (by simp) z').hasFDerivAt.comp_hasDerivAt t e)).deriv.symm
  have h := discScale_add_deriv_pos (N := N) hz'
  rw [show z' - regionMiddle g = t • (z - (regionMiddle g : ℂ)) from add_sub_cancel_left _ _,
    map_smul, smul_eq_mul] at h
  simpa [z'] using h

/-- The factor against that to the circle. -/
theorem discScale_le {z : ℂ} (hz : z ∈ referenceQuad g) (hne : z ≠ regionMiddle g) :
    discScale g N z ≤ rayRoot g (z - regionMiddle g) ∧
      (discScale g N z = rayRoot g (z - regionMiddle g) ↔
        |quadAcross g z| + |quadUp g z| = 1) := by
  have hl := (exists_sq_norm_ray g (sub_ne_zero.2 hne)).1
  set lam := rayRoot g (z - regionMiddle g)
  have hside : |quadAcross g z| + |quadUp g z| = 1 → discScale g N z = lam := fun h => by
    have hq : ((g : ℝ) / 2 + 1 / 30) ^ 2 ≤ ovalSq g z := by
      by_contra hlt
      exact (quad_lt_one_of_oval (not_le.1 hlt).le).ne h
    have hb := quadBump_eq_zero h
    simp [discScale, ovalCut_eq_one hq, quadGain, hb, lam]
  rcases (show |quadAcross g z| + |quadUp g z| ≤ 1 from hz).lt_or_eq with hlt | heq
  swap
  · exact ⟨(hside heq).le, iff_of_true (hside heq) heq⟩
  suffices discScale g N z < lam from ⟨this.le, iff_of_false this.ne hlt.ne⟩
  have hG := quadGain_lt_one (N := N) hlt
  have hG' : lam * quadGain g N z < lam := mul_lt_of_lt_one_right hl hG
  have h₀ : 0 ≤ ovalCut g z := Real.smoothTransition.nonneg _
  have h₁ : ovalCut g z ≤ 1 := Real.smoothTransition.le_one _
  rw [discScale]
  rcases le_or_gt (((g : ℝ) / 2 + 1 / 30) ^ 2) (ovalSq g z) with h | h
  · rw [ovalCut_eq_one h]; linarith
  · have h3 := (three_lt_rayRoot hne h.le).2
    rcases h₁.lt_or_eq with hc | hc
    · nlinarith [mul_le_mul_of_nonneg_left hG'.le h₀,
        mul_lt_mul_of_pos_left h3 (sub_pos.2 hc)]
    · rw [hc]; linarith

/-- The quadrilateral goes into the disc, its sides and nothing else to the circle. -/
theorem norm_discMap {z : ℂ} (hz : z ∈ referenceQuad g) :
    ‖discMap g N z‖ ≤ discRadius g ∧
      (‖discMap g N z‖ < discRadius g ↔ |quadAcross g z| + |quadUp g z| < 1) := by
  rcases eq_or_ne z (regionMiddle g) with rfl | hne
  · obtain ⟨hp, hpR⟩ := discMiddle_lt g
    simp only [discMap, sub_self, smul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hp]
    exact ⟨hpR.le, iff_of_true hpR (by simp [quadAcross, quadUp])⟩
  have hw : z - (regionMiddle g : ℂ) ≠ 0 := sub_ne_zero.2 hne
  have h0 := (discScale_pos (N := N) hz).le
  obtain ⟨hle, heq⟩ := discScale_le (N := N) hz hne
  obtain ⟨i₁, i₂⟩ := norm_ray_le_iff g hw h0
  refine ⟨i₁.2 hle, ?_⟩
  rw [discMap, i₂, hle.lt_iff_ne, (show |quadAcross g z| + |quadUp g z| ≤ 1 from hz).lt_iff_ne]
  exact heq.not

/-- **It is a bijection onto the disc.** -/
theorem bijOn_discMap (g N : ℕ) :
    BijOn (discMap g N) (referenceQuad g) (Metric.closedBall 0 (discRadius g)) := by
  refine ⟨fun z hz => mem_closedBall_zero_iff.2 (norm_discMap hz).1, ?_, ?_⟩
  · intro z hz z' hz' e
    wlog hle : discScale g N z' ≤ discScale g N z generalizing z z'
    · exact (this hz' hz e.symm (le_of_not_ge hle)).symm
    have hs := discScale_pos (N := N) hz
    have hs' := discScale_pos (N := N) hz'
    have e' : z - regionMiddle g = (discScale g N z' / discScale g N z) •
        (z' - regionMiddle g : ℂ) := by
      rw [div_eq_inv_mul, mul_smul, ← add_left_cancel e, inv_smul_smul₀ hs.ne']
    set c := discScale g N z' / discScale g N z
    have hzc : z = regionMiddle g + c • (z' - regionMiddle g) := eq_add_of_sub_eq' e'
    have hc : c = 1 := (strictMonoOn_ray (N := N) hz').injOn ⟨(div_pos hs' hs).le,
      (div_le_one hs).2 hle⟩ ⟨zero_le_one, le_rfl⟩ (by
      show c * discScale g N _ = 1 * discScale g N _
      rw [← hzc, one_smul, add_sub_cancel, one_mul, div_mul_cancel₀ _ hs.ne'])
    rw [hzc, hc, one_smul, add_sub_cancel]
  · intro W hW
    rw [mem_closedBall_zero_iff] at hW
    set u := W - (discMiddle g : ℂ) with hu
    by_cases hu0 : u = 0
    · refine ⟨regionMiddle g, by simp [referenceQuad, quadAcross, quadUp], ?_⟩
      simp [discMap, (sub_eq_zero.1 hu0).symm]
    set v := (regionMiddle g : ℂ) + u
    have hv : v - regionMiddle g = u := add_sub_cancel_left _ _
    set d := |quadAcross g v| + |quadUp g v|
    have hd : 0 < d := by
      refine lt_of_le_of_ne (by positivity) fun e => hu0 ?_
      obtain ⟨e₁, e₂⟩ := re_im_of_quad g v
      have e₃ : |quadAcross g v| = 0 := by
        linarith [abs_nonneg (quadUp g v), abs_nonneg (quadAcross g v)]
      have e₄ : |quadUp g v| = 0 := by linarith
      rw [abs_eq_zero.1 e₃] at e₁ e₂
      rw [abs_eq_zero.1 e₄] at e₂
      rw [← hv]
      exact Complex.ext (by simp [e₁]) (by simp [e₂])
    have hray : ∀ t : ℝ, 0 ≤ t → |quadAcross g (regionMiddle g + t • u)| +
        |quadUp g (regionMiddle g + t • u)| = t * d := fun t ht => by
      rw [← hv, (quad_ray g v t).1, (quad_ray g v t).2.1, abs_mul, abs_mul, abs_of_nonneg ht,
        ← mul_add]
    set zE := (regionMiddle g : ℂ) + (1 / d) • u
    have hzE : |quadAcross g zE| + |quadUp g zE| = 1 := by
      rw [hray _ (by positivity), one_div_mul_cancel hd.ne']
    have hne : zE ≠ regionMiddle g := fun e => by simp [e, quadAcross, quadUp] at hzE
    have hend : 1 ≤ 1 / d * discScale g N zE := by
      rw [((discScale_le (N := N) (show zE ∈ referenceQuad g from hzE.le) hne).2).2 hzE,
        show zE - (regionMiddle g : ℂ) = (1 / d) • u from add_sub_cancel_left _ _,
        rayRoot_smul g (by positivity), ← (norm_ray_le_iff g hu0 zero_le_one).1]
      simpa [hu] using hW
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / d by positivity)
      (f := fun t : ℝ => t * discScale g N (regionMiddle g + t • u))
      ((continuous_id.mul ((contDiff_discMap g N).2.continuous.comp (by fun_prop))).continuousOn)
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp, hend⟩)
    refine ⟨regionMiddle g + t • u, ?_, ?_⟩
    · show |_| + |_| ≤ (1 : ℝ)
      rw [hray _ ht.1, ← le_div_iff₀ hd]
      exact ht.2
    · simp only [discMap, add_sub_cancel_left, smul_smul, mul_comm (discScale g N _) t]
      rw [show t * discScale g N ((regionMiddle g : ℂ) + t • u) = 1 from e, one_smul, hu,
        add_sub_cancel]

/-- The quadrilateral is compact. -/
theorem isCompact_referenceQuad (g : ℕ) : IsCompact (referenceQuad g) := by
  have hA := quadSide_re_pos g
  have hH := quadHeight_pos g
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_quad g) continuous_const)
    ((Metric.isBounded_closedBall (x := (regionMiddle g : ℂ)) (r := (quadSide g).re +
      quadHeight g + |(quadSide g).im|)).subset fun z hz => ?_)
  obtain ⟨e₁, e₂⟩ := re_im_of_quad g z
  change |quadAcross g z| + |quadUp g z| ≤ 1 at hz
  rw [Metric.mem_closedBall, Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, e₁,
    add_sub_cancel_left, e₂]
  have h₁ : |quadAcross g z| ≤ 1 := by linarith [abs_nonneg (quadUp g z)]
  have h₂ : |quadUp g z| ≤ 1 := by linarith [abs_nonneg (quadAcross g z)]
  have := abs_add_le (quadUp g z * quadHeight g) (quadAcross g z * (quadSide g).im)
  rw [abs_mul, abs_mul, abs_of_pos hH] at this
  rw [abs_mul, abs_of_pos hA]
  nlinarith [abs_nonneg (quadSide g).im]

/-- **About a slot it is three times a translation.** -/
theorem discMap_sub_slot (k : Fin g) {z : ℂ} (hz : ‖z - k.val‖ ≤ 207 / 500) :
    |quadAcross g z| + |quadUp g z| < 1 ∧
      discMap g N z - 3 * ((k.val : ℂ) + 1) = 3 * (z - k.val) := by
  have hk : (k.val : ℝ) + 1 ≤ g := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := by positivity
  have hoval : ovalSq g z ≤ ((g : ℝ) / 2 + 1 / 60) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp at h
    have hd : |z.re - k.val| ≤ 207 / 500 := abs_le_of_sq_le_sq (by
      nlinarith [sq_nonneg z.im]) (by norm_num)
    simp only [ovalSq, regionMiddle]
    set K := ((g : ℝ) - 1) / 2 with hK
    set d := z.re - k.val
    have hj : |(k.val : ℝ) - K| ≤ K := abs_le.2 ⟨by linarith, by linarith⟩
    have e₁ : ((k.val : ℝ) - K) ^ 2 ≤ K ^ 2 := sq_le_sq.2 (hj.trans (le_abs_self K))
    have e₂ : ((k.val : ℝ) - K) * d ≤ K * |d| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hj (abs_nonneg _)))
    rw [show z.re - K = ((k.val : ℝ) - K) + d by ring]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + (g : ℝ) / 10 by linarith), sq_abs d,
      mul_nonneg (sub_nonneg.2 hd) (show 0 ≤ K by linarith), abs_nonneg d,
      mul_nonneg (show 0 ≤ (g : ℝ) / 10 by linarith) (sq_nonneg d)]
  have := oval_radii g
  refine ⟨quad_lt_one_of_oval (by linarith), ?_⟩
  rw [discMap, discScale, ovalCut_eq_zero hoval]
  simp [Complex.real_smul, discMiddle, regionMiddle]
  ring

end FieldTheoryResults.Orbifold

end
