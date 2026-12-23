/-
Coordinates on the pair of pants which collapse one leg to a point.
-/
import Canon.Lemmas.BordismPresentation.Model.AnomalyTube.SquareLoop
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Coordinates on the pair of pants

On the closed unit disc without the open discs of radius `1 / 12` about `-1 / 4` and `1 / 4` a
radius and an angle are defined which collapse the first leg to a point, are the angle on the
waist and have radius `0` on the second leg.  A third function to the circle is `1` on the waist
and winds once around the first leg.

## Main definitions

* `BordismPresentation.Model.Anomaly.pantsSet`: the pair of pants.
* `BordismPresentation.Model.Anomaly.annulusHomeomorph`: the eccentric annulus as a product.
* `BordismPresentation.Model.Anomaly.pantsCoord`: the radius and the angle.
* `BordismPresentation.Model.Anomaly.legPhase`: the third function.
-/

open Set Real Function

noncomputable section

namespace BordismPresentation.Model.Anomaly

/-- The standard pair of pants in the plane. -/
def pantsSet : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖}

/-- The unit disc without the open disc of the second leg. -/
def eccentricAnnulus : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z - 1 / 4‖}

theorem norm_quarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num

theorem norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num

/-- Near the first leg one is far from the other leg and inside the disc. -/
theorem bounds_of_near_leg {z : ℂ} (h : ‖z + 1 / 4‖ ≤ 1 / 8) :
    ‖z‖ ≤ 3 / 8 ∧ 3 / 8 ≤ ‖z - 1 / 4‖ := by
  have h₁ := norm_le_norm_add_norm_sub' z (z + 1 / 4)
  have h₂ := norm_le_norm_add_norm_sub' (1 / 2 : ℂ) (z + 1 / 4)
  rw [show z - (z + 1 / 4) = -(1 / 4 : ℂ) by ring, norm_neg, norm_quarter] at h₁
  rw [show (1 / 2 : ℂ) - (z + 1 / 4) = -(z - 1 / 4) by ring, norm_neg, norm_half] at h₂
  exact ⟨by linarith, by linarith⟩

/-- The point with radius `x` and angle `w` in the eccentric annulus. -/
def annulusPoint (x : Icc (0 : ℝ) 1 × Circle) : ℂ :=
  (((1 - (x.1 : ℝ)) / 4 : ℝ) : ℂ) + ((1 / 12 + 11 / 12 * (x.1 : ℝ) : ℝ) : ℂ) * (x.2 : ℂ)

theorem continuous_annulusPoint : Continuous annulusPoint := by unfold annulusPoint; fun_prop

theorem annulusPoint_zero (w : Circle) :
    annulusPoint (⟨0, left_mem_Icc.2 zero_le_one⟩, w) = 1 / 4 + 1 / 12 * (w : ℂ) := by
  simp [annulusPoint]

theorem annulusPoint_one (w : Circle) :
    annulusPoint (⟨1, right_mem_Icc.2 zero_le_one⟩, w) = w := by
  norm_num [annulusPoint]

theorem annulusPoint_mem (x : Icc (0 : ℝ) 1 × Circle) : annulusPoint x ∈ eccentricAnnulus := by
  obtain ⟨⟨r, h₀, h₁⟩, w⟩ := x
  have hb : (0 : ℝ) ≤ 1 / 12 + 11 / 12 * r := by linarith
  have n₁ : ‖(((1 - r) / 4 : ℝ) : ℂ)‖ = (1 - r) / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have n₂ : ‖((1 / 12 + 11 / 12 * r : ℝ) : ℂ) * (w : ℂ)‖ = 1 / 12 + 11 / 12 * r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hb]
  refine ⟨(norm_add_le _ _).trans (by rw [n₁, n₂]; linarith), ?_⟩
  have e : annulusPoint (⟨r, h₀, h₁⟩, w) - 1 / 4 =
      ((1 / 12 + 11 / 12 * r : ℝ) : ℂ) * (w : ℂ) - ((r / 4 : ℝ) : ℂ) := by
    simp only [annulusPoint]; push_cast; ring
  rw [e]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [n₂, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

theorem injective_annulusPoint : Injective annulusPoint := by
  rintro ⟨⟨r, h₀, h₁⟩, w⟩ ⟨⟨r', h₀', h₁'⟩, w'⟩ h
  simp only [annulusPoint] at h
  have e : ((1 / 12 + 11 / 12 * r : ℝ) : ℂ) * (w : ℂ) - ((1 / 12 + 11 / 12 * r' : ℝ) : ℂ) * w' =
      (((r - r') / 4 : ℝ) : ℂ) := by
    push_cast at h ⊢; linear_combination h
  have n : ∀ (t : ℝ) (v : Circle), 0 ≤ t → ‖((1 / 12 + 11 / 12 * t : ℝ) : ℂ) * (v : ℂ)‖ =
      1 / 12 + 11 / 12 * t := fun t v ht => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have key := abs_norm_sub_norm_le (((1 / 12 + 11 / 12 * r : ℝ) : ℂ) * (w : ℂ))
    (((1 / 12 + 11 / 12 * r' : ℝ) : ℂ) * (w' : ℂ))
  rw [e, n r w h₀, n r' w' h₀', Complex.norm_real, Real.norm_eq_abs,
    show 1 / 12 + 11 / 12 * r - (1 / 12 + 11 / 12 * r') = 11 / 12 * (r - r') by ring, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 11 / 12), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)] at key
  obtain rfl : r = r' := by
    have := abs_nonneg (r - r')
    exact sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
  have hne : ((1 / 12 + 11 / 12 * r : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith
  exact Prod.ext rfl (Circle.coe_injective (mul_left_cancel₀ hne (add_left_cancel h)))

theorem exists_annulusPoint_eq {z : ℂ} (hz : z ∈ eccentricAnnulus) :
    ∃ x, annulusPoint x = z := by
  let f : ℝ → ℝ := fun r => ‖z - (((1 - r) / 4 : ℝ) : ℂ)‖ - (1 / 12 + 11 / 12 * r)
  have hf : Continuous f := by simp only [f]; fun_prop
  have h₀ : 0 ≤ f 0 := by
    have e : f 0 = ‖z - 1 / 4‖ - 1 / 12 := by norm_num [f]
    linarith [hz.2]
  have h₁ : f 1 ≤ 0 := by
    have e : f 1 = ‖z‖ - 1 := by norm_num [f]
    linarith [hz.1]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn ⟨h₁, h₀⟩
  have hb : 0 < 1 / 12 + 11 / 12 * r := by linarith [hr.1]
  let v := (z - (((1 - r) / 4 : ℝ) : ℂ)) / ((1 / 12 + 11 / 12 * r : ℝ) : ℂ)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le]
    rw [div_eq_one_iff_eq hb.ne']
    simp only [f] at hfr
    linarith
  refine ⟨(⟨r, hr⟩, ⟨v, mem_sphere_zero_iff_norm.2 hv⟩), ?_⟩
  simp only [annulusPoint, v]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hb.ne')]
  ring

/-- The product of the segment and the circle is the eccentric annulus. -/
def annulusHomeomorph : (Icc (0 : ℝ) 1 × Circle) ≃ₜ eccentricAnnulus :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => (⟨annulusPoint x, annulusPoint_mem x⟩ : eccentricAnnulus))
      ⟨fun _ _ h => injective_annulusPoint (congrArg Subtype.val h),
        fun z => (exists_annulusPoint_eq z.2).imp fun _ => Subtype.ext⟩)
    (continuous_annulusPoint.subtype_mk _)

/-- The radial squeeze which collapses the first leg. -/
def legSqueeze (z : ℂ) : ℂ :=
  -1 / 4 + ((min 1 (3 - 1 / (4 * ‖z + 1 / 4‖)) : ℝ) : ℂ) * (z + 1 / 4)

theorem legSqueeze_of_far {z : ℂ} (h : 1 / 8 ≤ ‖z + 1 / 4‖) : legSqueeze z = z := by
  have : 1 / (4 * ‖z + 1 / 4‖) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  simp only [legSqueeze, min_eq_left (by linarith : (1 : ℝ) ≤ 3 - 1 / (4 * ‖z + 1 / 4‖))]
  push_cast
  ring

theorem norm_legSqueeze_add {z : ℂ} (h : 1 / 12 ≤ ‖z + 1 / 4‖) :
    ‖legSqueeze z + 1 / 4‖ = min ‖z + 1 / 4‖ (3 * ‖z + 1 / 4‖ - 1 / 4) := by
  have h0 : 0 < ‖z + 1 / 4‖ := by linarith
  have hk : 0 ≤ min 1 (3 - 1 / (4 * ‖z + 1 / 4‖)) := le_min zero_le_one (by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith)
  rw [legSqueeze, show ∀ a : ℂ, -1 / 4 + a + 1 / 4 = a from fun a => by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hk, min_mul_of_nonneg _ _ h0.le, one_mul, sub_mul]
  rw [div_mul_eq_mul_div, one_mul]
  congr 2
  rw [mul_comm 4, ← div_div, div_self h0.ne']

theorem legSqueeze_mem {z : ℂ} (hz : z ∈ pantsSet) : legSqueeze z ∈ eccentricAnnulus := by
  by_cases h : 1 / 8 ≤ ‖z + 1 / 4‖
  · rw [legSqueeze_of_far h]; exact ⟨hz.1, hz.2.2⟩
  · have e := norm_legSqueeze_add hz.2.1
    have b := bounds_of_near_leg (z := legSqueeze z)
      (e.trans_le ((min_le_left _ _).trans (not_le.1 h).le))
    exact ⟨by linarith [b.1], by linarith [b.2]⟩

theorem continuousOn_legSqueeze : ContinuousOn legSqueeze pantsSet := by
  unfold legSqueeze
  refine continuousOn_const.add (ContinuousOn.mul ?_ (by fun_prop))
  refine Complex.continuous_ofReal.comp_continuousOn
    ((continuous_const.min continuous_id).comp_continuousOn ?_)
  exact continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun z hz => by
    have := hz.2.1; positivity)

/-- The squeeze collapses the first leg and nothing else. -/
theorem legSqueeze_eq_iff {z z' : ℂ} (hz : z ∈ pantsSet) (hz' : z' ∈ pantsSet) :
    legSqueeze z = legSqueeze z' ↔
      z = z' ∨ ‖z + 1 / 4‖ = 1 / 12 ∧ ‖z' + 1 / 4‖ = 1 / 12 := by
  constructor
  · intro h
    have e : min ‖z + 1 / 4‖ (3 * ‖z + 1 / 4‖ - 1 / 4) =
        min ‖z' + 1 / 4‖ (3 * ‖z' + 1 / 4‖ - 1 / 4) := by
      rw [← norm_legSqueeze_add hz.2.1, ← norm_legSqueeze_add hz'.2.1, h]
    have er : ‖z + 1 / 4‖ = ‖z' + 1 / 4‖ := by
      rcases le_total ‖z + 1 / 4‖ (1 / 8) with a | a <;>
        rcases le_total ‖z' + 1 / 4‖ (1 / 8) with b | b <;>
        simp only [min_def] at e <;> split_ifs at e <;> linarith
    rcases (hz.2.1).eq_or_lt with r | r
    · exact Or.inr ⟨r.symm, er ▸ r.symm⟩
    · left
      have hk : min 1 (3 - 1 / (4 * ‖z + 1 / 4‖)) ≠ 0 := ne_of_gt (lt_min one_pos (by
        rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith))
      simp only [legSqueeze, ← er, add_right_inj] at h
      exact add_right_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hk) h)
  · rintro (rfl | ⟨a, b⟩)
    · rfl
    · simp only [legSqueeze, a, b]; norm_num

theorem exists_legSqueeze_eq {y : ℂ} (hy : y ∈ eccentricAnnulus) :
    ∃ z ∈ pantsSet, legSqueeze z = y := by
  by_cases h : 1 / 8 ≤ ‖y + 1 / 4‖
  · exact ⟨y, ⟨hy.1, by linarith, hy.2⟩, legSqueeze_of_far h⟩
  obtain ⟨w, hw⟩ : ∃ w : Circle, y + 1 / 4 = (‖y + 1 / 4‖ : ℂ) * w :=
    ⟨Circle.exp (y + 1 / 4).arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  set r := ‖y + 1 / 4‖
  have hr : r < 1 / 8 := not_le.1 h
  have hr₀ : 0 ≤ r := norm_nonneg _
  let t : ℝ := (r + 1 / 4) / 3
  have ht : ‖-1 / 4 + (t : ℂ) * w + 1 / 4‖ = t := by
    rw [show -1 / 4 + (t : ℂ) * w + 1 / 4 = t * w by ring, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have b := bounds_of_near_leg (z := -1 / 4 + (t : ℂ) * w) (by rw [ht]; simp only [t]; linarith)
  refine ⟨-1 / 4 + (t : ℂ) * w, ⟨by linarith [b.1], by rw [ht]; simp only [t]; linarith,
    by linarith [b.2]⟩, ?_⟩
  rw [legSqueeze, ht, min_eq_right (by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by simp only [t]; positivity)]
    simp only [t]; linarith)]
  have e : (3 - 1 / (4 * t)) * t = r := by
    have : t ≠ 0 := ne_of_gt (by simp only [t]; positivity)
    field_simp
    simp only [t]; ring
  rw [show -1 / 4 + (t : ℂ) * w + 1 / 4 = t * w by ring, ← mul_assoc, ← Complex.ofReal_mul, e,
    ← hw]
  ring

/-- The radius and the angle. -/
def pantsCoord (q : pantsSet) : Icc (0 : ℝ) 1 × Circle :=
  annulusHomeomorph.symm ⟨legSqueeze q, legSqueeze_mem q.2⟩

theorem annulusPoint_pantsCoord (q : pantsSet) :
    annulusPoint (pantsCoord q) = legSqueeze q :=
  congrArg Subtype.val (annulusHomeomorph.apply_symm_apply ⟨legSqueeze q, legSqueeze_mem q.2⟩)

theorem continuous_pantsCoord : Continuous pantsCoord :=
  annulusHomeomorph.symm.continuous.comp
    (continuousOn_legSqueeze.domRestrict.subtype_mk _)

theorem pantsCoord_eq_iff (q q' : pantsSet) :
    pantsCoord q = pantsCoord q' ↔ q = q' ∨
      ‖(q : ℂ) + 1 / 4‖ = 1 / 12 ∧ ‖(q' : ℂ) + 1 / 4‖ = 1 / 12 := by
  rw [Subtype.ext_iff, ← legSqueeze_eq_iff q.2 q'.2, ← annulusPoint_pantsCoord,
    ← annulusPoint_pantsCoord, injective_annulusPoint.eq_iff]

theorem surjective_pantsCoord : Surjective pantsCoord := fun x => by
  obtain ⟨z, hz, e⟩ := exists_legSqueeze_eq (annulusPoint_mem x)
  exact ⟨⟨z, hz⟩, injective_annulusPoint ((annulusPoint_pantsCoord _).trans e)⟩

/-- The waist. -/
theorem pantsCoord_waist {q : pantsSet} {w : Circle} (h : (q : ℂ) = w) :
    pantsCoord q = (⟨1, right_mem_Icc.2 zero_le_one⟩, w) := by
  refine injective_annulusPoint ?_
  rw [annulusPoint_pantsCoord, annulusPoint_one, h, legSqueeze_of_far]
  have := norm_sub_norm_le (w : ℂ) (-1 / 4)
  rw [Circle.norm_coe, show (w : ℂ) - -1 / 4 = w + 1 / 4 by ring, neg_div, norm_neg,
    norm_quarter] at this
  linarith

/-- The radius vanishes on the second leg and only there. -/
theorem pantsCoord_fst_eq_zero_iff (q : pantsSet) :
    ((pantsCoord q).1 : ℝ) = 0 ↔ ‖(q : ℂ) - 1 / 4‖ = 1 / 12 := by
  constructor
  · intro h
    have e : pantsCoord q = (⟨0, left_mem_Icc.2 zero_le_one⟩, (pantsCoord q).2) :=
      Prod.ext (Subtype.ext h) rfl
    have hs : ‖legSqueeze q - 1 / 4‖ = 1 / 12 := by
      rw [← annulusPoint_pantsCoord, e, annulusPoint_zero, add_sub_cancel_left, norm_mul,
        Circle.norm_coe]
      norm_num
    by_cases hf : 1 / 8 ≤ ‖(q : ℂ) + 1 / 4‖
    · rwa [legSqueeze_of_far hf] at hs
    · have b := bounds_of_near_leg (z := legSqueeze q)
        ((norm_legSqueeze_add q.2.2.1).trans_le ((min_le_left _ _).trans (not_le.1 hf).le))
      linarith [b.2]
  · intro h
    have hf : 1 / 8 ≤ ‖(q : ℂ) + 1 / 4‖ := by
      by_contra hf
      linarith [(bounds_of_near_leg (not_le.1 hf).le).2]
    let v : Circle := ⟨12 * ((q : ℂ) - 1 / 4), mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, h]; norm_num)⟩
    have e : pantsCoord q = (⟨0, left_mem_Icc.2 zero_le_one⟩, v) :=
      injective_annulusPoint (by
        rw [annulusPoint_pantsCoord, annulusPoint_zero, legSqueeze_of_far hf]
        simp only [v]; ring)
    rw [e]

/-- A function on the pants without zeros, with the argument of `z + 1 / 4` on the waist and
constant on the first leg. -/
def phaseAux (z : ℂ) : ℂ :=
  ((1 - max 0 (min 1 (24 * (1 / 8 - ‖z + 1 / 4‖))) : ℝ) : ℂ) *
      (z - 1 / 4 + ((max 0 (min 1 (2 * ‖z‖ - 1)) / 2 : ℝ) : ℂ)) -
    ((max 0 (min 1 (24 * (1 / 8 - ‖z + 1 / 4‖))) : ℝ) : ℂ)

theorem phaseAux_ne_zero {z : ℂ} (hz : z ∈ pantsSet) : phaseAux z ≠ 0 := by
  intro h
  unfold phaseAux at h
  set l := max 0 (min 1 (24 * (1 / 8 - ‖z + 1 / 4‖))) with hl
  set t := max 0 (min 1 (2 * ‖z‖ - 1)) with ht
  have hl₀ : 0 ≤ l := le_max_left _ _
  have hl₁ : l ≤ 1 := max_le zero_le_one (min_le_left _ _)
  by_cases hf : 1 / 8 ≤ ‖z + 1 / 4‖
  · have l0 : l = 0 := by
      rw [hl, max_eq_left ((min_le_right _ _).trans (by linarith))]
    simp only [l0, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero] at h
    have hz' : z = ((1 / 4 - t / 2 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination h
    by_cases hh : ‖z‖ ≤ 1 / 2
    · have t0 : t = 0 := by rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith))]
      have := hz.2.2
      rw [hz', t0] at this
      norm_num at this
    · have t0 : 0 ≤ t ∧ t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      rw [hz', Complex.norm_real, Real.norm_eq_abs] at hh
      exact hh (abs_le.2 ⟨by linarith, by linarith⟩)
  · have t0 : t = 0 := by
      have := (bounds_of_near_leg (not_le.1 hf).le).1
      rw [ht, max_eq_left ((min_le_right _ _).trans (by linarith))]
    have hre := congrArg Complex.re h
    have hb := abs_le.1 ((Complex.abs_re_le_norm (z + 1 / 4)).trans (not_le.1 hf).le)
    simp only [t0, zero_div, Complex.ofReal_zero, add_zero, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    norm_num [Complex.add_re] at hb hre
    nlinarith

/-- The direction of a complex number, as a point of the circle. -/
def direction (z : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨(z : ℂ) / ‖(z : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩

theorem continuous_direction : Continuous direction := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.div₀ (by fun_prop) fun z => by simpa using z.2

/-- The angle of the phase: that of the auxiliary function less that about the first leg. -/
def legPhase (q : pantsSet) : Circle :=
  direction ⟨phaseAux q, phaseAux_ne_zero q.2⟩ / direction ⟨(q : ℂ) + 1 / 4, fun h => by
    have := q.2.2.1; rw [h, norm_zero] at this; norm_num at this⟩

theorem continuous_legPhase : Continuous legPhase := by
  refine Continuous.div' (continuous_direction.comp (Continuous.subtype_mk ?_ _))
    (continuous_direction.comp (Continuous.subtype_mk (by fun_prop) _))
  unfold phaseAux
  fun_prop

/-- The phase is `1` on the waist. -/
theorem legPhase_waist {q : pantsSet} {w : Circle} (h : (q : ℂ) = w) : legPhase q = 1 := by
  refine div_eq_one.2 (congrArg direction (Subtype.ext ?_))
  have hf : 1 / 8 ≤ ‖(w : ℂ) + 1 / 4‖ := by
    by_contra hf
    linarith [(bounds_of_near_leg (not_le.1 hf).le).1, Circle.norm_coe w]
  show phaseAux q = (q : ℂ) + 1 / 4
  rw [h, phaseAux, max_eq_left ((min_le_right _ _).trans (by linarith)), Circle.norm_coe]
  norm_num
  ring

/-- The phase winds once around the first leg. -/
theorem legPhase_leg {q : pantsSet} {w : Circle} (h : (q : ℂ) + 1 / 4 = 1 / 12 * w) :
    legPhase q = Circle.exp π / w := by
  have hn : ‖(q : ℂ) + 1 / 4‖ = 1 / 12 := by rw [h, norm_mul, Circle.norm_coe]; norm_num
  rw [legPhase]
  refine congrArg₂ (· / ·) (Circle.coe_injective ?_) (Circle.coe_injective ?_)
  · show phaseAux q / (‖phaseAux q‖ : ℂ) = Circle.exp π
    have e : phaseAux q = -1 := by
      rw [phaseAux, hn]; norm_num
    rw [e, Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  · show ((q : ℂ) + 1 / 4) / (‖(q : ℂ) + 1 / 4‖ : ℂ) = w
    rw [hn, h]; norm_num

end BordismPresentation.Model.Anomaly
