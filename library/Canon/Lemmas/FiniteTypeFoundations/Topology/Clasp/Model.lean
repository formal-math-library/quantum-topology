/-
The tubes of a row of clasps are carried to square tubes.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Slabs
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Straighten

/-!
# The square model of a row of clasps

Turning the planes of the hooks about the middle line of each slab and straightening the hooks
carries the open tubes of a row of clasps to open square tubes, by a homeomorphism of space which
moves nothing outside the slabs or near the front and back faces and keeps the top and bottom
faces.

## Main results

* `FiniteTypeFoundations.Clasp.exists_squareModel`.
-/

open Set Topology Real

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

/-- The angle by which the planes of the hooks are turned at the height `z`. -/
def planeAngle (z : ℝ) : ℝ :=
  π / 4 * (1 + smoothTransition (z / 48 - 2) - smoothTransition (-z / 48 - 2))

/-- The cutoff of the turn at the distance `r` from the middle line. -/
def turnTaper (r : ℝ) : ℝ :=
  max 0 (min 1 ((118 - r) / 12))

/-- The turn by the angle `c * planeAngle`. -/
def planeTurn (c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let θ := c * planeAngle p.2.2 * turnTaper √(p.1 ^ 2 + p.2.1 ^ 2)
  (p.1 * cos θ - p.2.1 * sin θ, p.1 * sin θ + p.2.1 * cos θ, p.2.2)

theorem planeTurn_planeTurn (c : ℝ) (p : ℝ × ℝ × ℝ) : planeTurn (-c) (planeTurn c p) = p := by
  set θ := c * planeAngle p.2.2 * turnTaper √(p.1 ^ 2 + p.2.1 ^ 2) with hθ
  have e : √((p.1 * cos θ - p.2.1 * sin θ) ^ 2 + (p.1 * sin θ + p.2.1 * cos θ) ^ 2) =
      √(p.1 ^ 2 + p.2.1 ^ 2) := by
    congr 1
    linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * sin_sq_add_cos_sq θ
  simp only [planeTurn, ← hθ, e]
  rw [show -c * planeAngle p.2.2 * turnTaper √(p.1 ^ 2 + p.2.1 ^ 2) = -θ by rw [hθ]; ring,
    cos_neg, sin_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · linear_combination p.1 * sin_sq_add_cos_sq θ
  · linear_combination p.2.1 * sin_sq_add_cos_sq θ

theorem continuous_planeTurn (c : ℝ) : Continuous (planeTurn c) := by
  have hs : Continuous fun z : ℝ => planeAngle z := by
    unfold planeAngle
    exact continuous_const.mul (((continuous_const.add
      (smoothTransition.continuous.comp' (by fun_prop)))).sub
      (smoothTransition.continuous.comp' (by fun_prop)))
  unfold planeTurn turnTaper
  fun_prop

theorem planeTurn_of_far {c : ℝ} {p : ℝ × ℝ × ℝ} (h : 118 ≤ |p.1| ∨ 118 ≤ |p.2.1|) :
    planeTurn c p = p := by
  have hr : 118 ≤ √(p.1 ^ 2 + p.2.1 ^ 2) := by
    rcases h with h | h
    · exact h.trans (abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    · exact h.trans (abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have e : turnTaper √(p.1 ^ 2 + p.2.1 ^ 2) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  simp [planeTurn, e]

theorem hookSide_neg (T : ℝ) : hookSide (-T) = -hookSide T := by
  rw [hookSide, hookSide, show (-T + 1) / 2 = 1 - (T + 1) / 2 by ring, smoothTransition_one_sub]
  ring

theorem hookHeight_neg (T l : ℝ) : hookHeight (-T) l = hookHeight T l := by
  simp [hookHeight, hookRise, hookSide_neg]

variable {g : ℕ}

/-- The heights along a hook decide its angle and the scale of its discs. -/
theorem outward_eq {T : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 2) :
    smoothTransition (240 * hookHeight T (hookSize T w) / 48 - 2) = outward T ∧
      smoothTransition (-(240 * hookHeight T (hookSize T w)) / 48 - 2) = 0 := by
  rcases le_or_gt 1 (hookRise T) with h | h
  · rw [hookHeight_of_one_le h]
    refine ⟨by rw [outward]; congr 1; ring, smoothTransition.zero_of_nonpos ?_⟩
    linarith
  · obtain ⟨h1, h2⟩ := hookHeight_mem (hookSize_mem_of_le (h.le.trans one_le_two) hw) h
    rw [outward_of_le (h.le.trans one_le_two)]
    exact ⟨smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)⟩

/-- A point of a tube in its turned coordinates. -/
theorem planeTurn_claspTube (i : Fin g) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (planeTurn 1 (chart i (claspTube (Sum.inl i) (t, w))) =
      (20 * discScale (hookParam t) * w.re,
        240 * (hookSize (hookParam t) w * hookSide (hookParam t)),
        240 * hookHeight (hookParam t) (hookSize (hookParam t) w))) ∧
    turnHalf (planeTurn 1 (chart i (claspTube (Sum.inr i) (t, w)))) =
      (-(20 * discScale (hookParam t) * w.re),
        240 * (hookSize (-hookParam t) w * hookSide (-hookParam t)),
        240 * hookHeight (-hookParam t) (hookSize (-hookParam t) w)) := by
  set T := hookParam t with hT
  obtain ⟨ho, ho'⟩ := outward_eq (T := T) (hw.trans one_le_two)
  have hsize : hookSize (-T) w = hookSize T w := by
    simp [hookSize, discScale, outward, hookRise, hookSide_neg]
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  obtain ⟨hd0, hd1⟩ := discScale_mem T
  have hC := abs_le.1 (abs_hookSide_le T)
  set r := 240 * (hookSize T w * hookSide T) with hr
  set b := 20 * discScale T * w.re with hb
  have hr0 : |r| ≤ 80 := by
    rw [hr, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]
    have h1 : |hookSize T w| ≤ 1 / 3 := by
      rw [hookSize, abs_le]; constructor <;> nlinarith
    nlinarith [abs_nonneg (hookSize T w), abs_nonneg (hookSide T), abs_hookSide_le T]
  have hb0 : |b| ≤ 20 := by
    rw [hb, abs_le]; constructor <;> nlinarith
  have htaper : ∀ θ : ℝ, turnTaper √((r * cos θ + b * sin θ) ^ 2 + (r * sin θ - b * cos θ) ^ 2) =
      1 := fun θ => by
    have h : √((r * cos θ + b * sin θ) ^ 2 + (r * sin θ - b * cos θ) ^ 2) ≤ 106 := by
      rw [sqrt_le_left (by norm_num)]
      have e : (r * cos θ + b * sin θ) ^ 2 + (r * sin θ - b * cos θ) ^ 2 = r ^ 2 + b ^ 2 := by
        linear_combination (r ^ 2 + b ^ 2) * sin_sq_add_cos_sq θ
      rw [e, ← sq_abs r, ← sq_abs b]
      nlinarith [abs_nonneg r, abs_nonneg b]
    rw [turnTaper, min_eq_left (by linarith), max_eq_right zero_le_one]
  constructor
  · have e : chart i (claspTube (Sum.inl i) (t, w)) =
        (r * cos (Clasp.angle (Sum.inl i : ArcIndex g g) T) +
            b * sin (Clasp.angle (Sum.inl i : ArcIndex g g) T),
          r * sin (Clasp.angle (Sum.inl i : ArcIndex g g) T) -
            b * cos (Clasp.angle (Sum.inl i : ArcIndex g g) T),
          240 * hookHeight T (hookSize T w)) := by
      simp only [chart_apply, claspTube, pair, Sum.elim_inl, id_eq, faceSign, ← hT,
        handleCoord_handlePoint, sub_self, add_zero, hr, hb]
      simp [handlePoint]
      constructor <;> [ring; ring]
    rw [e]
    set θ := Clasp.angle (Sum.inl i : ArcIndex g g) T with hθ
    have hsum : planeAngle (240 * hookHeight T (hookSize T w)) = π / 2 - θ := by
      rw [planeAngle, ho, ho', hθ, Clasp.angle, faceSign]; ring
    simp only [planeTurn, htaper, one_mul, mul_one, hsum, cos_pi_div_two_sub, sin_pi_div_two_sub]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · linear_combination b * sin_sq_add_cos_sq θ
    · linear_combination r * sin_sq_add_cos_sq θ
  · have e : chart i (claspTube (Sum.inr i) (t, w)) =
        (-r * cos (Clasp.angle (Sum.inr i : ArcIndex g g) T) +
            b * sin (Clasp.angle (Sum.inr i : ArcIndex g g) T),
          -r * sin (Clasp.angle (Sum.inr i : ArcIndex g g) T) -
            b * cos (Clasp.angle (Sum.inr i : ArcIndex g g) T),
          -(240 * hookHeight T (hookSize T w))) := by
      simp only [chart_apply, claspTube, pair, Sum.elim_inr, id_eq, faceSign, ← hT,
        handleCoord_handlePoint, sub_self, add_zero, hr, hb]
      simp [handlePoint]
      constructor <;> [ring; ring]
    rw [e]
    set θ := Clasp.angle (Sum.inr i : ArcIndex g g) T with hθ
    have hsum : planeAngle (-(240 * hookHeight T (hookSize T w))) = -θ := by
      rw [planeAngle, ho', show - -(240 * hookHeight T (hookSize T w)) / 48 - 2 =
        240 * hookHeight T (hookSize T w) / 48 - 2 by ring, ho, hθ, Clasp.angle, faceSign]
      ring
    have hrad : √((-r * cos θ + b * sin θ) ^ 2 + (-r * sin θ - b * cos θ) ^ 2) =
        √((r * cos (-θ) + b * sin (-θ)) ^ 2 + (r * sin (-θ) - b * cos (-θ)) ^ 2) := by
      rw [cos_neg, sin_neg]; congr 1; ring
    simp only [planeTurn]
    rw [hrad, htaper]
    simp only [one_mul, mul_one, hsum, cos_neg, sin_neg, turnHalf_apply,
      hookSide_neg, hookHeight_neg, hsize, neg_neg]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · linear_combination -b * sin_sq_add_cos_sq θ
    · simp only [hr]
      linear_combination -(240 * (hookSize T w * hookSide T)) * sin_sq_add_cos_sq θ

/-- The points of the open tubes in the turned coordinates. -/
theorem exists_tube_iff_roundTop (s : ℝ) (hs : |s| = 1) (p : ℝ × ℝ × ℝ) :
    (∃ T ∈ Icc (-6 : ℝ) 6, ∃ w : ℂ, ‖w‖ < 1 ∧
      p = (s * (20 * discScale T * w.re), 240 * (hookSize T w * hookSide T),
        240 * hookHeight T (hookSize T w))) ↔ p ∈ roundTop := by
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  constructor
  · rintro ⟨T, hT, w, hw, rfl⟩
    have hl := (hookSize_mem T (hw.le.trans one_le_two)).1
    have hlow : ∀ h : ¬ 1 ≤ hookRise T, hookHeight T (hookSize T w) ∈ Ioo (-(1 / 5) : ℝ) (1 / 5) :=
      fun h => hookHeight_mem (hookSize_mem_of_le (by linarith [not_le.1 h])
        (hw.le.trans one_le_two)) (not_le.1 h)
    have hd : radiusScale (240 * hookHeight T (hookSize T w)) = discScale T := by
      rw [radiusScale, (outward_eq (hw.le.trans one_le_two)).1, discScale]
    have hG : hookGauge (240 * (hookSize T w * hookSide T), 240 * hookHeight T (hookSize T w)) =
        240 * hookSize T w := by
      have h := hookGauge_smul (show (0 : ℝ) < 240 by norm_num)
        (hookSize T w * hookSide T, hookHeight T (hookSize T w))
      rw [hookGauge_hook (by linarith)] at h
      exact h
    refine ⟨?_, ?_⟩
    · by_cases h : 1 ≤ hookRise T
      · dsimp only
        rw [hookHeight_of_one_le h]
        have h6 : |T| ≤ 6 := abs_le.2 ⟨hT.1, hT.2⟩
        rw [hookRise_eq (hookRise_nonneg_iff.1 (zero_le_one.trans h))]
        linarith
      · have := hlow h
        dsimp only
        linarith [this.2]
    · dsimp only
      rw [hd, hG]
      have hn : w.re ^ 2 + w.im ^ 2 < 1 := by
        have e := Complex.sq_norm w
        rw [Complex.normSq_apply] at e
        nlinarith [norm_nonneg w]
      have hd0 := (discScale_mem T).1
      have e : (240 * hookSize T w - 60) ^ 2 + (s * (20 * discScale T * w.re)) ^ 2 =
          (20 * discScale T) ^ 2 * (w.re ^ 2 + w.im ^ 2) := by
        rw [hookSize]
        linear_combination (20 * discScale T * w.re) ^ 2 * hss
      rw [e]
      exact mul_lt_of_lt_one_right (by nlinarith) hn
  · rintro ⟨hz, hlt⟩
    obtain ⟨hd0, hd1⟩ := radiusScale_mem p.2.2
    have hG : 0 < hookGauge p.2 := by
      have : |hookGauge p.2 - 60| < 20 := (roundTop_bounds ⟨hz, hlt⟩).2.1
      linarith [(abs_lt.1 this).1]
    have hsm : hookGauge (p.2.1 / 240, p.2.2 / 240) = hookGauge p.2 / 240 := by
      have h := hookGauge_smul (show (0 : ℝ) < 240 by norm_num) (p.2.1 / 240, p.2.2 / 240)
      rw [show (240 : ℝ) • (p.2.1 / 240, p.2.2 / 240) = p.2 by
        ext <;> simp <;> ring] at h
      linarith
    obtain ⟨T, hT, hy, hh⟩ := exists_hook (y := p.2.1 / 240) (z := p.2.2 / 240) (by linarith)
      (by rw [hsm]; positivity)
    rw [hsm] at hy hh
    have hd : radiusScale p.2.2 = discScale T := by
      rw [radiusScale, discScale, outward]
      congr 2
      rcases le_or_gt 1 (hookRise T) with h | h
      · congr 1
        rw [hookHeight_of_one_le h] at hh
        linarith
      · rw [smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos (by linarith)]
        have h1 := smoothTransition.nonneg (hookRise T)
        have h2 := smoothTransition.le_one (hookRise T)
        have h3 := abs_lt.1 (roundTop_bounds ⟨hz, hlt⟩).2.1
        rw [hookHeight] at hh
        rcases le_or_gt (hookRise T) 0 with h0 | h0
        · rw [smoothTransition.zero_of_nonpos h0] at hh
          nlinarith
        · have h4 : hookGauge p.2 / 240 + (1 / 3 - hookGauge p.2 / 240) *
              smoothTransition (hookRise T) ≤ 1 / 3 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h4 h0.le]
    rw [hd] at hlt hd0 hd1
    set w : ℂ := ⟨s * p.1 / (20 * discScale T), (hookGauge p.2 - 60) / (20 * discScale T)⟩ with hw
    have hne : 20 * discScale T ≠ 0 := by linarith
    have hsize : hookSize T w = hookGauge p.2 / 240 := by
      rw [hookSize, hw]; field_simp; ring
    refine ⟨T, hT, w, ?_, ?_⟩
    · have hn : ‖w‖ ^ 2 < 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hw]
        have e : s * p.1 / (20 * discScale T) * (s * p.1 / (20 * discScale T)) +
            (hookGauge p.2 - 60) / (20 * discScale T) * ((hookGauge p.2 - 60) / (20 * discScale T)) =
            ((hookGauge p.2 - 60) ^ 2 + (s * s) * p.1 ^ 2) / (20 * discScale T) ^ 2 := by
          field_simp; ring
        rw [e, hss, one_mul, div_lt_one (by positivity)]
        exact hlt
      nlinarith [norm_nonneg w]
    · rw [hsize]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show p.1 = s * (20 * discScale T * (s * p.1 / (20 * discScale T)))
        rw [mul_div_cancel₀ _ hne, ← mul_assoc, hss, one_mul]
      · linarith
      · linarith

/-- A tube of one pair in the cube, seen in its slab. -/
theorem mem_tube_iff (i : Fin g) (q : Space) (hX : |(chart i q).1| ≤ 120) :
    (planeTurn 1 (chart i q) ∈ roundTop ↔
        q ∈ claspTube (Sum.inl i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (turnHalf (planeTurn 1 (chart i q)) ∈ roundTop ↔
        q ∈ claspTube (Sum.inr i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)) := by
  have hinj : Function.Injective (planeTurn 1) :=
    Function.LeftInverse.injective (planeTurn_planeTurn 1)
  have hpar : ∀ T ∈ Icc (-6 : ℝ) 6, (T / 6 + 1) / 2 ∈ Icc (0 : ℝ) 1 ∧
      hookParam ((T / 6 + 1) / 2) = T := fun T hT => by
    refine ⟨⟨by linarith [hT.1], by linarith [hT.2]⟩, ?_⟩
    rw [hookParam]; ring
  have hpar' : ∀ t ∈ Icc (0 : ℝ) 1, hookParam t ∈ Icc (-6 : ℝ) 6 := fun t ht => by
    simp only [hookParam, mem_Icc]
    constructor <;> linarith [ht.1, ht.2]
  constructor
  · rw [← exists_tube_iff_roundTop 1 abs_one]
    constructor
    · rintro ⟨T, hT, w, hw, e⟩
      obtain ⟨ht, hT'⟩ := hpar T hT
      refine ⟨((T / 6 + 1) / 2, w), ⟨ht, by simpa using hw⟩, (chart i).injective (hinj ?_)⟩
      rw [(planeTurn_claspTube i _ hw.le).1, hT', e, one_mul]
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      have hw' : ‖w‖ < 1 := by simpa using hw
      exact ⟨_, hpar' t ht, w, hw', by rw [(planeTurn_claspTube i t hw'.le).1, one_mul]⟩
  · rw [← exists_tube_iff_roundTop (-1) (by norm_num)]
    have hd : ∀ T, discScale (-T) = discScale T := fun T => by
      simp [discScale, outward, hookRise, hookSide_neg]
    constructor
    · rintro ⟨T, hT, w, hw, e⟩
      obtain ⟨ht, hT'⟩ := hpar (-T) ⟨by linarith [hT.2], by linarith [hT.1]⟩
      refine ⟨((-T / 6 + 1) / 2, w), ⟨ht, by simpa using hw⟩,
        (chart i).injective (hinj (turnHalf.injective ?_))⟩
      rw [(planeTurn_claspTube i _ hw.le).2, hT', e, neg_neg, hd, neg_one_mul]
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      have hw' : ‖w‖ < 1 := by simpa using hw
      refine ⟨-hookParam t, ⟨by linarith [(hpar' t ht).2], by linarith [(hpar' t ht).1]⟩, w, hw', ?_⟩
      rw [(planeTurn_claspTube i t hw'.le).2, hd, neg_one_mul]

/-- **The square model of a row of clasps.** -/
theorem exists_squareModel (g : ℕ) :
    ∃ Θ : Space ≃ₜ Space,
      (∀ q, (∀ i : Fin g, 120 ≤ |(chart i q).1| ∨ 239 ≤ |(chart i q).2.1|) → Θ q = q) ∧
      (∀ q, (9 / 10 ≤ |q 2| → Θ q 2 = q 2) ∧ (9 / 10 ≤ |Θ q 2| → Θ q 2 = q 2)) ∧
      ∀ (i : Fin g) q, |(chart i q).1| ≤ 120 → |q 2| ≤ 1 →
        |(chart i (Θ q)).1| ≤ 120 ∧
        (chart i (Θ q) ∈ squareTop 5 ↔
          q ∈ claspTube (Sum.inl i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)) ∧
        (turnHalf (chart i (Θ q)) ∈ squareTop 5 ↔
          q ∈ claspTube (Sum.inr i) '' (Icc 0 1 ×ˢ Metric.ball (0 : ℂ) 1)) := by
  obtain ⟨τ, hτ, hτz, hτiff⟩ := exists_straighten
  let ρ : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := planeTurn 1
      invFun := planeTurn (-1)
      left_inv := planeTurn_planeTurn 1
      right_inv := fun p => by simpa using planeTurn_planeTurn (-1) p
      continuous_toFun := continuous_planeTurn 1
      continuous_invFun := continuous_planeTurn (-1) }
  have hfix : ∀ p : ℝ × ℝ × ℝ, 120 ≤ |p.1| ∨ 239 ≤ |p.2.1| → τ (ρ p) = p := fun p hp => by
    have e : ρ p = p := planeTurn_of_far (hp.imp (fun h => le_trans (by norm_num) h)
      fun h => le_trans (by norm_num) h)
    rw [e]
    refine hτ p fun ⟨h1, h2⟩ => ?_
    rcases hp with hp | hp <;> linarith
  obtain ⟨Φ, hΦ, hΦfix⟩ := exists_slabLift g (ρ.trans τ) fun p hp => hfix p (Or.inl hp)
  refine ⟨Φ, fun q hq => hΦfix q fun i => hfix _ (hq i), fun q => ?_, fun i q hi hz => ?_⟩
  · have hout : (∀ i : Fin g, 120 < |(chart i q).1|) → Φ q = q := fun h =>
      hΦfix q fun i => hfix _ (Or.inl (h i).le)
    by_cases h : ∀ i : Fin g, 120 < |(chart i q).1|
    · rw [hout h]; simp
    · rw [not_forall] at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨-, e⟩ := hΦ i q (not_lt.1 hi)
      have e2 : 240 * Φ q 2 = (τ (ρ (chart i q))).2.2 := congrArg (fun p => p.2.2) e
      obtain ⟨h1, h2⟩ := hτz (ρ (chart i q))
      have hρ : (ρ (chart i q)).2.2 = 240 * q 2 := rfl
      rw [hρ, ← e2] at h1 h2
      simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)] at h1 h2
      exact ⟨fun h => by linarith [h1 (by linarith)], fun h => by linarith [h2 (by linarith)]⟩
  · obtain ⟨hX, e⟩ := hΦ i q hi
    have hz' : |(ρ (chart i q)).2.2| ≤ 240 := by
      show |240 * q 2| ≤ 240
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]; linarith
    obtain ⟨h1, h2⟩ := hτiff _ hz'
    obtain ⟨m1, m2⟩ := mem_tube_iff i q hi
    rw [e]
    exact ⟨by rw [← e]; exact hX, h1.trans m1, h2.trans m2⟩

end Clasp

end FiniteTypeFoundations

end
