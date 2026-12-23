/-
The picture of the two caps is a diagram.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Cap

/-!
# The picture of the two caps is a diagram

Whatever directions the legs have within their conditions, the curves and rectangles of the
picture meet only at the bases where they are attached; as the conditions are convex, the value
does not depend on the directions.

## Main results

* `DefectTQFT.FRS.IsLegCot.combine`: the conditions on a leg are convex.
* `DefectTQFT.FRS.pictureCurves_isGood`: the picture is a diagram.
* `DefectTQFT.FRS.presentedVal_pictureCurves_congr`: its value does not depend on the directions.
-/

open CategoryTheory MonoidalCategory Set Filter Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The conditions on the directions of a leg are convex. -/
theorem IsLegCot.combine {b : Bool} {q q' : ℝ → ℝ} (hq : IsLegCot b q) (hq' : IsLegCot b q')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : IsLegCot b fun t => (1 - u) * q t + u * q' t := by
  have hu' : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hle : ∀ {x y B : ℝ}, x ≤ B → y ≤ B → (1 - u) * x + u * y ≤ B := fun {x y B} hx hy => by
    linarith [mul_le_mul_of_nonneg_left hx hu', mul_le_mul_of_nonneg_left hy hu.1]
  have hge : ∀ {x y B : ℝ}, B ≤ x → B ≤ y → B ≤ (1 - u) * x + u * y := fun {x y B} hx hy => by
    linarith [mul_le_mul_of_nonneg_left hx hu', mul_le_mul_of_nonneg_left hy hu.1]
  refine ⟨(contDiff_const.mul hq.contDiff).add (contDiff_const.mul hq'.contDiff), fun t ht => ?_,
    fun t ht => hge (hq.nonneg t ht) (hq'.nonneg t ht), fun hb => ⟨?_, fun t ht => ?_⟩,
    fun hb => ⟨?_, fun t ht => ?_, fun t ht => ?_⟩, fun hb t ht => ?_⟩
  · rw [hq.vertical t ht, hq'.vertical t ht]
    ring
  · rw [(hq.upper hb).1, (hq'.upper hb).1]
    ring
  · exact hle ((hq.upper hb).2 t ht) ((hq'.upper hb).2 t ht)
  · rw [(hq.lower hb).1, (hq'.lower hb).1]
    ring
  · exact hge ((hq.lower hb).2.1 t ht) ((hq'.lower hb).2.1 t ht)
  · linarith [hge ((hq.lower hb).2.2 t ht) ((hq'.lower hb).2.2 t ht)]
  · exact hle (hq.early hb t ht) (hq'.early hb t ht)

/-- Two expressions in polar coordinates of one point agree if their angles lie within a turn. -/
theorem polar_inj {R R' φ ψ : ℝ} (hR : 0 < R) (hR' : 0 < R') (hφ : |φ - ψ| < 2 * π)
    (h₁ : R * cos φ = R' * cos ψ) (h₂ : R * sin φ = R' * sin ψ) : R = R' ∧ φ = ψ := by
  have h : R ^ 2 = R' ^ 2 := by
    linear_combination (R * cos φ + R' * cos ψ) * h₁ + (R * sin φ + R' * sin ψ) * h₂
      - R ^ 2 * sin_sq_add_cos_sq φ + R' ^ 2 * sin_sq_add_cos_sq ψ
  obtain rfl : R = R' := (sq_eq_sq₀ hR.le hR'.le).1 h
  refine ⟨rfl, sub_eq_zero.1 ?_⟩
  obtain ⟨h₁', h₂'⟩ := abs_lt.1 hφ
  rw [← cos_eq_one_iff_of_lt_of_lt h₁' h₂', cos_sub,
    mul_left_cancel₀ hR.ne' h₁, mul_left_cancel₀ hR.ne' h₂]
  linarith [sin_sq_add_cos_sq ψ]

/-- The sine and cosine of an angle given by its cotangent. -/
theorem sin_cos_cotAngle (q : ℝ) : 0 < sin (cotAngle q) ∧
    cos (cotAngle q) = q * sin (cotAngle q) ∧ sin (cotAngle q) ^ 2 * (1 + q ^ 2) = 1 := by
  refine ⟨sin_cotAngle_pos q, cos_cotAngle q, ?_⟩
  have h := sin_sq_add_cos_sq (cotAngle q)
  rw [cos_cotAngle] at h
  linear_combination h

/-- A bound on the left of a point where it is attained bounds the rate there. -/
theorem le_deriv_of_le_left {f B : ℝ → ℝ} {a β : ℝ} (hf : DifferentiableAt ℝ f a)
    (hB : HasDerivAt B β a) (he : f a = B a) (hle : ∀ᶠ t in 𝓝[<] a, f t ≤ B t) :
    β ≤ deriv f a := by
  refine sub_nonneg.1 (ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1
    (hf.hasDerivAt.sub hB)).mono_left (nhdsWithin_mono (s := Iio a) _ fun t ht => ne_of_lt ht)) ?_)
  filter_upwards [hle, self_mem_nhdsWithin] with t ht (hta : t < a)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by simp only [Pi.sub_apply]; linarith) (by linarith)

variable {r : ℝ → ℝ} {q : Bool → ℝ → ℝ} {a τ t : ℝ}

/-! ### The legs -/

/-- A point of a leg where it is steep has the first coordinate of the straight part. -/
theorem IsLineRadius.legPoint_of_cos (hr : IsLineRadius r) {q : ℝ} (hq : 0 ≤ q)
    (h : 1 / 2 ≤ cos (cotAngle q)) :
    (legPoint r q t).1 = (1 - t) * cos (cotAngle q) + t * (2 / 5) := by
  obtain ⟨h1, h2, -⟩ := sin_cos_cotAngle q
  have e := hr.straight _ (h.trans (le_abs_self _))
  rw [abs_of_nonneg (h2 ▸ mul_nonneg hq h1.le)] at e
  rw [← e]
  simp only [legPoint]
  ring

/-- Beside the segment `x = 2/5` or high. -/
theorem IsHandleRadius.legPoint_dichotomy (hr : IsHandleRadius r) {q : ℝ} (hq : 0 ≤ q)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    1 / 2 ≤ cos (cotAngle q) ∧ 2 / 5 < (legPoint r q t).1 ∨
      2 / 3 ≤ (legPoint r q t).2 ∧ (legPoint r q t).1 < 1 / 2 := by
  obtain ⟨h1, h2, -⟩ := sin_cos_cotAngle q
  have hc : 0 ≤ cos (cotAngle q) := h2 ▸ mul_nonneg hq h1.le
  rcases le_or_gt (1 / 2) (cos (cotAngle q)) with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hr.legPoint_of_cos hq h]
    nlinarith [mul_pos (sub_pos.2 ht.2) (show (0 : ℝ) < cos (cotAngle q) - 2 / 5 by linarith)]
  · obtain ⟨hR, hR1, hR0⟩ := hr.radius_pos ⟨ht.1, ht.2.le⟩ (cotAngle q)
    have hh := hr.high _ ((abs_of_nonneg hc).le.trans h.le)
    have hs : 5 / 6 ≤ sin (cotAngle q) := by nlinarith [sin_sq_add_cos_sq (cotAngle q)]
    refine Or.inr ⟨?_, ?_⟩
    · exact le_trans (by norm_num)
        (mul_le_mul (hh.trans hR) hs (by norm_num) hR0.le)
    · exact (mul_le_of_le_one_left hc hR1).trans_lt h

/-- A leg falls below the middle of the line with the depth. -/
theorem IsHandleRadius.legPoint_snd_le (hr : IsHandleRadius r) {q : ℝ} (hq : 0 ≤ q)
    (ht : t ∈ Icc (0 : ℝ) 1) : (legPoint r q t).2 ≤ 1 - t * (1 - r (π / 2)) := by
  have h := hr.height_le (φ := cotAngle q)
    ⟨by linarith [(cotAngle_mem q).1, pi_pos], by linarith [cotAngle_le hq, pi_pos]⟩
  simp only [legPoint]
  linarith [mul_le_mul_of_nonneg_left h ht.1,
    mul_le_mul_of_nonneg_left (sin_le_one (cotAngle q)) (sub_nonneg.2 ht.2)]

/-- The upper leg stays over its coupon. -/
theorem IsHandleRadius.upper_leg (hr : IsHandleRadius r) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (4 / 3))
    (ht : t ∈ Ioc (0 : ℝ) 1) :
    (legPoint r q t).1 < 4 / 5 ∧ 3 / 5 - 3 / 10 * t ≤ (legPoint r q t).2 := by
  obtain ⟨h1, h2, h3⟩ := sin_cos_cotAngle q
  have hs : 3 / 5 ≤ sin (cotAngle q) := by
    nlinarith [mul_le_mul hq.2 hq.2 hq.1 (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  have hc : cos (cotAngle q) ≤ 4 / 5 := by nlinarith [sin_sq_add_cos_sq (cotAngle q)]
  have h43 : cotAngle (4 / 3) ≤ cotAngle q := strictAnti_cotAngle.antitone hq.2
  have hz : 3 / 10 ≤ r (cotAngle q) * sin (cotAngle q) := by
    obtain ⟨k1, k2, k3⟩ := sin_cos_cotAngle (4 / 3)
    have hk : sin (cotAngle (4 / 3)) = 3 / 5 := by nlinarith
    have e := hr.straight (cotAngle (4 / 3)) (by rw [k2, hk]; norm_num)
    rw [k2, hk] at e
    norm_num at e
    refine le_trans ?_ (hr.strictMonoOn_height.monotoneOn
      ⟨by linarith [(cotAngle_mem (4 / 3)).1, pi_pos], cotAngle_le (by norm_num)⟩
      ⟨by linarith [(cotAngle_mem q).1, pi_pos], cotAngle_le hq.1⟩ h43)
    show _ ≤ r _ * sin _
    rw [hk]
    linarith
  have hR : 1 - t * (1 - r (cotAngle q)) < 1 := by
    nlinarith [mul_pos ht.1 (sub_pos.2 (hr.mem (cotAngle q)).2)]
  refine ⟨?_, ?_⟩
  · show _ * cos _ < _
    nlinarith [(hr.radius_pos ⟨ht.1.le, ht.2⟩ (cotAngle q)).2.2]
  · show _ ≤ _ * sin _
    linarith [mul_le_mul_of_nonneg_left hz ht.1.le,
      mul_le_mul_of_nonneg_left hs (sub_nonneg.2 ht.2)]

/-- The bound of the lower leg where it comes in to its coupon. -/
def lowerBound (t : ℝ) : ℝ :=
  2 / 5 * t * (3 / 4 - 5 / 3 * (1 - t)) + (1 - t) * (5 / 13)

/-- The lower leg stays beside and below its coupon. -/
theorem IsHandleRadius.lower_leg (hr : IsHandleRadius r) {q : ℝ → ℝ} (hq : IsLegCot false q)
    (ht : t ∈ Icc (0 : ℝ) (4 / 5)) :
    (legPoint r (q t) t).1 < 4 / 5 ∧
      (t ≤ 11 / 20 → (legPoint r (q t) t).1 ≤ 27 / 50 → 3 / 8 < (legPoint r (q t) t).2) ∧
      (11 / 20 ≤ t → t ≤ 2 / 3 → 27 / 50 < (legPoint r (q t) t).1) ∧
      (2 / 3 ≤ t → (legPoint r (q t) t).2 ≤ lowerBound t) := by
  have hq0 : 0 ≤ q t := hq.nonneg t ht
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨h1, h2, h3⟩ := sin_cos_cotAngle (q t)
  have hpy := legPoint_fst r (q t) t
  have hsq := sin_sq_add_cos_sq (cotAngle (q t))
  rcases hr.legPoint_dichotomy hq0 ht1 with ⟨hc, hx⟩ | ⟨hy, hx⟩
  · have hxe := hr.legPoint_of_cos (t := t) hq0 hc
    have hc1 : cos (cotAngle (q t)) < 1 := by nlinarith
    refine ⟨?_, fun ht' hx' => ?_, fun h h' => ?_, fun h => ?_⟩
    · rcases le_total t (1 / 4) with h | h
      · rw [hpy, hq.vertical t h]
        norm_num
      rcases le_total t (1 / 3) with h' | h'
      · have h2' := hq.early rfl t ⟨ht.1, h'⟩
        have hc9 : cos (cotAngle (q t)) ≤ 9 / 10 := by
          nlinarith [mul_le_mul h2' h2' hq0 (by norm_num : (0 : ℝ) ≤ 2)]
        rw [hxe]
        nlinarith [mul_le_mul_of_nonneg_left hc9 (sub_nonneg.2 ht1.2.le)]
      · rw [hxe]
        nlinarith [mul_lt_mul_of_pos_left hc1 (sub_pos.2 ht1.2)]
    · rw [hxe] at hx'
      have hc72 : cos (cotAngle (q t)) ≤ 18 / 25 := by
        by_contra hlt
        nlinarith [mul_lt_mul_of_pos_left (not_le.1 hlt) (sub_pos.2 ht1.2)]
      have hs : 69 / 100 ≤ sin (cotAngle (q t)) := by nlinarith
      have hy0 := hr.legPoint_snd_pos (q := q t) (Ico_subset_Icc_self ht1)
      have e : (legPoint r (q t) t).2 * cos (cotAngle (q t)) =
          (legPoint r (q t) t).1 * sin (cotAngle (q t)) := by
        simp only [legPoint]
        ring
      nlinarith [mul_le_mul_of_nonneg_left hc72 hy0.le,
        mul_le_mul hx.le hs (by norm_num) (by linarith)]
    · have h5 := (hq.lower rfl).2.1 t ⟨h, h'⟩
      have hc98 : 49 / 50 ≤ cos (cotAngle (q t)) := by
        nlinarith [mul_le_mul h5 h5 (by norm_num : (0 : ℝ) ≤ 5) hq0]
      rw [hxe]
      nlinarith [mul_le_mul_of_nonneg_left hc98 (sub_nonneg.2 ht1.2.le)]
    · have hk := (hq.lower rfl).2.2 t ⟨h, ht.2⟩
      set κ := 3 / 4 - 5 / 3 * (1 - t) with hκ
      have hκ0 : 0 < κ := by linarith
      have hκ1 : κ ≤ 5 / 12 := by linarith [ht.2]
      have hq12 : 12 / 5 ≤ q t := by
        nlinarith [mul_le_mul_of_nonneg_left hκ1 hq0]
      have hs : sin (cotAngle (q t)) ≤ 5 / 13 := by
        nlinarith [mul_le_mul hq12 hq12 (by norm_num : (0 : ℝ) ≤ 12 / 5) hq0]
      have e := hr.straight _ (hc.trans (le_abs_self _))
      rw [abs_of_pos (by linarith : (0 : ℝ) < cos (cotAngle (q t))), h2, ← mul_assoc] at e
      have he : r (cotAngle (q t)) * sin (cotAngle (q t)) ≤ 2 / 5 * κ := by
        have hrs : 0 ≤ r (cotAngle (q t)) * sin (cotAngle (q t)) :=
          mul_nonneg (le_trans (by norm_num) (hr.mem _).1) h1.le
        nlinarith [mul_le_mul_of_nonneg_left hk hrs]
      show _ * sin _ ≤ _
      rw [lowerBound, ← hκ]
      linarith [mul_le_mul_of_nonneg_left he ht.1,
        mul_le_mul_of_nonneg_left hs (sub_nonneg.2 ht1.2.le)]
  · refine ⟨by linarith, fun _ _ => by linarith, fun h h' => ?_, fun h => ?_⟩
    · exfalso
      nlinarith [(hq.lower rfl).2.1 t ⟨h, h'⟩]
    · exfalso
      have hk := (hq.lower rfl).2.2 t ⟨h, ht.2⟩
      nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.2] :
        3 / 4 - 5 / 3 * (1 - t) ≤ 5 / 12) hq0]

theorem lowerBound_lt {t : ℝ} (h : 2 / 3 ≤ t) (h' : t < 4 / 5) : lowerBound t < 41 / 195 := by
  rw [lowerBound]
  nlinarith [mul_pos (sub_pos.2 h') (show (0 : ℝ) < t - 1 / 2 by linarith)]

theorem hasDerivAt_lowerBound :
    HasDerivAt lowerBound (2 / 5 * (5 / 12) + 2 / 5 * (4 / 5) * (5 / 3) - 5 / 13) (4 / 5) := by
  have h := ((((hasDerivAt_id' (4 / 5 : ℝ)).const_mul (2 / 5 : ℝ)).mul
    ((((hasDerivAt_id' (4 / 5 : ℝ)).const_sub 1).const_mul (5 / 3 : ℝ)).const_sub (3 / 4)))).add
      (((hasDerivAt_id' (4 / 5 : ℝ)).const_sub 1).mul_const (5 / 13 : ℝ))
  exact h.congr_deriv (by norm_num)

/-- Where the legs end. -/
theorem IsLineRadius.legPoint_end (hr : IsLineRadius r) :
    legPoint r (12 / 5) (4 / 5) = (492 / 975, 41 / 195) ∧
      legPoint r (4 / 3) (3 / 4) = (1 / 2, 3 / 8) := by
  obtain ⟨a1, a2, a3⟩ := sin_cos_cotAngle (12 / 5)
  obtain ⟨b1, b2, b3⟩ := sin_cos_cotAngle (4 / 3)
  have a : sin (cotAngle (12 / 5)) = 5 / 13 := by nlinarith
  have b : sin (cotAngle (4 / 3)) = 3 / 5 := by nlinarith
  rw [a] at a2
  rw [b] at b2
  norm_num at a2 b2
  have ea := hr.straight (cotAngle (12 / 5)) (by rw [a2]; norm_num)
  have eb := hr.straight (cotAngle (4 / 3)) (by rw [b2]; norm_num)
  rw [a2] at ea
  rw [b2] at eb
  norm_num at ea eb
  constructor <;> refine Prod.ext ?_ ?_ <;> simp only [legPoint, a, a2, b, b2] <;> linarith

/-- The velocity of a leg is not zero. -/
theorem IsLineRadius.exists_legVelocity (hr : IsLineRadius r) {q : ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ v, HasDerivAt (fun t => legPoint r (q t) t) v t ∧ v ≠ 0 := by
  have hA' : DifferentiableAt ℝ (fun t => cotAngle (q t)) t := by
    simp only [cotAngle]
    exact (((hq.differentiable (by simp)) t).arctan).const_sub _
  set A := fun t => cotAngle (q t)
  have hA : HasDerivAt A (deriv A t) t := hA'.hasDerivAt
  have hR : HasDerivAt (fun t => 1 - t * (1 - r (A t)))
      (-(1 * (1 - r (A t)) + t * -(deriv r (A t) * deriv A t))) t :=
    ((hasDerivAt_id' t).mul (((hr.smooth.differentiable (by simp) _).hasDerivAt.comp t
      hA).const_sub 1)).const_sub 1
  refine ⟨_, (hR.mul hA.cos).prodMk (hR.mul hA.sin), fun h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hsc := sin_sq_add_cos_sq (A t)
  obtain ⟨-, -, hpos⟩ := hr.radius_pos ht (A t)
  have h0 : (1 - t * (1 - r (A t))) * deriv A t = 0 := by
    linear_combination cos (A t) * h2 - sin (A t) * h1 -
      (1 - t * (1 - r (A t))) * deriv A t * hsc
  have hA0 := (mul_eq_zero.1 h0).resolve_left hpos.ne'
  have h3 : r (A t) - 1 = 0 := by
    rw [hA0] at h1 h2
    linear_combination cos (A t) * h1 + sin (A t) * h2 - (r (A t) - 1) * hsc
  linarith [(hr.mem (A t)).2]

/-! ### The line -/

theorem arch_angles : 0 < archStart ∧ archStart < π / 2 ∧ π < archFinish ∧
    archFinish < π + π / 3 := by
  refine ⟨arctan_pos.2 (by norm_num), arctan_lt_pi_div_two _, ?_, ?_⟩
  · linarith [show π + 0 < archFinish from
      add_lt_add_right (arctan_pos.2 (by norm_num : (0 : ℝ) < 5 / 4)) π]
  · refine add_lt_add_right ?_ π
    rw [← arctan_tan (x := π / 3) (by linarith [pi_pos]) (by linarith [pi_pos]), tan_pi_div_three]
    refine arctan_strictMono ?_
    rw [lt_sqrt (by norm_num)]
    norm_num

/-- The first coordinate of the line is less than a half in absolute value. -/
theorem IsLineRadius.abs_arch_fst_lt (hr : IsLineRadius r) (φ : ℝ) :
    |(capArchPoint r φ).1| < 1 / 2 := by
  have h := hr.mem φ
  show |r φ * cos φ| < _
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) h.1)]
  rcases le_or_gt (1 / 2) |cos φ| with hc | hc
  · rw [hr.straight φ hc]
    norm_num
  · calc r φ * |cos φ| ≤ 1 * |cos φ| := mul_le_mul_of_nonneg_right h.2.le (abs_nonneg _)
      _ < 1 / 2 := by linarith

/-- The line, from a coupon over the middle down to its end. -/
theorem IsHandleRadius.arch_facts (hr : IsHandleRadius r) {φ : ℝ}
    (hφ : φ ∈ Icc archStart archFinish) :
    ((capArchPoint r φ).1 ≤ 0 ∨ 3 / 8 ≤ (capArchPoint r φ).2 ∧
        ((capArchPoint r φ).2 = 3 / 8 → φ = archStart)) ∧
      (capArchPoint r φ).2 ≤ r (π / 2) ∧ -(1 / 2) ≤ (capArchPoint r φ).2 ∧
      ((capArchPoint r φ).2 = -(1 / 2) → φ = archFinish) := by
  obtain ⟨h1, h2, h3, h4⟩ := arch_angles
  have hπ := pi_pos
  refine ⟨?_, hr.height_le ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, ?_⟩
  · rcases le_or_gt φ (π / 2) with h | h
    · have hs : (capArchPoint r archStart).2 = 3 / 8 := by rw [hr.archPoint_archStart]
      have hm := hr.strictMonoOn_height
      have ha : archStart ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, h2.le⟩
      have hb : φ ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hφ.1], h⟩
      refine Or.inr ⟨hs ▸ hm.monotoneOn ha hb hφ.1, fun e => ?_⟩
      exact hm.injOn hb ha (e.trans hs.symm)
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (le_trans (by norm_num) (hr.mem φ).1)
        (cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [hφ.2])))
  · rcases le_or_gt φ π with h | h
    · have hy : 0 ≤ (capArchPoint r φ).2 := mul_nonneg (le_trans (by norm_num) (hr.mem φ).1)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) h)
      exact ⟨by linarith, fun e => by linarith⟩
    · have he : (capArchPoint r archFinish).2 = -(1 / 2) := by rw [hr.archPoint_archFinish]
      have hm := hr.strictAntiOn_height
      have ha : archFinish ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith, by linarith⟩
      have hb : φ ∈ Icc (π / 2) (3 * π / 2) := ⟨by linarith, by linarith [hφ.2]⟩
      exact ⟨he ▸ hm.antitoneOn hb ha hφ.2, fun e => hm.injOn hb ha (e.trans he.symm)⟩

/-- Near its end the line is the segment `x = -2/5`. -/
theorem IsLineRadius.eventually_arch_fst (hr : IsLineRadius r) :
    ∀ᶠ φ in 𝓝 archFinish, (capArchPoint r φ).1 = -(2 / 5) := by
  have hπ : cos archFinish < -(1 / 2) := by
    have h : cos (π / 3) < cos (arctan (5 / 4)) := by
      refine cos_lt_cos_of_nonneg_of_le_pi (arctan_nonneg.2 (by norm_num))
        (by linarith [pi_pos]) ?_
      linarith [arch_angles.2.2.2, show archFinish = π + arctan (5 / 4) from rfl]
    rw [cos_pi_div_three] at h
    rw [archFinish, add_comm, cos_add_pi]
    linarith
  filter_upwards [continuous_cos.continuousAt.eventually (gt_mem_nhds hπ)] with φ hφ
  have e := hr.straight φ (by rw [abs_of_neg (by linarith)]; linarith)
  rw [abs_of_neg (by linarith)] at e
  show r φ * cos φ = _
  linarith

/-- The velocity of the line is not zero. -/
theorem IsLineRadius.exists_archVelocity (hr : IsLineRadius r) (φ : ℝ) :
    ∃ v, HasDerivAt (capArchPoint r) v φ ∧ v ≠ 0 := by
  have h : HasDerivAt r (deriv r φ) φ := (hr.smooth.differentiable (by simp) φ).hasDerivAt
  refine ⟨_, (h.mul (hasDerivAt_cos φ)).prodMk (h.mul (hasDerivAt_sin φ)), fun e => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj e
  have : r φ = 0 := by
    linear_combination cos φ * h2 - sin φ * h1 - r φ * sin_sq_add_cos_sq φ
  linarith [(hr.mem φ).1]

/-! ### The picture -/

theorem capGrid_false (p : ℝ × ℝ) : capGrid false p = (20 + 25 * p.1, 20 - 40 / 3 * (1 - p.2)) := by
  simp [capGrid, side, sub_eq_add_neg]

theorem capGrid_true (p : ℝ × ℝ) : capGrid true p = (20 + 25 * p.1, 20 + 40 / 3 * (1 - p.2)) := by
  simp [capGrid, side]

/-- The depths along a leg. -/
theorem legDepth_mem (b : Bool) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legDepth b τ s ∈ Icc τ (legEnd b) ∧ legDepth b τ s < 1 ∧ 0 < legEnd b - τ ∧
      (legDepth b τ s = τ → s = 0) ∧ (legDepth b τ s = legEnd b → s = 1) := by
  have hd : 0 < legEnd b - τ := by cases b <;> simp [legEnd] <;> linarith [hτ.2]
  have he : legEnd b < 1 := by cases b <;> norm_num [legEnd]
  have h1 := mul_le_mul_of_nonneg_left hs.2 hd.le
  have h0 := mul_nonneg hd.le hs.1
  simp only [legDepth]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, hd, fun h => ?_, fun h => ?_⟩
  · exact (mul_eq_zero.1 (by linarith : (legEnd b - τ) * s = 0)).resolve_left hd.ne'
  · exact mul_left_cancel₀ hd.ne' (by linarith : (legEnd b - τ) * s = (legEnd b - τ) * 1)

/-- The half height of the middle coupon. -/
theorem IsLineRadius.handleHalf_mem (hr : IsLineRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    0 < handleHalf r τ ∧ handleHalf r τ ≤ 1 ∧ handleHalf r τ < 40 / 3 * (1 - r (π / 2)) := by
  obtain ⟨h1, h2⟩ := hr.mem (π / 2)
  have h3 := mul_pos hτ.1 (sub_pos.2 h2)
  refine ⟨by rw [handleHalf]; linarith, ?_, ?_⟩ <;> rw [handleHalf]
  · linarith [mul_le_mul hτ.2 (by linarith : 1 - r (π / 2) ≤ 3 / 5) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  · linarith [mul_lt_mul_of_pos_right (show τ < 1 by linarith [hτ.2]) (sub_pos.2 h2)]

/-- Each ribbon in the picture, in units of a fortieth. -/
theorem picture_bounds (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((picturePoint r q τ 0 s).1 = 30 ∧
      (picturePoint r q τ 0 s).2 ∈ Icc 0 (20 - 40 / 3 * (1 - 41 / 195)) ∧
      ((picturePoint r q τ 0 s).2 = 0 → s = 0) ∧
      ((picturePoint r q τ 0 s).2 = 20 - 40 / 3 * (1 - 41 / 195) → s = 1)) ∧
    ((picturePoint r q τ 1 s).1 ∈ Ico (20 : ℝ) 40 ∧
      (picturePoint r q τ 1 s).2 ∈ Ioc (20 / 3) (20 - handleHalf r τ) ∧
      ((picturePoint r q τ 1 s).2 = 20 - handleHalf r τ → s = 0) ∧
      ((picturePoint r q τ 1 s).1 ≠ 30 ∨
        20 - 40 / 3 * (1 - 41 / 195) < (picturePoint r q τ 1 s).2) ∧
      ((picturePoint r q τ 1 s).1 ≤ 67 / 2 → (picturePoint r q τ 1 s).2 ≤ 35 / 3 →
        20 - 40 / 3 * (1 - 41 / 195) ≤ (picturePoint r q τ 1 s).2 → s = 1)) ∧
    ((picturePoint r q τ 2 s).1 ∈ Ioo (15 / 2 : ℝ) (65 / 2) ∧
      (picturePoint r q τ 2 s).2 ∈ Icc 0 (20 - 40 / 3 * (1 - r (π / 2))) ∧
      ((picturePoint r q τ 2 s).2 = 0 → s = 1) ∧
      ((picturePoint r q τ 2 s).1 ≤ 20 ∨ 35 / 3 ≤ (picturePoint r q τ 2 s).2 ∧
        ((picturePoint r q τ 2 s).2 = 35 / 3 → s = 0))) ∧
    ((picturePoint r q τ 3 s).1 ∈ Ico (20 : ℝ) 40 ∧
      (picturePoint r q τ 3 s).2 ∈ Icc (20 + handleHalf r τ) (85 / 3) ∧
      ((picturePoint r q τ 3 s).2 = 20 + handleHalf r τ → s = 0) ∧
      ((picturePoint r q τ 3 s).2 = 85 / 3 → s = 1)) ∧
    ((picturePoint r q τ 4 s).1 ∈ Ioo (15 / 2 : ℝ) (65 / 2) ∧
      (picturePoint r q τ 4 s).2 ∈ Icc (20 + 40 / 3 * (1 - r (π / 2))) 40 ∧
      ((picturePoint r q τ 4 s).2 = 40 → s = 0) ∧
      ((picturePoint r q τ 4 s).1 ≤ 20 ∨ (picturePoint r q τ 4 s).2 ≤ 85 / 3 ∧
        ((picturePoint r q τ 4 s).2 = 85 / 3 → s = 1))) ∧
    ((picturePoint r q τ 5 s).1 = 30 ∧ (picturePoint r q τ 5 s).2 ∈ Icc (94 / 3 : ℝ) 40 ∧
      ((picturePoint r q τ 5 s).2 = 94 / 3 → s = 0) ∧
      ((picturePoint r q τ 5 s).2 = 40 → s = 1)) := by
  have hH : handleHalf r τ = 40 / 3 * (τ * (1 - r (π / 2))) := rfl
  have hr1 := (hr.mem (π / 2)).2
  -- a leg near the pole
  have hpole : ∀ b, ∀ t ∈ Icc τ (legEnd b), 0 ≤ (legPoint r (q b t) t).1 ∧
      0 < (legPoint r (q b t) t).2 ∧
      τ * (1 - r (π / 2)) ≤ 1 - (legPoint r (q b t) t).2 ∧
      (1 - (legPoint r (q b t) t).2 = τ * (1 - r (π / 2)) → t = τ) := fun b t ht => by
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      ⟨hτ.1.le.trans ht.1, ht.2.trans (by cases b <;> norm_num [legEnd])⟩
    have hq0 := (hq b).nonneg t ⟨ht'.1, ht.2⟩
    have hy := hr.legPoint_snd_pos (q := q b t) ht'
    have hle := hr.legPoint_snd_le hq0 ht'
    have hm := mul_le_mul_of_nonneg_right ht.1 (sub_nonneg.2 hr1.le)
    exact ⟨legPoint_fst r (q b t) t ▸ mul_nonneg hq0 hy.le, hy, by linarith,
      fun h => le_antisymm ((mul_le_mul_iff_of_pos_right (sub_pos.2 hr1)).1 (by linarith)) ht.1⟩
  -- a point of the line
  have harch : ∀ σ ∈ Icc (0 : ℝ) 1, archStart + (archFinish - archStart) * σ ∈
      Icc archStart archFinish := fun σ hσ => by
    have h : 0 ≤ archFinish - archStart := by linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
    exact ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hne : archFinish - archStart ≠ 0 := by
    linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  refine ⟨⟨rfl, ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_,
    ⟨rfl, ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩⟩
  all_goals try simp only [picturePoint] at *
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · linarith
  · linarith
  · obtain ⟨hd, -, -, hd0, hd1⟩ := legDepth_mem false hτ hs
    set t := legDepth false τ s
    obtain ⟨hx, hy, hp, hp0⟩ := hpole false t hd
    have hde : t ≤ 4 / 5 := hd.2
    obtain ⟨l1, l2, l3, l4⟩ := hr.lower_leg (hq false) (t := t) ⟨hτ.1.le.trans hd.1, hde⟩
    simp only [capGrid_false]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      fun h => hd0 (hp0 (by linarith)), ?_, fun h1 h2 h3 => ?_⟩
    · rcases hr.legPoint_dichotomy ((hq false).nonneg t ⟨hτ.1.le.trans hd.1, hde⟩)
          ⟨hτ.1.le.trans hd.1, by linarith⟩ with h | h
      · exact Or.inl (by linarith [h.2])
      · exact Or.inr (by linarith [h.1])
    · rcases le_or_gt t (11 / 20) with h | h
      · linarith [l2 h (by linarith)]
      rcases le_or_gt t (2 / 3) with h' | h'
      · linarith [l3 h.le h']
      rcases hde.eq_or_lt with h'' | h''
      · exact hd1 h''
      · linarith [l4 h'.le, lowerBound_lt h'.le h'']
  · obtain ⟨l1, l2, l3, l4⟩ := hr.arch_facts (harch s hs)
    have l5 := abs_lt.1 (hr.abs_arch_fst_lt (archStart + (archFinish - archStart) * s))
    simp only [capGrid_false]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
      l1.imp (fun h => by linarith) fun h => ⟨by linarith, fun e => ?_⟩⟩
    · exact mul_left_cancel₀ hne (by linarith [l4 (by linarith)] :
        (archFinish - archStart) * s = (archFinish - archStart) * 1)
    · exact (mul_eq_zero.1 (by linarith [h.2 (by linarith)] :
        (archFinish - archStart) * s = 0)).resolve_left hne
  · obtain ⟨hd, hlt, -, hd0, hd1⟩ := legDepth_mem true hτ hs
    set t := legDepth true τ s
    obtain ⟨hx, hy, hp, hp0⟩ := hpole true t hd
    have hde : t ≤ 3 / 4 := hd.2
    obtain ⟨l1, l2⟩ := hr.upper_leg (t := t) ⟨(hq true).nonneg t ⟨hτ.1.le.trans hd.1, hd.2⟩,
      ((hq true).upper rfl).2 t ⟨hτ.1.le.trans hd.1, hde⟩⟩ ⟨hτ.1.trans_le hd.1, hlt.le⟩
    simp only [capGrid_true]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      fun h => hd0 (hp0 (by linarith)),
      fun h => hd1 (le_antisymm hd.2 (show 3 / 4 ≤ t by linarith))⟩
  · have e : archFinish + (archStart - archFinish) * s =
        archStart + (archFinish - archStart) * (1 - s) := by ring
    rw [e]
    obtain ⟨l1, l2, l3, l4⟩ :=
      hr.arch_facts (harch (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have l5 := abs_lt.1 (hr.abs_arch_fst_lt (archStart + (archFinish - archStart) * (1 - s)))
    simp only [capGrid_true]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun h => ?_,
      l1.imp (fun h => by linarith) fun h => ⟨by linarith, fun e => ?_⟩⟩
    · exact (mul_eq_zero.1 (by linarith [l4 (by linarith)] :
        (archFinish - archStart) * s = 0)).resolve_left hne
    · exact mul_left_cancel₀ hne (by linarith [h.2 (by linarith)] :
        (archFinish - archStart) * s = (archFinish - archStart) * 1)
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · linarith
  · linarith

theorem picture_injOn (hr : IsHandleRadius r) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (i : Fin 6)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : picturePoint r q τ i s = picturePoint r q τ i s') : s = s' := by
  have hπ := pi_pos
  obtain ⟨a1, a2, a3, a4⟩ := arch_angles
  have hd : archFinish - archStart ≠ 0 := by linarith
  have hleg : ∀ b, capGrid b (legPoint r (q b (legDepth b τ s)) (legDepth b τ s)) =
      capGrid b (legPoint r (q b (legDepth b τ s')) (legDepth b τ s')) → s = s' := by
    intro b h
    obtain ⟨hm, hlt, hde, -, -⟩ := legDepth_mem b hτ hs
    obtain ⟨hm', hlt', -, -, -⟩ := legDepth_mem b hτ hs'
    have hp := (hr.radius_pos ⟨hτ.1.le.trans hm.1, hlt.le⟩ (cotAngle (q b (legDepth b τ s)))).2.2
    have hp' := (hr.radius_pos ⟨hτ.1.le.trans hm'.1, hlt'.le⟩
      (cotAngle (q b (legDepth b τ s')))).2.2
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain ⟨eR, eA⟩ := polar_inj (φ := cotAngle (q b (legDepth b τ s)))
      (ψ := cotAngle (q b (legDepth b τ s'))) hp hp' (abs_lt.2 ⟨by
        linarith [(cotAngle_mem (q b (legDepth b τ s))).1,
          (cotAngle_mem (q b (legDepth b τ s'))).2],
      by linarith [(cotAngle_mem (q b (legDepth b τ s))).2,
        (cotAngle_mem (q b (legDepth b τ s'))).1]⟩)
      (by simpa [legPoint] using e1) (by cases b <;> simpa [legPoint, side] using e2)
    rw [eA] at eR
    have et : legDepth b τ s = legDepth b τ s' := mul_right_cancel₀
      (sub_pos.2 (hr.mem (cotAngle (q b (legDepth b τ s')))).2).ne' (by linarith)
    exact mul_left_cancel₀ hde.ne' (add_left_cancel et)
  have hlin : ∀ σ σ' : ℝ, σ ∈ Icc (0 : ℝ) 1 → σ' ∈ Icc (0 : ℝ) 1 → ∀ b,
      capGrid b (capArchPoint r (archStart + (archFinish - archStart) * σ)) =
        capGrid b (capArchPoint r (archStart + (archFinish - archStart) * σ')) → σ = σ' := by
    intro σ σ' hσ hσ' b h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    have hb := mul_le_mul_of_nonneg_left hσ.2 (by linarith : 0 ≤ archFinish - archStart)
    have hb' := mul_le_mul_of_nonneg_left hσ'.2 (by linarith : 0 ≤ archFinish - archStart)
    have hc := mul_nonneg (by linarith : 0 ≤ archFinish - archStart) hσ.1
    have hc' := mul_nonneg (by linarith : 0 ≤ archFinish - archStart) hσ'.1
    obtain ⟨-, eA⟩ := polar_inj (φ := archStart + (archFinish - archStart) * σ)
      (ψ := archStart + (archFinish - archStart) * σ')
      (R := r (archStart + (archFinish - archStart) * σ))
      (R' := r (archStart + (archFinish - archStart) * σ'))
      (lt_of_lt_of_le (by norm_num) (hr.mem _).1) (lt_of_lt_of_le (by norm_num) (hr.mem _).1)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
      (by simpa [capArchPoint] using e1) (by cases b <;> simpa [capArchPoint, side] using e2)
    exact mul_left_cancel₀ hd (add_left_cancel eA)
  fin_cases i <;> simp only [picturePoint] at h
  · exact mul_right_cancel₀ (by norm_num) (Prod.mk.inj h).2
  · exact hleg false h
  · exact hlin s s' hs hs' false h
  · exact hleg true h
  · refine neg_injective (add_left_cancel (a := (1 : ℝ)) (hlin (1 + -s) (1 + -s')
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ true ?_))
    convert h using 3 <;> ring
  · linarith [(Prod.mk.inj h).2]

/-- A leg meets the line of its cap nowhere. -/
theorem legPoint_ne_arch (hr : IsHandleRadius r) {q φ : ℝ} (hq : 0 ≤ q) (ht : t ∈ Ico (0 : ℝ) 1)
    (hφ : φ ∈ Icc archStart archFinish) : legPoint r q t ≠ capArchPoint r φ := fun h => by
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  obtain ⟨a1, a2, a3, a4⟩ := arch_angles
  obtain ⟨eR, rfl⟩ := polar_inj (hr.radius_pos (Ico_subset_Icc_self ht) _).2.2
    (lt_of_lt_of_le (by norm_num) (hr.mem φ).1)
    (abs_lt.2 ⟨by linarith [(cotAngle_mem q).1, hφ.2, pi_pos],
      by linarith [cotAngle_le hq, hφ.1, pi_pos]⟩) e1 e2
  nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 (hr.mem (cotAngle q)).2)]

theorem hasDerivAt_capGrid (b : Bool) {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ}
    (h : HasDerivAt p v s) :
    HasDerivAt (fun s => (capGrid b (p s)).1) (25 * v.1) s ∧
      HasDerivAt (fun s => (capGrid b (p s)).2) (side b * (40 / 3 * -v.2)) s := by
  have h1 : HasDerivAt (fun s => (p s).1) v.1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  have h2 : HasDerivAt (fun s => (p s).2) v.2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  exact ⟨(h1.const_mul 25).const_add 20,
    (((h2.const_sub 1).const_mul (40 / 3)).const_mul (side b)).const_add 20⟩

theorem IsLegCot.contDiff_legPoint {b : Bool} {q : ℝ → ℝ} (hq : IsLegCot b q)
    (hr : IsLineRadius r) : ContDiff ℝ ∞ fun t => legPoint r (q t) t := by
  have h1 := hr.smooth
  have h2 := hq.contDiff
  have h3 : ContDiff ℝ ∞ fun t => cotAngle (q t) := contDiff_const.sub h2.arctan
  simp only [legPoint]
  fun_prop

/-- The velocity along a leg of the picture. -/
theorem hasDerivAt_picture_leg {b : Bool} (hr : IsLineRadius r) (hq : IsLegCot b (q b)) (s : ℝ) :
    HasDerivAt (fun s => legPoint r (q b (legDepth b τ s)) (legDepth b τ s))
      ((legEnd b - τ) • deriv (fun t => legPoint r (q b t) t) (legDepth b τ s)) s := by
  have hl : HasDerivAt (legDepth b τ) (legEnd b - τ) s :=
    ((((hasDerivAt_id' s).const_mul (legEnd b - τ))).const_add τ).congr_deriv (mul_one _)
  exact (((hq.contDiff_legPoint hr).differentiable (by simp)) _).hasDerivAt.scomp s hl

theorem contDiff_picturePoint (hr : IsLineRadius r) (hq : ∀ b, IsLegCot b (q b)) (i : Fin 6) :
    ContDiff ℝ ∞ (picturePoint r q τ i) := by
  have h1 := hr.smooth
  have hl : ∀ b, ContDiff ℝ ∞ (legDepth b τ) := fun b => by unfold legDepth; fun_prop
  have hg : ∀ b, ContDiff ℝ ∞ (capGrid b) := fun b => by unfold capGrid; fun_prop
  have ha : ContDiff ℝ ∞ (capArchPoint r) := by unfold capArchPoint; fun_prop
  fin_cases i <;> simp only [picturePoint]
  · fun_prop
  · exact (hg false).comp (((hq false).contDiff_legPoint hr).comp (hl false))
  · exact (hg false).comp (ha.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  · exact (hg true).comp (((hq true).contDiff_legPoint hr).comp (hl true))
  · exact (hg true).comp (ha.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  · fun_prop

/-- The curves of the picture are regular. -/
theorem picture_regular (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (i : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : deriv (fun s => (picturePoint r q τ i s).2) s = 0) :
    deriv (fun s => (picturePoint r q τ i s).1) s ≠ 0 := by
  have hside : ∀ b, side b ≠ 0 := fun b => by cases b <;> simp [side]
  have key : ∀ b {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ}, HasDerivAt p v s → v ≠ 0 →
      deriv (fun s => (capGrid b (p s)).2) s = 0 →
        deriv (fun s => (capGrid b (p s)).1) s ≠ 0 := by
    intro b p v hp hv h2 h1
    obtain ⟨d1, d2⟩ := hasDerivAt_capGrid b hp
    rw [d1.deriv] at h1
    rw [d2.deriv] at h2
    exact hv (Prod.ext (by simpa using h1) (by simpa [hside b] using h2))
  have hleg : ∀ b, (legEnd b - τ) • deriv (fun t => legPoint r (q b t) t) (legDepth b τ s) ≠ 0 := by
    intro b
    obtain ⟨hm, hlt, hd, -, -⟩ := legDepth_mem b hτ hs
    obtain ⟨v, hv, hne⟩ := hr.exists_legVelocity (hq b).contDiff
      (t := legDepth b τ s) ⟨hτ.1.le.trans hm.1, hlt.le⟩
    exact smul_ne_zero hd.ne' (hv.deriv ▸ hne)
  have harch : ∀ α δ : ℝ, δ ≠ 0 → ∃ v,
      HasDerivAt (fun s => capArchPoint r (α + δ * s)) v s ∧ v ≠ 0 := fun α δ hδ => by
    obtain ⟨v, hv, hne⟩ := hr.exists_archVelocity (α + δ * s)
    refine ⟨δ • v, ?_, smul_ne_zero hδ hne⟩
    exact hv.scomp s ((((hasDerivAt_id' s).const_mul δ).const_add α).congr_deriv (mul_one δ))
  have hd : archFinish - archStart ≠ 0 ∧ archStart - archFinish ≠ 0 := by
    constructor <;> linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  have hz : ∀ {f : ℝ → ℝ} {c : ℝ}, HasDerivAt f c s → c ≠ 0 → deriv f s = 0 → False :=
    fun hf hc h0 => hc (hf.deriv ▸ h0)
  fin_cases i <;> simp only [picturePoint] at h ⊢
  · exact (hz ((hasDerivAt_id' s).mul_const _) (by norm_num) h).elim
  · exact key false (hasDerivAt_picture_leg hr.toIsLineRadius (hq false) s) (hleg false) h
  · obtain ⟨v, hv, hne⟩ := harch _ _ hd.1
    exact key false hv hne h
  · exact key true (hasDerivAt_picture_leg hr.toIsLineRadius (hq true) s) (hleg true) h
  · obtain ⟨v, hv, hne⟩ := harch _ _ hd.2
    exact key true hv hne h
  · exact (hz ((((hasDerivAt_id' s).const_sub 1).const_mul _).add ((hasDerivAt_id' s).const_mul _))
      (by norm_num) h).elim

/-- The points at the ends of the ribbons. -/
theorem picture_ends (hr : IsLineRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    picturePoint r q τ 0 1 = (30, 20 - 40 / 3 * (1 - 41 / 195)) ∧
      picturePoint r q τ 1 1 = (20 + 25 * (492 / 975), 20 - 40 / 3 * (1 - 41 / 195)) ∧
      picturePoint r q τ 1 0 = (20, 20 - handleHalf r τ) ∧
      picturePoint r q τ 2 0 = (30, 35 / 3) ∧ picturePoint r q τ 2 1 = (10, 0) ∧
      picturePoint r q τ 3 0 = (20, 20 + handleHalf r τ) ∧
      picturePoint r q τ 3 1 = (65 / 2, 85 / 3) ∧
      picturePoint r q τ 4 0 = (10, 40) ∧ picturePoint r q τ 4 1 = (30, 85 / 3) ∧
      picturePoint r q τ 5 0 = (30, 94 / 3) := by
  obtain ⟨e1, e2⟩ := hr.legPoint_end
  have hv : ∀ b, q b τ = 0 := fun b => (hq b).vertical τ (by linarith [hτ.2])
  simp only [picturePoint, legDepth, mul_zero, add_zero, mul_one, add_sub_cancel, capGrid_false,
    capGrid_true, handleHalf, hv, legPoint_zero, legEnd, if_true, Bool.false_eq_true, if_false,
    ((hq false).lower rfl).1, ((hq true).upper rfl).1, e1, e2, hr.archPoint_archStart,
    hr.archPoint_archFinish, Prod.mk.injEq]
  norm_num

/-- The curves of the picture meet nowhere. -/
theorem picture_injective (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (i j : Fin 6) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : picturePoint r q τ i s = picturePoint r q τ j s') :
    i = j ∧ s = s' := by
  suffices hij : i = j by
    subst hij
    exact ⟨rfl, picture_injOn hr hτ i hs hs' h⟩
  obtain ⟨A0, A1, A2, A3, A4, A5⟩ := picture_bounds hr hq hτ hs
  obtain ⟨B0, B1, B2, B3, B4, B5⟩ := picture_bounds hr hq hτ hs'
  obtain ⟨hH, hH', hH''⟩ := hr.handleHalf_mem hτ
  -- a leg and the line of its cap
  have hne : ∀ b, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Icc archStart archFinish,
      capGrid b (legPoint r (q b (legDepth b τ σ)) (legDepth b τ σ)) ≠
        capGrid b (capArchPoint r φ) := by
    intro b σ hσ φ hφ e
    obtain ⟨hm, hlt, -, -, -⟩ := legDepth_mem b hτ hσ
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine legPoint_ne_arch hr ((hq b).nonneg _ ⟨hτ.1.le.trans hm.1, hm.2⟩)
      ⟨hτ.1.le.trans hm.1, hlt⟩ hφ (Prod.ext (by simpa using e1) ?_)
    cases b <;> simpa [side] using e2
  have hφ : ∀ σ ∈ Icc (0 : ℝ) 1, archStart + (archFinish - archStart) * σ ∈
      Icc archStart archFinish ∧
      archFinish + (archStart - archFinish) * σ ∈ Icc archStart archFinish := fun σ hσ => by
    have h : 0 ≤ archFinish - archStart := by linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
    exact ⟨⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩, by nlinarith [hσ.2], by nlinarith [hσ.1]⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [mem_Icc, mem_Ico, mem_Ioc, mem_Ioo] at *
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h h1 h2 ⊢
  all_goals first
    | rfl
    | (exfalso; exact hne false s hs _ (hφ s' hs').1 h)
    | (exfalso; exact hne false s' hs' _ (hφ s hs).1 h.symm)
    | (exfalso; exact hne true s hs _ (hφ s' hs').2 h)
    | (exfalso; exact hne true s' hs' _ (hφ s hs).2 h.symm)
    | (exfalso; grind)

theorem picture_avoids (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) (i : Fin 6) (c : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hu : (picturePoint r q τ i s).1 ∈
      Icc (pictureBox r a τ c).left ((pictureBox r a τ c).left + (pictureBox r a τ c).width))
    (hw : (picturePoint r q τ i s).2 ∈
      Icc (pictureBox r a τ c).bottom ((pictureBox r a τ c).bottom + (pictureBox r a τ c).height)) :
    ∃ e top, (i, e) ∈ handleLegs c top ∧ s = level e ∧
      (picturePoint r q τ i s).2 = (pictureBox r a τ c).base top := by
  obtain ⟨A0, A1, A2, A3, A4, A5⟩ := picture_bounds hr hq hτ hs
  obtain ⟨hH, hH', hH''⟩ := hr.handleHalf_mem hτ
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10⟩ := picture_ends hr.toIsLineRadius hq hτ
  simp only [Prod.ext_iff] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10
  simp only [mem_Icc, mem_Ico, mem_Ioc, mem_Ioo, GridBox.base] at *
  fin_cases i <;> fin_cases c <;>
    simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, pictureBox] at hu hw ⊢
  all_goals first
    | grind
    | (refine ⟨true, false, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)
    | (refine ⟨false, true, by decide, ?_, ?_⟩ <;> simp only [level, if_true, if_false,
        Bool.false_eq_true] <;> grind)
    | (refine ⟨false, false, by decide, ?_, ?_⟩ <;> simp only [level, if_false,
        Bool.false_eq_true] <;> grind)

/-- The directions in which the ribbons leave the coupons. -/
theorem picture_end_rates (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    0 < deriv (fun s => (picturePoint r q τ 0 s).2) 1 ∧
      0 < deriv (fun s => (picturePoint r q τ 1 s).2) 1 ∧
      deriv (fun s => (picturePoint r q τ 1 s).2) 0 < 0 ∧
      0 < deriv (fun s => (picturePoint r q τ 2 s).2) 0 ∧
      0 < deriv (fun s => (picturePoint r q τ 3 s).2) 0 ∧
      0 < deriv (fun s => (picturePoint r q τ 3 s).2) 1 ∧
      0 < deriv (fun s => (picturePoint r q τ 4 s).2) 1 ∧
      0 < deriv (fun s => (picturePoint r q τ 5 s).2) 0 := by
  set ℓ : Bool → ℝ → ℝ := fun b t => (legPoint r (q b t) t).2 with hℓ
  have hd : ∀ b t, DifferentiableAt ℝ (fun t => legPoint r (q b t) t) t := fun b t =>
    ((hq b).contDiff_legPoint hr.toIsLineRadius).differentiable (by simp) t
  have hv : ∀ b t, (deriv (fun t => legPoint r (q b t) t) t).2 = deriv (ℓ b) t := fun b t =>
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd b t).hasDerivAt).deriv).symm
  have hleg : ∀ b s, deriv (fun s => (capGrid b (legPoint r (q b (legDepth b τ s))
      (legDepth b τ s))).2) s =
        side b * (40 / 3 * -((legEnd b - τ) * deriv (ℓ b) (legDepth b τ s))) := fun b s => by
    rw [((hasDerivAt_capGrid b (hasDerivAt_picture_leg hr.toIsLineRadius (hq b) s)).2).deriv,
      Prod.smul_snd, smul_eq_mul, hv]
  -- near the pole
  have htop : ∀ b, deriv (ℓ b) τ = -(1 - r (π / 2)) := fun b => by
    have h : ℓ b =ᶠ[𝓝 τ] fun t => 1 - t * (1 - r (π / 2)) := by
      filter_upwards [gt_mem_nhds (show τ < 1 / 4 by linarith [hτ.2])] with t ht
      simp [hℓ, (hq b).vertical t ht.le, legPoint_zero]
    rw [h.deriv_eq, (((hasDerivAt_id' τ).mul_const _).const_sub 1).deriv]
    simp
  have hlow : 0 < deriv (ℓ false) (4 / 5) := by
    refine lt_of_lt_of_le (by norm_num) (le_deriv_of_le_left ((hd false _).snd)
      hasDerivAt_lowerBound ?_ ?_)
    · show (legPoint r (q false (4 / 5)) (4 / 5)).2 = _
      rw [((hq false).lower rfl).1, hr.legPoint_end.1]
      norm_num [lowerBound]
    · filter_upwards [Ioo_mem_nhdsLT (show (2 / 3 : ℝ) < 4 / 5 by norm_num)] with t ht
      exact ((hr.lower_leg (hq false) ⟨by linarith [ht.1], ht.2.le⟩).2.2.2 ht.1.le)
  have hup : deriv (ℓ true) (3 / 4) < 0 := by
    have h := le_deriv_of_le_left (f := fun t => -ℓ true t) (B := fun t => 3 / 10 * t - 3 / 5)
      ((hd true _).snd.neg)
      (((hasDerivAt_id' (3 / 4 : ℝ)).const_mul (3 / 10 : ℝ)).sub_const _) ?_ ?_
    · rw [deriv.fun_neg] at h
      linarith
    · show -(legPoint r (q true (3 / 4)) (3 / 4)).2 = _
      rw [((hq true).upper rfl).1, hr.legPoint_end.2]
      norm_num
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 3 / 4 by norm_num)] with t ht
      have := (hr.upper_leg (t := t) ⟨(hq true).nonneg t ⟨ht.1.le, ht.2.le⟩,
        ((hq true).upper rfl).2 t ⟨ht.1.le, ht.2.le⟩⟩ ⟨ht.1, by linarith [ht.2]⟩).2
      show -(legPoint r (q true t) t).2 ≤ _
      linarith
  -- the line where it enters the coupons
  have harch : ∀ b (α δ s : ℝ), α + δ * s = archStart →
      deriv (fun s => (capGrid b (capArchPoint r (α + δ * s))).2) s =
        side b * (40 / 3 * -(δ * deriv (fun φ => r φ * sin φ) archStart)) := fun b α δ s e => by
    have ha : DifferentiableAt ℝ (capArchPoint r) (α + δ * s) :=
      (hr.exists_archVelocity _).choose_spec.1.differentiableAt
    have hs : HasDerivAt (fun s => capArchPoint r (α + δ * s))
        (δ • deriv (capArchPoint r) (α + δ * s)) s :=
      HasDerivAt.scomp (h := fun s => α + δ * s) s ha.hasDerivAt
        ((((hasDerivAt_id' s).const_mul δ).const_add α).congr_deriv (mul_one δ))
    have hy : deriv (fun φ => r φ * sin φ) (α + δ * s) =
        (deriv (capArchPoint r) (α + δ * s)).2 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ ha.hasDerivAt).deriv
    rw [((hasDerivAt_capGrid b hs).2).deriv, Prod.smul_snd, smul_eq_mul, ← hy, e]
  have hrise := hr.rise archStart (cos_arctan_pos _)
  have hF : 0 < archFinish - archStart := by linarith [arch_angles.2.1, arch_angles.2.2.1, pi_pos]
  have hpos := sub_pos.2 (hr.mem (π / 2)).2
  simp only [picturePoint, hleg]
  rw [harch false archStart (archFinish - archStart) 0 (by ring),
    harch true archFinish (archStart - archFinish) 1 (by ring),
    ((hasDerivAt_id' (1 : ℝ)).mul_const _).deriv,
    ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).const_mul _).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul _)).deriv]
  simp only [side, legDepth, legEnd, if_true, Bool.false_eq_true, if_false, mul_zero, add_zero,
    mul_one, add_sub_cancel, htop]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · nlinarith [mul_pos (show (0 : ℝ) < 4 / 5 - τ by linarith [hτ.2]) hlow]
  · nlinarith [mul_pos (show (0 : ℝ) < 4 / 5 - τ by linarith [hτ.2]) hpos]
  · nlinarith [mul_pos hF hrise]
  · nlinarith [mul_pos (show (0 : ℝ) < 3 / 4 - τ by linarith [hτ.2]) hpos]
  · nlinarith [mul_pos (show (0 : ℝ) < 3 / 4 - τ by linarith [hτ.2]) (neg_pos.2 hup)]
  · nlinarith [mul_pos hF hrise]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N U U' : C} (f' : N ⊗ U' ⟶ M) (h : (U'ᘁ : C) ⟶ U) (f : M ⊗ U ⟶ N)

/-- **The picture is a diagram.** -/
theorem pictureCurves_isGood (hr : IsHandleRadius r) (hq : ∀ b, IsLegCot b (q b))
    (ha : a ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8)) :
    (pictureCurves r q a τ).IsGood (handleColouring f' h f) (stripEnds M N) (stripEnds M N) := by
  have hsm := contDiff_picturePoint (τ := τ) hr.toIsLineRadius hq
  obtain ⟨hH, hH', hH''⟩ := hr.handleHalf_mem hτ
  obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8, E9, E10⟩ := picture_ends hr.toIsLineRadius hq hτ
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := picture_end_rates hr hq hτ
  have hx : ∀ σ : ℝ, (picturePoint r q τ 0 σ).1 = 30 ∧ (picturePoint r q τ 5 σ).1 = 30 :=
    fun σ => by simp [picturePoint]
  have h00 : (picturePoint r q τ 0 0).2 = 0 := by simp [picturePoint]
  have h51 : (picturePoint r q τ 5 1).2 = 40 := by simp [picturePoint]
  refine isGood_gridCurves (fun _ => rfl) (fun i => (hsm i).fst) (fun i => (hsm i).snd)
    (fun i s hs => picture_regular hr hq hτ i hs)
    (fun i j s hs s' hs' e e' => picture_injective hr hq hτ i j hs hs' (Prod.ext e e'))
    ?_ ?_ (fun i c s hs => picture_avoids hr hq hτ i c hs) ?_ ?_ (fun b hb => ?_) ?_
  · show ∀ c : Fin 3, _
    intro c
    obtain ⟨a0, a1⟩ := ha
    fin_cases c <;> simp only [pictureBox] <;> norm_num
    all_goals and_intros <;> linarith
  · show ∀ c c' : Fin 3, _
    intro c c' hne
    fin_cases c <;> fin_cases c' <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, pictureBox] at hne ⊢ <;>
      first
        | exact absurd rfl hne
        | (left; norm_num; done)
        | (right; norm_num; done)
        | (left; norm_num; linarith)
        | (right; norm_num; linarith)
  · show ∀ (c : Fin 3) (top : Bool), _
    intro c top
    obtain ⟨a0, a1⟩ := ha
    simp only [Prod.ext_iff] at E1 E2 E3 E4 E5 E6 E7 E8 E9 E10
    fin_cases c <;> cases top
    · refine ⟨[30, 20 + 25 * (492 / 975)], List.Pairwise.sortedLT (by norm_num),
        by norm_num [pictureBox], .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        simp [pictureBox, GridBox.base, level, outward, E1, E2, R1, R2]
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [pictureBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [pictureBox, GridBox.base, level, outward, E4, R4]
      all_goals norm_num
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), ?_, .cons ⟨?_, ?_, ?_⟩ .nil⟩
      · simp [pictureBox]; constructor <;> linarith
      all_goals simp [pictureBox, GridBox.base, level, outward, E3, R3]
    · refine ⟨[20], List.Pairwise.sortedLT (by simp), ?_, .cons ⟨?_, ?_, ?_⟩ .nil⟩
      · simp [pictureBox]; constructor <;> linarith
      all_goals simp [pictureBox, GridBox.base, level, outward, E6, R5]
      all_goals ring
    · refine ⟨[30, 65 / 2], List.Pairwise.sortedLT (by norm_num), by norm_num [pictureBox],
        .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        simp [pictureBox, GridBox.base, level, outward, E9, E7, R7, R6] <;> norm_num
    · refine ⟨[30], List.Pairwise.sortedLT (by simp), by norm_num [pictureBox],
        .cons ⟨?_, ?_, ?_⟩ .nil⟩ <;>
        simp [pictureBox, GridBox.base, level, outward, E10, R8]
      all_goals norm_num
  · show ∀ i : Fin 6, _
    intro i s hs
    obtain ⟨A0, A1, A2, A3, A4, A5⟩ := picture_bounds hr hq hτ hs
    have hfree := fun e => (handle_isFree_iff (i, e)).2
    have hr0 := (hr.mem (π / 2)).2
    simp only [mem_Icc, mem_Ico, mem_Ioc, mem_Ioo] at *
    fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at hfree ⊢
    · refine ⟨by rw [A0.1]; norm_num, ?_⟩
      rcases A0.2.1.1.eq_or_lt with e | e
      · exact Or.inr ⟨false, hfree false (Or.inl rfl), A0.2.2.1 e.symm⟩
      · exact Or.inl ⟨e, by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases A2.2.1.1.eq_or_lt with e | e
      · exact Or.inr ⟨true, hfree true (Or.inr (Or.inl rfl)), A2.2.2.1 e.symm⟩
      · exact Or.inl ⟨e, by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩⟩
    · refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rcases A4.2.1.2.eq_or_lt with e | e
      · exact Or.inr ⟨false, hfree false (Or.inr (Or.inr (Or.inl rfl))), A4.2.2.1 e⟩
      · exact Or.inl ⟨by linarith, e⟩
    · refine ⟨by rw [A5.1]; norm_num, ?_⟩
      rcases A5.2.1.2.eq_or_lt with e | e
      · exact Or.inr ⟨true, hfree true (Or.inr (Or.inr (Or.inr rfl))), A5.2.2.2 e⟩
      · exact Or.inl ⟨by linarith, e⟩
  · rcases (handle_isFree_iff b).1 hb with rfl | rfl | rfl | rfl
    · refine ⟨false, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
        ?_, ?_, Filter.Eventually.of_forall fun σ => ?_⟩ <;>
        simp [hx, h00, level] <;> norm_num
    · refine ⟨false, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl,
        rfl, ?_, ?_, ?_⟩
      · simp [E5, level]; norm_num
      · simp [E5, level]
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        have ht : Tendsto (fun σ : ℝ => archStart + (archFinish - archStart) * σ)
            (𝓝 (level true)) (𝓝 archFinish) :=
          (show Continuous fun σ : ℝ => archStart + (archFinish - archStart) * σ by
            fun_prop).tendsto' _ _ (by simp [level])
        refine (ht.eventually hr.eventually_arch_fst).mono fun σ h => ?_
        simp only [picturePoint, capGrid_false, h]
        norm_num
    · refine ⟨true, ((1 / 2, 1 / 4), (1, 0), M, false), mem_stripEnds_iff.2 (Or.inl rfl), rfl,
        rfl, ?_, ?_, ?_⟩
      · simp [E8, level]; norm_num
      · simp [E8, level]
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        have ht : Tendsto (fun σ : ℝ => archFinish + (archStart - archFinish) * σ)
            (𝓝 (level false)) (𝓝 archFinish) :=
          (show Continuous fun σ : ℝ => archFinish + (archStart - archFinish) * σ by
            fun_prop).tendsto' _ _ (by simp [level])
        refine (ht.eventually hr.eventually_arch_fst).mono fun σ h => ?_
        simp only [picturePoint, capGrid_true, h]
        norm_num
    · refine ⟨true, ((1 / 2, 3 / 4), (1, 0), N, true), mem_stripEnds_iff.2 (Or.inr rfl), rfl, rfl,
        ?_, ?_, Filter.Eventually.of_forall fun σ => ?_⟩ <;>
        simp [hx, h51, level] <;> norm_num
  · intro top z hz
    have hz' : z ∈ (stripEnds M N).pts := by cases top <;> exact hz
    rcases mem_stripEnds_iff.1 hz' with rfl | rfl <;> cases top
    · exact ⟨((2 : Fin 6), true), (handle_isFree_iff _).2 (Or.inr (Or.inl rfl)),
        by simp [level, E5]; norm_num, by simp [level, E5]⟩
    · exact ⟨((4 : Fin 6), false), (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inl rfl))),
        by simp [level, E8]; norm_num, by simp [level, E8]⟩
    · exact ⟨((0 : Fin 6), false), (handle_isFree_iff _).2 (Or.inl rfl),
        by simp [level, hx]; norm_num, by simp [level, h00]⟩
    · exact ⟨((5 : Fin 6), true), (handle_isFree_iff _).2 (Or.inr (Or.inr (Or.inr rfl))),
        by simp [level, hx]; norm_num, by simp [level, h51]⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value does not depend on the directions of the legs. -/
theorem presentedVal_pictureCurves_congr (hθ : TensorCat.IsRibbon θ) (hr : IsHandleRadius r)
    {q' : Bool → ℝ → ℝ} (hq : ∀ b, IsLegCot b (q b)) (hq' : ∀ b, IsLegCot b (q' b))
    (ha : a ∈ Ioo (0 : ℝ) 1) (hτ : τ ∈ Ioc (0 : ℝ) (1 / 8))
    {T T' : Diagram (stripEnds M N) (stripEnds M N)}
    (hT : T.shape = (pictureCurves r q a τ).shape (handleColouring f' h f))
    (hT' : T'.shape = (pictureCurves r q' a τ).shape (handleColouring f' h f)) :
    T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
      T'.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) := by
  refine PlanarCurves.presentedVal_eq_of_family hθ
    (fun u => pictureCurves r (fun b t => (1 - u) * q b t + u * q' b t) a τ) ?_ ?_ ?_ ?_
    (fun u hu => pictureCurves_isGood f' h f hr (fun b => (hq b).combine (hq' b) hu) ha hτ)
    (isCentred_stripEnds M N) (isCentred_stripEnds M N) ?_ ?_
  · show ∀ i : Fin 6, _
    intro i
    have h1 := hr.smooth
    have hA : ∀ b, ContDiff ℝ ∞ fun z : ℝ × ℝ => cotAngle
        ((1 - z.1) * q b (legDepth b τ z.2) + z.1 * q' b (legDepth b τ z.2)) := fun b => by
      have hl : ContDiff ℝ ∞ fun z : ℝ × ℝ => legDepth b τ z.2 := by unfold legDepth; fun_prop
      exact contDiff_const.sub (((contDiff_const.sub contDiff_fst).mul
        ((hq b).contDiff.comp hl)).add (contDiff_fst.mul ((hq' b).contDiff.comp hl))).arctan
    have hAf := hA false
    have hAt := hA true
    simp only [pictureCurves, gridCurves]
    fin_cases i <;> simp only [picturePoint, capGrid, legPoint, capArchPoint, legDepth] at hAf hAt ⊢
      <;> fun_prop
  · intro c
    simp only [pictureCurves, gridCurves]
    fun_prop
  · intro c
    exact contDiff_const
  · intro c
    exact contDiff_const
  · simpa using hT
  · simpa using hT'

end DefectTQFT.FRS

end
