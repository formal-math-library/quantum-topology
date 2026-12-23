/-
The flip of the chord of the side of a cone onto the lower half of a circle.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.ConePlane
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Gauge

/-!
# The flip

Seen from the apex, the part of the axis outside the gauge is a chord of the side of the cone and
the lower half of the gauge's circle is half of a circle round the apex.  A motion along the
verticals of this view, away from the discs above the slots, carries the one onto the other.

## Main definitions

* `Canon.CraneYetter.flipPlane`: the motion of the view;
* `Canon.CraneYetter.sideLift`: a motion of the view on the boundary of the cone.

## Main results

* `Canon.CraneYetter.isOuter_flip_iff`: it carries the part above the arc onto the outside of
  the gauge.
-/

open Set Function OnePoint

noncomputable section

namespace Canon.CraneYetter

private abbrev Shell : Type := ↥(coneBoundaryModel false)

/-- The gauge's circle seen from the apex. -/
def viewRadius : ℝ := 75 / (4 * √3685)

/-- The depth of that circle under a point of the chord. -/
def flipDepth (x : ℝ) : ℝ := √(viewRadius ^ 2 - x ^ 2)

/-- The height to which the flip reaches. -/
def flipTop (x : ℝ) : ℝ := min (flipDepth x) (1 / 5)

/-- The rim of the view under a point. -/
def viewRim (x : ℝ) : ℝ := √(1 / 4 - x ^ 2)

/-- How far the flip moves a point down. -/
def flipAmount (x y : ℝ) : ℝ :=
  max 0 (min (flipDepth x / max (viewRim x) (1 / 10) * (y + viewRim x))
    (max 1 (5 * flipDepth x) * (flipTop x - y)))

theorem viewRadius_mem : viewRadius ∈ Icc (3 / 10 : ℝ) (31 / 100) := by
  have h1 : (607 / 10 : ℝ) ≤ √3685 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √3685 ≤ (61 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  constructor <;> rw [viewRadius]
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem flipDepth_le (x : ℝ) : flipDepth x ≤ 31 / 100 := by
  obtain ⟨h1, h2⟩ := viewRadius_mem
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

theorem flipDepth_eq_zero {x : ℝ} (h : viewRadius ≤ |x|) : flipDepth x = 0 :=
  Real.sqrt_eq_zero'.2 (by
    rw [← sq_abs x]; nlinarith [viewRadius_mem.1, abs_nonneg x])

theorem viewRim_ge {x : ℝ} (h : |x| ≤ 31 / 100) : 39 / 100 ≤ viewRim x := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← sq_abs x]
  nlinarith [abs_nonneg x]

/-- Where there is something to move the rim is further down. -/
theorem flip_slope_le (x : ℝ) :
    flipDepth x / max (viewRim x) (1 / 10) ≤ 31 / 39 ∧
      0 ≤ flipDepth x / max (viewRim x) (1 / 10) := by
  refine ⟨?_, div_nonneg (Real.sqrt_nonneg _) (le_max_of_le_right (by norm_num))⟩
  rcases le_or_gt viewRadius |x| with h | h
  · rw [flipDepth_eq_zero h, zero_div]; norm_num
  · have h' := viewRim_ge (h.le.trans viewRadius_mem.2)
    rw [div_le_iff₀ (lt_max_of_lt_left (by linarith))]
    linarith [le_max_left (viewRim x) (1 / 10), flipDepth_le x]

theorem flipAmount_le (x y : ℝ) : flipAmount x y ≤ flipDepth x := by
  have hA : 0 ≤ flipDepth x := Real.sqrt_nonneg _
  refine max_le hA ?_
  rcases le_total y 0 with hy | hy
  · refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left
      (show y + viewRim x ≤ max (viewRim x) (1 / 10) by
        linarith [le_max_left (viewRim x) (1 / 10)]) (flip_slope_le x).2).trans ?_)
    rw [div_mul_cancel₀ _ (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 10)).ne']
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (show flipTop x - y ≤ flipTop x by linarith) (zero_le_one.trans (le_max_left _ _))).trans ?_)
    rw [flipTop]
    rcases le_total (flipDepth x) (1 / 5) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), one_mul]
    · rw [min_eq_right h, max_eq_right (by linarith)]; linarith

theorem flipAmount_eq_zero {x y : ℝ}
    (h : viewRadius ≤ |x| ∨ flipTop x ≤ y ∨ y ≤ -viewRim x) : flipAmount x y = 0 := by
  refine max_eq_left ?_
  rcases h with h | h | h
  · exact (min_le_left _ _).trans (by rw [flipDepth_eq_zero h, zero_div, zero_mul])
  · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans (le_max_left _ _)) (by linarith))
  · exact (min_le_left _ _).trans
      (mul_nonpos_of_nonneg_of_nonpos (flip_slope_le x).2 (by linarith))

theorem exists_flipPlane : ∃ H : ℝ → ℂ ≃ₜ ℂ, (Continuous fun q : ℝ × ℂ => H q.1 q.2) ∧
    ∀ t w, H t w = ⟨w.re, w.im - unitClamp t * flipAmount w.re w.im⟩ := by
  refine exists_fibreMove (C := 1) ?_ (fun t x y y' hy => ?_) fun t w => ?_
  · unfold flipAmount flipTop flipDepth viewRim
    fun_prop (disch := intro _; exact (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 10)).ne')
  · have hd : flipAmount x y' ≤ flipAmount x y + 31 / 39 * (y' - y) := by
      obtain ⟨k1, k2⟩ := flip_slope_le x
      have hk := mul_le_mul_of_nonneg_right k1 (sub_pos.2 hy).le
      have hu : max 1 (5 * flipDepth x) * (flipTop x - y') ≤
          max 1 (5 * flipDepth x) * (flipTop x - y) :=
        mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _))
      refine max_le (by linarith [show (0 : ℝ) ≤ flipAmount x y from le_max_left _ _,
        show (0 : ℝ) ≤ 31 / 39 * (y' - y) by linarith]) ?_
      refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
      rcases min_choice (flipDepth x / max (viewRim x) (1 / 10) * (y + viewRim x))
        (max 1 (5 * flipDepth x) * (flipTop x - y)) with e | e <;> rw [e]
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith [show (0 : ℝ) ≤ 31 / 39 * (y' - y) by linarith])
    obtain ⟨c0, c1⟩ := unitClamp_mem t
    show y - _ < y' - _
    nlinarith [show (0 : ℝ) ≤ flipAmount x y from le_max_left _ _]
  · have h1 := flipAmount_le w.re w.im
    have h2 := flipDepth_le w.re
    have h0 : (0 : ℝ) ≤ flipAmount w.re w.im := le_max_left _ _
    obtain ⟨c0, c1⟩ := unitClamp_mem t
    rw [abs_le]
    constructor <;> nlinarith

/-- The flip in the view from the apex. -/
def flipPlane : ℝ → ℂ ≃ₜ ℂ := exists_flipPlane.choose

theorem flipPlane_apply (t : ℝ) (z : ℂ) :
    flipPlane t z = ⟨z.re, z.im - unitClamp t * flipAmount z.re z.im⟩ :=
  exists_flipPlane.choose_spec.2 t z

/-- Outside the view, and high in it, nothing moves. -/
theorem flipPlane_eq_self (t : ℝ) {z : ℂ} (h : 1 / 2 ≤ ‖z‖ ∨ 1 / 5 ≤ z.im) :
    flipPlane t z = z := by
  rw [flipPlane_apply, flipAmount_eq_zero, mul_zero, sub_zero]
  rcases le_or_gt viewRadius |z.re| with hx | hx
  · exact .inl hx
  refine .inr ?_
  rcases h with h | h
  · have hb := viewRim_ge (hx.le.trans viewRadius_mem.2)
    have hsq : 1 / 4 ≤ z.re ^ 2 + z.im ^ 2 := by rw [← sq_norm_eq]; nlinarith
    rcases le_total 0 z.im with hy | hy
    · refine .inl ((min_le_left _ _).trans ((flipDepth_le _).trans ?_))
      nlinarith [sq_abs z.re, abs_nonneg z.re, viewRadius_mem.2]
    · refine .inr ?_
      have : viewRim z.re ≤ -z.im := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith
  · exact .inl ((min_le_right _ _).trans h)

/-- The view from the apex of a point of the plane. -/
def coneView (w : ℂ) : ℂ := (planeCone w).1

theorem coneView_eq {w : ℂ} (h : 75 / 2 ≤ ‖w‖) :
    coneView w = (75 / (4 * ‖w‖ ^ 2) : ℝ) • w := by
  rw [coneView, planeCone, planeScale_of_ge h]
  field_simp
  ring_nf

theorem norm_coneView {w : ℂ} (h : 75 / 2 ≤ ‖w‖) : ‖coneView w‖ = 75 / (4 * ‖w‖) := by
  rw [coneView_eq h, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- **The flip carries the part above the arc onto the outside of the gauge.** -/
theorem isOuter_flip_iff {w u : ℂ} (hw : 75 / 2 ≤ ‖w‖) (hu : 75 / 2 ≤ ‖u‖)
    (h : coneView u = flipPlane 1 (coneView w)) : IsOuter u ↔ topArc w.re ≤ w.im := by
  obtain ⟨ρ0, ρ1⟩ := viewRadius_mem
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3685 by norm_num)
  have hrad : ∀ v : ℂ, 75 / 2 ≤ ‖v‖ → (3685 ≤ ‖v‖ ^ 2 ↔ ‖coneView v‖ ≤ viewRadius) := by
    intro v hv
    have hp : 0 < √3685 := by positivity
    rw [norm_coneView hv, viewRadius, div_le_div_iff₀ (by linarith) (by positivity)]
    constructor
    · intro h'
      nlinarith [le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; exact h' :
        √3685 ^ 2 ≤ ‖v‖ ^ 2) (norm_nonneg v)]
    · intro h'
      have : √3685 ≤ ‖v‖ := by linarith
      nlinarith
  have hsign : ∀ v : ℂ, 75 / 2 ≤ ‖v‖ → ((0 < (coneView v).im ↔ 0 < v.im) ∧
      ((coneView v).im = 0 ↔ v.im = 0)) := fun v hv => by
    have hp : 0 < 75 / (4 * ‖v‖ ^ 2) := by
      have : 0 < ‖v‖ := by linarith
      positivity
    rw [coneView_eq hv, Complex.smul_im, smul_eq_mul]
    exact ⟨mul_pos_iff_of_pos_left hp, by simp [hp.ne']⟩
  set z := coneView w
  have hA : flipDepth z.re ^ 2 = max 0 (viewRadius ^ 2 - z.re ^ 2) := by
    rcases le_total 0 (viewRadius ^ 2 - z.re ^ 2) with c | c
    · rw [flipDepth, Real.sq_sqrt c, max_eq_right c]
    · rw [flipDepth, Real.sqrt_eq_zero'.2 c, max_eq_left c]; norm_num
  have hA0 : 0 ≤ flipDepth z.re := Real.sqrt_nonneg _
  have hG : (0 : ℝ) ≤ flipAmount z.re z.im := le_max_left _ _
  have hG' := flipAmount_le z.re z.im
  have hz := sq_norm_eq z
  have hv : coneView u = ⟨z.re, z.im - flipAmount z.re z.im⟩ := by
    rw [h, flipPlane_apply, unitClamp_of_one_le le_rfl, one_mul]
  have hvn : ‖coneView u‖ ^ 2 = z.re ^ 2 + (z.im - flipAmount z.re z.im) ^ 2 := by
    rw [sq_norm_eq, hv]
  rcases lt_trichotomy z.im 0 with hy | hy | hy
  · have hw0 : w.im < 0 :=
      lt_of_le_of_ne (not_lt.1 fun e => not_lt.2 hy.le ((hsign w hw).1.2 e))
        fun e => hy.ne ((hsign w hw).2.2 e)
    have hu0 : (coneView u).im < 0 := by rw [hv]; show _ - _ < _; linarith
    have hu1 : u.im ≤ 0 := not_lt.1 fun e => not_lt.2 hu0.le ((hsign u hu).1.2 e)
    rw [isOuter_iff_of_nonpos hu1, hrad u hu, topArc_le_iff_of_nonpos hw0.le]
    refine iff_of_false (fun c => ?_) fun c => hw0.ne c.1
    have c2 : ‖coneView u‖ ^ 2 ≤ viewRadius ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c 2
    rw [hvn] at c2
    rcases le_or_gt viewRadius |z.re| with hx | hx
    · have : viewRadius ^ 2 ≤ z.re ^ 2 := by rw [← sq_abs z.re]; gcongr
      have : 0 < (z.im - flipAmount z.re z.im) ^ 2 := sq_pos_of_neg (by linarith)
      linarith
    · have hb := viewRim_ge (hx.le.trans ρ1)
      have hx2 : z.re ^ 2 < viewRadius ^ 2 := sq_lt_sq.2
        (by rwa [abs_of_pos (show 0 < viewRadius by linarith)])
      rw [max_eq_right (by linarith)] at hA
      have hpos : 0 < flipDepth z.re := Real.sqrt_pos.2 (by linarith)
      have hAle := flipDepth_le z.re
      suffices hgt : flipDepth z.re + z.im < flipAmount z.re z.im by
        have : flipDepth z.re ^ 2 < (flipAmount z.re z.im - z.im) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) hA0 two_ne_zero
        nlinarith
      rcases le_or_gt (-viewRim z.re) z.im with hr | hr
      · refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
        · rw [max_eq_left (by linarith), div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
          nlinarith [mul_pos (sub_pos.2 (show flipDepth z.re < viewRim z.re by linarith))
            (neg_pos.2 hy)]
        · refine lt_of_lt_of_le (show _ < max 1 (5 * flipDepth z.re) * flipTop z.re from ?_)
            (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _)))
          rw [flipTop]
          rcases le_total (flipDepth z.re) (1 / 5) with c' | c'
          · rw [min_eq_left c', max_eq_left (by linarith), one_mul]; linarith
          · rw [min_eq_right c', max_eq_right (by linarith)]; linarith
      · linarith [show (0 : ℝ) ≤ flipAmount z.re z.im from hG]
  · have hw0 : w.im = 0 := (hsign w hw).2.1 hy
    have hu0 : (coneView u).im ≤ 0 := by rw [hv]; show _ - _ ≤ _; linarith
    have hu1 : u.im ≤ 0 := not_lt.1 fun e => not_lt.2 hu0 ((hsign u hu).1.2 e)
    rw [isOuter_iff_of_nonpos hu1, hrad u hu, topArc_le_iff_of_nonpos hw0.le]
    have hwre : 3685 ≤ w.re ^ 2 ↔ ‖z‖ ≤ viewRadius := by
      rw [← hrad w hw, sq_norm_eq, hw0]; norm_num
    simp only [hw0, true_and, hwre]
    constructor
    · intro c
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans c
      nlinarith [hz, hvn, hy, sq_nonneg (flipAmount z.re z.im)]
    · intro c
      have hx : z.re ^ 2 ≤ viewRadius ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg z) c 2
        rw [hz, hy] at this
        linarith
      rw [max_eq_right (sub_nonneg.2 hx)] at hA
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [hvn, hy, pow_le_pow_left₀ hG hG' 2]
  · have hw0 : 0 < w.im := (hsign w hw).1.1 hy
    rw [topArc_le_iff hw0]
    rcases le_or_gt (flipTop z.re) z.im with ht | ht
    · have : coneView u = z := by
        rw [hv, flipAmount_eq_zero (.inr (.inl ht)), sub_zero]
      have huw : u = w := by
        rw [coneView_eq hu] at this
        have hn : ‖u‖ = ‖w‖ := by
          have e := congrArg (‖·‖) this
          simp only [z, norm_coneView hw, norm_smul, Real.norm_of_nonneg
            (show 0 ≤ 75 / (4 * ‖u‖ ^ 2) by positivity)] at e
          have : 0 < ‖u‖ := by linarith
          have : 0 < ‖w‖ := by linarith
          field_simp at e
          linarith
        simp only [z, coneView_eq hw, hn] at this
        exact smul_right_injective ℂ (r := (75 / (4 * ‖w‖ ^ 2) : ℝ))
          (div_ne_zero (by norm_num) (by nlinarith)) this
      rw [huw]
    · have hzA : z.im < flipDepth z.re := ht.trans_le (min_le_left _ _)
      have hpos : 0 < flipDepth z.re := hy.trans hzA
      have hx : 0 < viewRadius ^ 2 - z.re ^ 2 := by
        by_contra! c
        rw [show flipDepth z.re = 0 from Real.sqrt_eq_zero'.2 c] at hpos
        exact lt_irrefl _ hpos
      rw [max_eq_right hx.le] at hA
      have hin : ‖z‖ ≤ viewRadius := by
        refine le_of_sq_le_sq ?_ (by linarith)
        rw [hz]
        linarith [pow_le_pow_left₀ hy.le hzA.le 2]
      refine iff_of_true (.inl ((hrad u hu).2 (le_of_sq_le_sq ?_ (by linarith))))
        (.inl ((hrad w hw).2 hin))
      rw [hvn]
      have : (z.im - flipAmount z.re z.im) ^ 2 ≤ flipDepth z.re ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      linarith

/-- A motion of the view that fixes the rim, on the boundary of the cone. -/
def sideMove (φ : ℂ → ℂ) (x : ℂ × ℝ) : ℂ × ℝ :=
  if x.2 = -1 then x else (φ x.1, -1 / 2 - ‖φ x.1‖)

theorem shell_side {x : ℂ × ℝ} (hx : x ∈ coneBoundaryModel false) (h : x.2 ≠ -1) :
    ‖x.1‖ = -x.2 - 1 / 2 ∧ ‖x.1‖ < 1 / 2 := by
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  have : x.2 > -1 := lt_of_le_of_ne (by linarith) (Ne.symm h)
  rcases h3 with h3 | h3
  · constructor <;> linarith
  · exact absurd (by linarith) h

theorem sideMove_mem (φ : ℂ ≃ₜ ℂ) (hφ : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z) (x : Shell) :
    sideMove φ x ∈ coneBoundaryModel false := by
  rw [sideMove]
  split_ifs with h
  · exact x.2
  obtain ⟨-, hlt⟩ := shell_side x.2 h
  have hn : ‖φ x.1.1‖ ≤ 1 / 2 := by
    by_contra! hgt
    have e := φ.injective (hφ _ hgt.le)
    rw [e] at hgt
    linarith
  simp only [coneBoundaryModel, sideSign, cond_false, mem_ofPred_eq]
  exact ⟨by linarith, by linarith, .inl (by ring)⟩

/-- The motion of the view as a map of the boundary. -/
def sideFun (φ : ℂ ≃ₜ ℂ) (hφ : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z) (x : Shell) : Shell :=
  ⟨sideMove φ x, sideMove_mem φ hφ x⟩

theorem sideFun_sideFun (φ : ℂ ≃ₜ ℂ) (hφ : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z) (x : Shell) :
    sideFun φ.symm (fun z hz => φ.symm_apply_eq.2 (hφ z hz).symm) (sideFun φ hφ x) = x := by
  refine Subtype.ext ?_
  show sideMove φ.symm (sideMove φ x) = x
  unfold sideMove
  split_ifs with h h1
  · rfl
  · simp only at h1
    obtain ⟨-, hlt⟩ := shell_side x.2 h
    have := φ.injective (hφ (φ x.1.1) (by linarith))
    exact absurd (by rw [← this] at hlt; linarith : x.1.2 = -1) h
  · rw [φ.symm_apply_apply]
    obtain ⟨e, -⟩ := shell_side x.2 h
    exact Prod.ext rfl (by rw [e]; ring)

theorem continuous_sideFun {T : Type*} [TopologicalSpace T] {φ : T → ℂ ≃ₜ ℂ}
    (hc : Continuous fun q : T × ℂ => φ q.1 q.2) (hφ : ∀ t z, 1 / 2 ≤ ‖z‖ → φ t z = z) :
    Continuous fun q : T × Shell => sideFun (φ q.1) (hφ q.1) q.2 := by
  refine continuous_induced_rng.2 ?_
  set A : Set (T × Shell) := {q | (q.2 : ℂ × ℝ).2 = -1}
  set B : Set (T × Shell) := {q | ‖(q.2 : ℂ × ℝ).1‖ = -(q.2 : ℂ × ℝ).2 - 1 / 2}
  have hAB : A ∪ B = univ := eq_univ_of_forall fun q => by
    by_cases h : (q.2 : ℂ × ℝ).2 = -1
    exacts [.inl h, .inr (shell_side q.2.2 h).1]
  refine continuousOn_univ.1 ?_
  rw [← hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_eq (by fun_prop) (by fun_prop))
  · exact (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun q hq => if_pos hq
  · have hf : Continuous fun q : T × Shell =>
        (φ q.1 (q.2 : ℂ × ℝ).1, -1 / 2 - ‖φ q.1 (q.2 : ℂ × ℝ).1‖) := by
      have h1 := hc.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd (X := T) (Y := Shell)))))
      exact h1.prodMk (continuous_const.sub h1.norm)
    refine hf.continuousOn.congr fun q hq => ?_
    show sideMove (φ q.1) q.2 = _
    rw [sideMove]
    split_ifs with h
    · have : ‖(q.2 : ℂ × ℝ).1‖ = 1 / 2 := by rw [show _ = _ from hq, h]; norm_num
      simp only [hφ q.1 _ this.ge, this]
      exact Prod.ext rfl (by rw [h]; norm_num)
    · rfl

theorem compactSpace_shell : CompactSpace Shell :=
  coneSphere.compactSpace

/-- A motion of the view that fixes the rim, as a homeomorphism of the boundary. -/
def sideLift (φ : ℂ ≃ₜ ℂ) (hφ : ∀ z, 1 / 2 ≤ ‖z‖ → φ z = z) : Shell ≃ₜ Shell :=
  haveI := compactSpace_shell
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := sideFun φ hφ
      invFun := sideFun φ.symm fun z hz => φ.symm_apply_eq.2 (hφ z hz).symm
      left_inv := sideFun_sideFun φ hφ
      right_inv := fun x => sideFun_sideFun φ.symm
        (fun z hz => φ.symm_apply_eq.2 (hφ z hz).symm) x })
    ((continuous_sideFun (T := Unit) (φ := fun _ => φ) (φ.continuous.comp continuous_snd)
      fun _ => hφ).comp ((continuous_const (y := ())).prodMk continuous_id))

theorem continuous_flipPlane : Continuous fun q : ℝ × ℂ => flipPlane q.1 q.2 :=
  exists_flipPlane.choose_spec.1

/-- The flip of the boundary at a time. -/
def flipMove (t : ℝ) : Shell ≃ₜ Shell :=
  sideLift (flipPlane t) fun _ hz => flipPlane_eq_self t (.inl hz)

theorem continuous_flipMove : Continuous fun q : ℝ × Shell => flipMove q.1 q.2 :=
  (continuous_sideFun continuous_flipPlane fun t _ hz => flipPlane_eq_self t (.inl hz)).congr
    fun _ => rfl

end Canon.CraneYetter

end
