/-
The cut of the boundary of a cone lifted to the arc above the slots.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.SlotCircle
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Ordered
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.Strips

/-!
# The lifted cut

In thousandths the cut of the boundary of the cone into its two halves is a graph over the line.
A lift along the verticals, rigid on the discs of the slots, carries it onto a graph through the
points above them; a shear near those carries that one onto the upper boundary of a gauge, made
of the circle and its four tangents there.

## Main definitions

* `Canon.CraneYetter.cutLine`, `topArc`, `slotBend`: the graphs;
* `Canon.CraneYetter.liftMove`, `shearMove`: the two motions.

## Main results

* `Canon.CraneYetter.exists_fibreMove`: motions along the verticals;
* `Canon.CraneYetter.le_shearMove_iff`: the two motions carry the half above the cut onto that
  above the arc.
-/

open Set Function

noncomputable section

namespace Canon.CraneYetter

/-- **Motions along the verticals.** A family increasing on each vertical and moving a bounded
distance is one of homeomorphisms of the plane. -/
theorem exists_fibreMove {F : ℝ → ℂ → ℝ} (hc : Continuous fun q : ℝ × ℂ => F q.1 q.2) {C : ℝ}
    (hmono : ∀ t x, StrictMono fun y => F t ⟨x, y⟩) (hC : ∀ t w, |F t w - w.im| ≤ C) :
    ∃ H : ℝ → ℂ ≃ₜ ℂ, (Continuous fun q : ℝ × ℂ => H q.1 q.2) ∧
      ∀ t w, H t w = ⟨w.re, F t w⟩ := by
  set Φ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, ⟨q.2.re, F q.1 q.2⟩) with hΦ
  have hmk : Continuous Φ := by
    have e : Φ = fun q => (q.1, ((q.2.re : ℝ) : ℂ) + ((F q.1 q.2 : ℝ) : ℂ) * Complex.I) := by
      funext q; refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [Φ]
    rw [e]; fun_prop
  have hbij : Bijective Φ := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · simp only [Φ, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hr := congrArg Complex.re e2
      have hi := congrArg Complex.im e2
      simp only at hr hi
      refine Prod.ext e1 (Complex.ext hr ((hmono p.1 p.2.re).injective ?_))
      show F p.1 ⟨p.2.re, p.2.im⟩ = F p.1 ⟨p.2.re, q.2.im⟩
      rw [hi, ← e1, hr]
    · set v := q.2.im
      have hline : Continuous fun y : ℝ => F q.1 ⟨q.2.re, y⟩ := by
        have : Continuous fun y : ℝ => ((q.2.re : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
        have h := hc.comp (continuous_const (y := q.1) |>.prodMk this)
        refine h.congr fun y => congrArg (F q.1) (Complex.ext ?_ ?_) <;> simp
      have hb := fun y => abs_le.1 (hC q.1 ⟨q.2.re, y⟩)
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (show v - C ≤ v + C by
          linarith [(abs_nonneg _).trans (hC q.1 q.2)])
        hline.continuousOn (show v ∈ Icc _ _ from
          ⟨by linarith [(hb (v - C)).2], by linarith [(hb (v + C)).1]⟩)
      exact ⟨(q.1, ⟨q.2.re, y⟩), Prod.ext rfl (Complex.ext rfl hy)⟩
  set e := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen hmk fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hmk.continuousOn hbij.1.injOn
  have h2 : ∀ q, (e.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← e.apply_symm_apply q]
    rfl
  refine ⟨fun t =>
    { toFun := fun w => (e (t, w)).2
      invFun := fun w => (e.symm (t, w)).2
      left_inv := fun w => by
        have : (t, (e (t, w)).2) = e (t, w) := rfl
        simp only [this, Homeomorph.symm_apply_apply]
      right_inv := fun w => by
        have : (t, (e.symm (t, w)).2) = e.symm (t, w) := Prod.ext (h2 (t, w)).symm rfl
        simp only [this, Homeomorph.apply_symm_apply]
      continuous_toFun := continuous_snd.comp (e.continuous.comp (by fun_prop))
      continuous_invFun := continuous_snd.comp (e.symm.continuous.comp (by fun_prop)) },
    continuous_snd.comp e.continuous, fun t w => rfl⟩

/-- The cut, in thousandths. -/
def cutLine (x : ℝ) : ℝ := 1000 * capMiddle (x / 1000)

/-- A tangent of the circle at a point above a slot, as a graph. -/
def topTangent (m : Fin 4) (x : ℝ) : ℝ :=
  (3649 - x * (slotTop m).re) / (slotTop m).im

/-- The upper boundary of the gauge: the circle cut off by the four tangents. -/
def topArc (x : ℝ) : ℝ :=
  max 0 (min (√(3685 - x ^ 2)) (min (min (topTangent 0 x) (topTangent 1 x))
    (min (topTangent 2 x) (topTangent 3 x))))

/-- The slope of a tangent. -/
def topSlope (m : Fin 4) : ℝ := -((slotTop m).re / (slotTop m).im)

/-- The tangents, made level outside a neighbourhood of the points above the slots. -/
def slotBend (x : ℝ) : ℝ :=
  ∑ m, topSlope m * ((x - (slotTop m).re) * unitClamp ((13 / 2 - |x - (slotTop m).re|) / (3 / 2)))

/-- The band of the motions. -/
def liftBand (y : ℝ) : ℝ := unitClamp ((300 - |y|) / 200)

/-- The amount of the lift. -/
def liftAmount (x : ℝ) : ℝ := topArc x - slotBend x - cutLine x

theorem slotTop_re (m : Fin 4) : (slotTop m).re = (slotCentre m).re := by
  fin_cases m <;> norm_num [slotTop, slotCentre, strandPlace]

theorem slotTop_im_pos (m : Fin 4) : 57 ≤ (slotTop m).im := by
  fin_cases m <;> norm_num [slotTop]

theorem topArc_nonneg (x : ℝ) : 0 ≤ topArc x := le_max_left _ _

theorem topArc_le (x : ℝ) : topArc x ≤ 61 :=
  max_le (by norm_num) ((min_le_left _ _).trans (Real.sqrt_le_iff.2
    ⟨by norm_num, by nlinarith⟩))

theorem topArc_eq_zero {x : ℝ} (h : 61 ≤ |x|) : topArc x = 0 := by
  refine max_eq_left ((min_le_left _ _).trans_eq (Real.sqrt_eq_zero'.2 ?_))
  rw [← sq_abs]
  nlinarith

theorem abs_slotBend_le (x : ℝ) : |slotBend x| ≤ 10 := by
  have h : ∀ m, |topSlope m * ((x - (slotTop m).re) *
      unitClamp ((13 / 2 - |x - (slotTop m).re|) / (3 / 2)))| ≤ 5 / 2 := fun m => by
    have hk : |topSlope m| ≤ 5 / 13 := by
      fin_cases m <;> norm_num [topSlope, slotTop, abs_le]
    rw [abs_mul]
    rcases le_total |x - (slotTop m).re| (13 / 2) with h | h
    · have h' : |(x - (slotTop m).re) * unitClamp ((13 / 2 - |x - (slotTop m).re|) / (3 / 2))| ≤
          13 / 2 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_unitClamp_le _)).trans h
      exact (mul_le_mul hk h' (abs_nonneg _) (by norm_num)).trans (by norm_num)
    · rw [unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
      norm_num
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => h m).trans ?_)
  norm_num

theorem slotBend_eq_zero {x : ℝ} (h : 27 ≤ |x|) : slotBend x = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : |(slotTop m).re| ≤ 20 := by fin_cases m <;> norm_num [slotTop]
  have := abs_sub_abs_le_abs_sub x (slotTop m).re
  rw [unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero,
    mul_zero]

theorem cutLine_mem (x : ℝ) : cutLine x ∈ Icc (-24 : ℝ) 0 := by
  have h₁ := unitClamp_mem (200 * (16 / 1000 - |x / 1000|))
  have h₂ := unitClamp_mem (2000 / 27 * (3 / 80 - |x / 1000|))
  simp only [cutLine, capMiddle, mem_Icc]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem cutLine_eq_zero {x : ℝ} (h : 75 / 2 ≤ |x|) : cutLine x = 0 := by
  rw [cutLine, capMiddle_eq_zero (by rw [abs_div]; norm_num; linarith), mul_zero]

theorem abs_liftAmount_le (x : ℝ) : |liftAmount x| ≤ 100 := by
  have h₁ := abs_le.1 (abs_slotBend_le x)
  have h₂ := cutLine_mem x
  rw [liftAmount, abs_le]
  constructor <;> linarith [topArc_nonneg x, topArc_le x, h₂.1, h₂.2, h₁.1, h₁.2]

theorem liftAmount_eq_zero {x : ℝ} (h : 61 ≤ |x|) : liftAmount x = 0 := by
  rw [liftAmount, topArc_eq_zero h, slotBend_eq_zero (by linarith), cutLine_eq_zero (by linarith)]
  ring

@[fun_prop]
theorem continuous_topArc : Continuous topArc := by unfold topArc topTangent; fun_prop

@[fun_prop]
theorem continuous_slotBend : Continuous slotBend := by unfold slotBend; fun_prop

@[fun_prop]
theorem continuous_liftAmount : Continuous liftAmount := by
  unfold liftAmount cutLine; fun_prop

@[fun_prop]
theorem continuous_liftBand : Continuous liftBand := by unfold liftBand; fun_prop

theorem liftBand_of_le {y : ℝ} (h : |y| ≤ 100) : liftBand y = 1 :=
  unitClamp_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem liftBand_of_ge {y : ℝ} (h : 300 ≤ |y|) : liftBand y = 0 :=
  unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- A shift along the verticals in the band. -/
theorem exists_bandMove {a : ℝ → ℝ} (ha : Continuous a) (hb : ∀ x, |a x| ≤ 100) :
    ∃ H : ℝ → ℂ ≃ₜ ℂ, (Continuous fun q : ℝ × ℂ => H q.1 q.2) ∧
      ∀ t w, H t w = ⟨w.re, w.im + unitClamp t * (a w.re * liftBand w.im)⟩ := by
  refine exists_fibreMove (C := 100) (by fun_prop) (fun t x y y' hy => ?_) fun t w => ?_
  · have hl : |liftBand y' - liftBand y| ≤ (y' - y) / 200 := by
      refine (abs_unitClamp_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 200), sub_sub_sub_cancel_left]
      have h := abs_abs_sub_abs_le_abs_sub y y'
      rw [abs_sub_comm y y', abs_of_pos (sub_pos.2 hy)] at h
      exact div_le_div_of_nonneg_right h (by norm_num)
    have h' : |unitClamp t * (a x * (liftBand y' - liftBand y))| ≤ (y' - y) / 2 := by
      rw [abs_mul, abs_mul]
      refine (mul_le_of_le_one_left (by positivity) (abs_unitClamp_le t)).trans ?_
      exact (mul_le_mul (hb x) hl (abs_nonneg _) (by norm_num)).trans (by linarith)
    have := (abs_le.1 h').1
    show y + _ < y' + _
    linarith
  · rw [add_sub_cancel_left, abs_mul, abs_mul]
    refine (mul_le_of_le_one_left (by positivity) (abs_unitClamp_le t)).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_unitClamp_le _)).trans (hb _)

/-- The lift. -/
def liftMove : ℝ → ℂ ≃ₜ ℂ :=
  (exists_bandMove continuous_liftAmount abs_liftAmount_le).choose

theorem abs_slotBend_le_band (x : ℝ) : |slotBend x| ≤ 100 :=
  (abs_slotBend_le x).trans (by norm_num)

/-- The shear near the points above the slots. -/
def shearMove : ℝ → ℂ ≃ₜ ℂ :=
  (exists_bandMove continuous_slotBend abs_slotBend_le_band).choose

theorem liftMove_apply (t : ℝ) (w : ℂ) :
    liftMove t w = ⟨w.re, w.im + unitClamp t * (liftAmount w.re * liftBand w.im)⟩ :=
  (exists_bandMove continuous_liftAmount abs_liftAmount_le).choose_spec.2 t w

theorem shearMove_apply (t : ℝ) (w : ℂ) :
    shearMove t w = ⟨w.re, w.im + unitClamp t * (slotBend w.re * liftBand w.im)⟩ :=
  (exists_bandMove continuous_slotBend abs_slotBend_le_band).choose_spec.2 t w

theorem continuous_liftMove : Continuous fun q : ℝ × ℂ => liftMove q.1 q.2 :=
  (exists_bandMove continuous_liftAmount abs_liftAmount_le).choose_spec.1

theorem continuous_shearMove : Continuous fun q : ℝ × ℂ => shearMove q.1 q.2 :=
  (exists_bandMove continuous_slotBend abs_slotBend_le_band).choose_spec.1

theorem liftMove_eq_self {t : ℝ} {w : ℂ} (h : 400 ≤ ‖w‖) : liftMove t w = w := by
  rw [liftMove_apply]
  rcases le_total 61 |w.re| with hx | hx
  · simp [liftAmount_eq_zero hx]
  · have : 300 ≤ |w.im| := by linarith [Complex.norm_le_abs_re_add_abs_im w]
    simp [liftBand_of_ge this]

theorem norm_shearMove_sub_le (t : ℝ) (w : ℂ) : ‖shearMove t w - w‖ ≤ 10 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [shearMove_apply, Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add,
    add_sub_cancel_left, abs_mul]
  refine (mul_le_of_le_one_left (by positivity) (abs_unitClamp_le t)).trans ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_unitClamp_le _)).trans (abs_slotBend_le _)

/-- Near a point above a slot the arc is its tangent. -/
theorem topArc_near (m : Fin 4) {x : ℝ} (h : |x - (slotTop m).re| ≤ 5) :
    topArc x = topTangent m x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have le : ∀ j, topTangent m x ≤ topTangent j x := fun j => by
    fin_cases m <;> fin_cases j <;> simp [topTangent, slotTop] at h1 h2 ⊢ <;> linarith
  have pos : 0 ≤ topTangent m x := by
    fin_cases m <;> simp [topTangent, slotTop] at h1 h2 ⊢ <;> linarith
  have sq : topTangent m x ≤ √(3685 - x ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    fin_cases m <;> simp [topTangent, slotTop] at h1 h2 ⊢ <;> nlinarith
  refine le_antisymm (max_le pos ((min_le_right _ _).trans ?_))
    (le_max_of_le_right (le_min sq (le_min (le_min (le 0) (le 1)) (le_min (le 2) (le 3)))))
  fin_cases m
  exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)]

/-- Near a point above a slot the bend is its slope. -/
theorem slotBend_near (m : Fin 4) {x : ℝ} (h : |x - (slotTop m).re| ≤ 5) :
    slotBend x = topSlope m * (x - (slotTop m).re) := by
  rw [slotBend, Finset.sum_eq_single m (fun j _ hj => ?_) (by simp),
    unitClamp_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith), mul_one]
  have hd : 13 ≤ |(slotTop m).re - (slotTop j).re| := by
    fin_cases m <;> fin_cases j <;> simp [slotTop] at hj ⊢ <;> norm_num
  have := abs_sub_le (slotTop m).re x (slotTop j).re
  rw [abs_sub_comm (slotTop m).re x] at this
  rw [unitClamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), mul_zero,
    mul_zero]

/-- In the column of a slot the lift is constant. -/
theorem liftAmount_near (m : Fin 4) {x : ℝ} (h : |x - (slotCentre m).re| ≤ 4) :
    liftAmount x = (slotTop m).im - (slotCentre m).im := by
  have h5 : |x - (slotTop m).re| ≤ 5 := by rw [slotTop_re]; linarith
  have hc : cutLine x = (slotCentre m).im := by
    rw [cutLine, capMiddle_strand m]
    · rfl
    · rw [show x / 1000 - (strandPlace m).1 = (x - (slotCentre m).re) / 1000 by
        simp [slotCentre]; ring, abs_div, tubeRadius, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      linarith
  rw [liftAmount, topArc_near m h5, slotBend_near m h5, hc, topTangent, topSlope]
  have := slotTop_im_pos m
  have hq := sq_norm_slotTop m
  field_simp
  linear_combination -hq

/-- The lift translates the disc of a slot towards the point above it. -/
theorem liftMove_disc (m : Fin 4) (t : ℝ) {e : ℂ} (he : ‖e‖ ≤ 4) :
    liftMove t (slotCentre m + e) =
      slotCentre m + ((unitClamp t : ℝ) : ℂ) * (slotTop m - slotCentre m) + e := by
  have hr : |e.re| ≤ 4 := (Complex.abs_re_le_norm e).trans he
  have hi : |(slotCentre m).im + e.im| ≤ 100 := by
    have : |(slotCentre m).im| ≤ 24 := by
      fin_cases m <;> norm_num [slotCentre, strandPlace, abs_le]
    linarith [abs_add_le (slotCentre m).im e.im, Complex.abs_im_le_norm e]
  rw [liftMove_apply]
  simp only [Complex.add_re, Complex.add_im]
  rw [liftAmount_near m (by simpa using hr), liftBand_of_le hi]
  apply Complex.ext <;> simp [slotTop_re]
  ring

/-- Near a point above a slot the shear is linear. -/
theorem shearMove_near (m : Fin 4) (t : ℝ) {e : ℂ} (hr : |e.re| ≤ 5) (hi : |e.im| ≤ 30) :
    shearMove t (slotTop m + e) =
      slotTop m + ⟨e.re, e.im + unitClamp t * topSlope m * e.re⟩ := by
  have hy : |(slotTop m).im + e.im| ≤ 100 := by
    have : |(slotTop m).im| ≤ 60 := by fin_cases m <;> norm_num [slotTop, abs_le]
    linarith [abs_add_le (slotTop m).im e.im]
  rw [shearMove_apply]
  simp only [Complex.add_re, Complex.add_im]
  rw [slotBend_near m (by simpa using hr), liftBand_of_le hy]
  apply Complex.ext <;> simp
  ring

/-- The lift and the shear carry the half above the cut onto that above the arc. -/
theorem le_shearMove_iff (w : ℂ) :
    topArc (shearMove 1 (liftMove 1 w)).re ≤ (shearMove 1 (liftMove 1 w)).im ↔
      cutLine w.re ≤ w.im := by
  have hband : ∀ {a y : ℝ}, |a| ≤ 100 → ∀ {c : ℝ}, |c| ≤ 100 →
      (c + a ≤ y + a * liftBand y ↔ c ≤ y) := fun {a y} ha {c} hc => by
    have key : ∀ u v : ℝ, u < v → u + a * liftBand u < v + a * liftBand v := fun u v huv => by
      have hl : |liftBand v - liftBand u| ≤ (v - u) / 200 := by
        refine (abs_unitClamp_sub_le _ _).trans ?_
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 200), sub_sub_sub_cancel_left]
        have h := abs_abs_sub_abs_le_abs_sub u v
        rw [abs_sub_comm u v, abs_of_pos (sub_pos.2 huv)] at h
        exact div_le_div_of_nonneg_right h (by norm_num)
      have := (abs_le.1 ((abs_mul a _).trans_le
        (mul_le_mul ha hl (abs_nonneg _) (by norm_num)))).1
      linarith
    have := StrictMono.le_iff_le (f := fun u => u + a * liftBand u) (a := c) (b := y)
      fun u v h => key u v h
    simpa [liftBand_of_le hc] using this
  obtain ⟨c1, c2⟩ := cutLine_mem w.re
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_slotBend_le w.re)
  simp only [shearMove_apply, liftMove_apply, unitClamp_of_one_le le_rfl, one_mul]
  conv_lhs => rw [show topArc w.re = topArc w.re - slotBend w.re + slotBend w.re by ring]
  rw [hband ((abs_slotBend_le _).trans (by norm_num))
    (abs_le.2 ⟨by linarith [topArc_nonneg w.re], by linarith [topArc_le w.re]⟩)]
  conv_lhs => rw [show topArc w.re - slotBend w.re = cutLine w.re + liftAmount w.re by
    rw [liftAmount]; ring]
  exact hband (abs_liftAmount_le _) (abs_le.2 ⟨by linarith, by linarith⟩)

end Canon.CraneYetter

end
