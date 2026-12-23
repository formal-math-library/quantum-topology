import Canon.Lemmas.ComparisonTheorems.StringLinkLog.FallingIntegral
import Canon.Lemmas.Tangle.FramedStrings
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Tangle.StringLink

/-!
# A string link with an end that slides

Two strands turn once around each other, and a third strand falls vertically beside them, over any
point `s`. When `s` moves, the string link is only deformed. But the term of degree two of the
logarithm of its integral over the chords changes: it contains the logarithm of the quotient of the
distances from `s` to the two other end points.

## Main definitions

* `ComparisonTheorems.StringLinkLog.twistBeside s hs`: the string link.

## Main results

* `ComparisonTheorems.StringLinkLog.isStringLink_twistBeside`, `isMorse_twistBeside`: it is a string link
  in Morse position.
* `ComparisonTheorems.StringLinkLog.freeEndIsotopic_twistBeside`: the third strand can slide.
* `ComparisonTheorems.StringLinkLog.component_two_log_stringLinkIntegral_twistBeside_ne`: the logarithm of
  the integral over the chords depends on the place of the third strand.
-/

open Kontsevich Kontsevich.stringLinkIntegral MeasureTheory FurtherNotions.BracketedIntegral Set TangleB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.StringLinkLog

/-- **Deformations of falling strands.** Two framings with the framing numbers zero of the first and
the last member of a family of falling strands are isotopic, the ends being free to move. -/
theorem freeEndIsotopic_of_falls {m : ℕ} {F : ℝ → TangleB m 0} (hF : IsSmoothFamily F)
    (h : ∀ u, Falls (F u)) {L L' : FramedTangleB m 0} (hL : L.toTangleB = F 0)
    (hL' : L'.toTangleB = F 1) (h0 : ∀ i, L.framingNumber i = 0)
    (h0' : ∀ i, L'.framingNumber i = 0) : L.FreeEndIsotopic L' := by
  have hd : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F u).arc i) t).1 ≠ 0 ∨ (deriv ((F u).arc i) t).2.2 ≠ 0 := fun u i t _ =>
    .inr (by rw [(h u).deriv_eq]; exact neg_ne_zero.2 (F u).height_pos.ne')
  let B := fun u => FramedTangleB.blackboard (F u) (hd u) fun j => j.elim0
  have hB : ∀ u i, (B u).framingNumber i = 0 := fun u i =>
    (B u).framingNumber_eq_zero_of_blackboard i (fun _ _ => rfl) fun t _ t' _ _ e =>
      (h u).param_eq (e.trans (h u i t'))
  have key : ∀ {L : FramedTangleB m 0} {u : ℝ}, L.toTangleB = F u → (∀ i, L.framingNumber i = 0) →
      L.FreeEndIsotopic (B u) := fun {L u} hL h0 =>
    (FramedTangleB.fixedEndIsotopic_of_toTangleB (hL ▸ FixedEndIsotopic.refl _)
      fun i j _ => (h0 i).trans (hB u j).symm).isotopic.freeEndIsotopic
  exact (key hL h0).trans (FramedTangleB.FreeEndIsotopic.trans
    ⟨B 0, .refl _, B, FramedTangleB.isSmoothFamily_blackboard hF hd _, .refl _, .refl _⟩
    (key hL' h0').symm)

/-- The radii of the three strands. -/
def besideRadius : Fin 3 → ℝ := ![-(1 / 8), 1 / 8, 0]

/-- The axes of the three strands. -/
def besideAxis (s : ℝ) : Fin 3 → ℝ := ![1 / 4, 1 / 4, s]

/-- The three strands stay in the box. -/
theorem abs_besideRadius_lt {s : ℝ} (hs : s ∈ Ioo (3 / 8 : ℝ) 1) (i : Fin 3) :
    |besideRadius i| < besideAxis s i ∧ besideAxis s i + |besideRadius i| < 1 ∧
      |besideRadius i| < 1 := by
  obtain ⟨h1, h2⟩ := hs
  fin_cases i <;> norm_num [besideRadius, besideAxis, abs_of_pos]
  exact ⟨by linarith, h2⟩

/-- Two strands that turn once around each other, between the points `1/8` and `3/8`, and a third
strand that falls vertically over the point `s` on their right. -/
def twistBeside (s : ℝ) (hs : s ∈ Ioo (3 / 8 : ℝ) 1) : TangleB 3 0 :=
  ofStrands 1 1 one_pos one_pos
    (fun i => helixStrand (besideAxis s i) (besideRadius i) 1 (2 * Real.pi))
    (fun i => helixStrand_contDiff _ _ 1 _)
    (fun i t _ => deriv_helixStrand_ne_zero _ _ _ t one_ne_zero)
    (fun i i' t _ t' _ hst => by
      obtain rfl := helixStrand_eq_param one_ne_zero hst
      refine ⟨?_, rfl⟩
      have hx : besideAxis s i + besideRadius i * Real.cos (2 * Real.pi * t) =
        besideAxis s i' + besideRadius i' * Real.cos (2 * Real.pi * t) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.1) hst
      have hy : besideRadius i * Real.sin (2 * Real.pi * t) =
        besideRadius i' * Real.sin (2 * Real.pi * t) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hst
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      have h2 := Real.neg_one_le_cos (2 * Real.pi * t)
      have h3 := Real.cos_le_one (2 * Real.pi * t)
      have h4 := hs.1
      fin_cases i <;> fin_cases i' <;> norm_num [besideRadius, besideAxis] at hx hy ⊢ <;> nlinarith)
    (fun i t ht => helixStrand_mem_openBox one_pos (abs_besideRadius_lt hs i).1
      (abs_besideRadius_lt hs i).2.1 (abs_besideRadius_lt hs i).2.2 ht)
    (fun i => helixStrand_zero_mem (abs_besideRadius_lt hs i).1 (abs_besideRadius_lt hs i).2.1)
    (fun i => helixStrand_one_mem (abs_besideRadius_lt hs i).1 (abs_besideRadius_lt hs i).2.1
      Real.sin_two_pi)

variable {s : ℝ} (hs : s ∈ Ioo (3 / 8 : ℝ) 1)

/-- The strands fall at constant speed. -/
theorem falls_twistBeside : Falls (twistBeside s hs) := fun _ _ => rfl

/-- The strands are a string link over the points `1/8`, `3/8` and `s`. -/
theorem isStringLink_twistBeside : (twistBeside s hs).IsStringLink ![1 / 8, 3 / 8, s] := by
  refine ⟨rfl, fun i => ⟨(helixStrand_zero _ _ _ _).trans (Prod.ext ?_ rfl), ?_⟩⟩
  · fin_cases i <;> norm_num [besideAxis, besideRadius]
  · refine (helixStrand_one _ _ _ _).trans (Prod.ext ?_ (Prod.ext ?_ rfl))
    · fin_cases i <;> norm_num [besideAxis, besideRadius]
    · simp

/-- The strands are in Morse position. -/
theorem isMorse_twistBeside : (twistBeside s hs).IsMorse :=
  ⟨fun i t _ h => absurd (((((hasDerivAt_id' t).const_sub 1).const_mul (1 : ℝ)).deriv).symm.trans h)
    (by norm_num), fun j => j.elim0⟩

/-- **The third strand can slide** along the lines of the end points. -/
theorem freeEndIsotopic_twistBeside {s' : ℝ} (hs' : s' ∈ Ioo (3 / 8 : ℝ) 1)
    {L L' : FramedTangleB 3 0} (hL : L.toTangleB = twistBeside s hs)
    (hL' : L'.toTangleB = twistBeside s' hs') (h0 : ∀ i, L.framingNumber i = 0)
    (h0' : ∀ i, L'.framingNumber i = 0) : L.FreeEndIsotopic L' := by
  have hm : ∀ u, s + Real.smoothTransition u • (s' - s) ∈ Ioo (3 / 8 : ℝ) 1 := fun u =>
    (convex_Ioo _ _).add_smul_sub_mem hs hs'
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine freeEndIsotopic_of_falls (F := fun u => twistBeside _ (hm u)) ?_
    (fun u => falls_twistBeside _) ?_ ?_ h0 h0'
  · refine .of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) fun j => j.elim0
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        besideAxis (s + Real.smoothTransition p.1 • (s' - s)) i := by
      have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      fin_cases i
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const.add (h.smul contDiff_const)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        helixStrand 0 (besideRadius i) 1 (2 * Real.pi) p.2 :=
      (helixStrand_contDiff _ _ _ _).comp contDiff_snd
    refine ContDiff.prodMk (h.add ?_) h2.snd
    fun_prop
  · simpa using hL
  · simpa using hL'

/-- The turning point of the circle, as a function of the height. -/
def turn (t : ℝ) : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * t))

/-- The velocity on the circle. -/
theorem hasDerivAt_turn (t : ℝ) : HasDerivAt turn (-(2 * Real.pi * Complex.I) * turn t) t :=
  (((hasDerivAt_id t).ofReal_comp.const_mul (2 * (Real.pi : ℂ) * Complex.I)).neg.cexp).congr_deriv
    (by rw [Complex.ofReal_one, mul_one, mul_comm]; rfl)

/-- Half a turn. -/
theorem turn_add_half (t : ℝ) : turn (t + 1 / 2) = -turn t := by
  have h : -(2 * Real.pi * Complex.I * ((t + 1 / 2 : ℝ) : ℂ)) =
      -(2 * Real.pi * Complex.I * t) - Real.pi * Complex.I := by
    push_cast
    ring
  rw [turn, h, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, turn]

/-- The positions of the strands, as functions of the height. -/
theorem pos_twistBeside (i : Fin 3) (t : ℝ) :
    (fallingPicture (twistBeside s hs)).pos i t = besideAxis s i + besideRadius i * turn t := by
  have h : turn t = Complex.exp ((2 * Real.pi * (1 - t / 1) : ℝ) * Complex.I) := by
    have e : ((2 * Real.pi * (1 - t / 1) : ℝ) : ℂ) * Complex.I =
        -(2 * Real.pi * Complex.I * t) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, turn]
  rw [h]
  refine Complex.ext ?_ ?_
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
    rfl
  · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im,
      zero_add]
    rfl

/-- The logarithm of the distance from a turning strand to the third strand. -/
def gapLog (s : ℝ) (i : Fin 3) (t : ℝ) : ℂ :=
  Complex.log (s - 1 / 4 - besideRadius i * turn t)

include hs in
/-- The third strand stays on the right of the turning strands. -/
theorem mem_slitPlane (i : Fin 3) (t : ℝ) :
    (s - 1 / 4 - besideRadius i * turn t : ℂ) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have h1 : |(turn t).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (by
    rw [turn, Complex.norm_exp]
    simp)
  have h2 : |besideRadius i| ≤ 1 / 8 := by
    fin_cases i <;> norm_num [besideRadius, abs_of_pos]
  have h3 : |besideRadius i * (turn t).re| ≤ 1 / 8 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (besideRadius i), abs_nonneg (turn t).re]
  have h4 := (abs_le.1 h3).2
  have h5 : (s - 1 / 4 - besideRadius i * turn t : ℂ).re =
      s - 1 / 4 - besideRadius i * (turn t).re := by
    rw [Complex.sub_re, Complex.re_ofReal_mul]
    simp
  rw [h5]
  linarith [hs.1]

/-- The forms of the chords. -/
theorem fallingForm_twistBeside (q : Fin 3 × Fin 3) (t : ℝ) :
    fallingForm (twistBeside s hs) q t =
      (besideRadius q.1 * (-(2 * Real.pi * Complex.I) * turn t) -
        besideRadius q.2 * (-(2 * Real.pi * Complex.I) * turn t)) /
      (besideAxis s q.1 + besideRadius q.1 * turn t -
        (besideAxis s q.2 + besideRadius q.2 * turn t)) := by
  have hd : ∀ i, deriv ((fallingPicture (twistBeside s hs)).pos i) t =
      besideRadius i * (-(2 * Real.pi * Complex.I) * turn t) := fun i => by
    rw [funext (pos_twistBeside hs i)]
    exact (((hasDerivAt_turn t).const_mul _).const_add _).deriv
  exact congrArg₂ (· / ·) (congrArg₂ (· - ·) (hd _) (hd _))
    (congrArg₂ (· - ·) (pos_twistBeside hs _ t) (pos_twistBeside hs _ t))

/-- The form of the chord between the turning strands is constant. -/
theorem fallingForm_zero_one (t : ℝ) :
    fallingForm (twistBeside s hs) (0, 1) t = -(2 * Real.pi * Complex.I) := by
  have h : turn t ≠ 0 := Complex.exp_ne_zero _
  rw [fallingForm_twistBeside]
  simp only [besideRadius, besideAxis]
  simp
  field_simp
  ring

/-- The form of the chord between a turning strand and the third strand. -/
theorem hasDerivAt_gapLog {i : Fin 3} (hi : i ≠ 2) (t : ℝ) :
    HasDerivAt (gapLog s i) (fallingForm (twistBeside s hs) (i, 2) t) t := by
  have h := ((((hasDerivAt_turn t).const_mul (besideRadius i : ℂ)).const_sub
    ((s : ℂ) - 1 / 4)).clog_real (mem_slitPlane hs i t))
  refine h.congr_deriv ?_
  have h2 : (besideRadius 2 : ℂ) = 0 := by simp [besideRadius]
  have h3 : (besideAxis s i : ℂ) = 1 / 4 := by
    fin_cases i <;> simp [besideAxis] at hi ⊢
  have h4 : (besideAxis s 2 : ℂ) = s := by simp [besideAxis]
  rw [fallingForm_twistBeside]
  simp only [h2, h3, h4, zero_mul, sub_zero, add_zero]
  rw [← neg_div_neg_eq]
  congr 1
  · ring
  · ring

/-- Half a turn later the two turning strands have changed places. -/
theorem gapLog_add_half (s t : ℝ) :
    gapLog s 0 (t + 1 / 2) = gapLog s 1 t ∧ gapLog s 1 (t + 1 / 2) = gapLog s 0 t := by
  unfold gapLog
  rw [turn_add_half]
  simp [besideRadius]

/-- A full turn. -/
theorem turn_add_one (t : ℝ) : turn (t + 1) = turn t := by
  rw [← add_halves (1 : ℝ), ← add_assoc, turn_add_half, turn_add_half, neg_neg]

/-- A full turn does not change the distances. -/
theorem gapLog_add_one (s : ℝ) (i : Fin 3) (t : ℝ) : gapLog s i (t + 1) = gapLog s i t := by
  rw [gapLog, turn_add_one, gapLog]

/-- Half a turn later the forms have changed places. -/
theorem fallingForm_add_half (t : ℝ) :
    fallingForm (twistBeside s hs) (0, 2) (t + 1 / 2) =
      fallingForm (twistBeside s hs) (1, 2) t := by
  rw [fallingForm_twistBeside, fallingForm_twistBeside, turn_add_half]
  simp [besideRadius, besideAxis]

/-- The integral of the form of the chord between a turning strand and the third strand. -/
theorem setIntegral_fallingForm {i : Fin 3} (hi : i ≠ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ u in Ioo 0 t, fallingForm (twistBeside s hs) (i, 2) u = gapLog s i t - gapLog s i 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_gapLog hs hi x)
    (ContinuousOn.intervalIntegrable ?_)
  rw [uIcc_of_le ht.1]
  exact (continuousOn_fallingForm (falls_twistBeside hs) hi).mono (Icc_subset_Icc_right ht.2)

include hs in
/-- The logarithm of the distance is continuous. -/
theorem continuous_gapLog {i : Fin 3} (hi : i ≠ 2) : Continuous (gapLog s i) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_gapLog hs hi t).continuousAt

/-- The mean values of the logarithms of the two distances agree. -/
theorem integral_gapLog (s : ℝ) :
    ∫ t in (0 : ℝ)..1, gapLog s 0 t = ∫ t in (0 : ℝ)..1, gapLog s 1 t := by
  have h : Function.Periodic (gapLog s 1) 1 := gapLog_add_one s 1
  have h1 := h.intervalIntegral_add_eq (1 / 2) 0
  rw [zero_add, add_comm (1 / 2 : ℝ) 1] at h1
  rw [← h1]
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1) (gapLog s 1) (1 / 2)
  rw [zero_add] at h2
  rw [← h2]
  exact intervalIntegral.integral_congr fun t _ => ((gapLog_add_half s t).2).symm

/-- The iterated integral of a chord between the turning strands above a chord from one of them to
the third strand. -/
theorem fallingIntegral_zero_one {i : Fin 3} (hi : i ≠ 2) :
    fallingIntegral (twistBeside s hs) ![(0, 1), (i, 2)] =
      -(2 * Real.pi * Complex.I) * ((∫ t in (0 : ℝ)..1, gapLog s i t) - gapLog s i 0) := by
  rw [fallingIntegral_two (falls_twistBeside hs) (by decide) hi]
  have h : ∀ t ∈ Ioo (0 : ℝ) 1, fallingForm (twistBeside s hs) (0, 1) t *
      ∫ u in Ioo 0 t, fallingForm (twistBeside s hs) (i, 2) u =
      -(2 * Real.pi * Complex.I) * (gapLog s i t - gapLog s i 0) := fun t ht => by
    rw [fallingForm_zero_one, setIntegral_fallingForm hs hi (Ioo_subset_Icc_self ht)]
  refine (setIntegral_congr_fun measurableSet_Ioo h).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((continuous_gapLog hs hi).intervalIntegrable _ _) intervalIntegrable_const]
  simp

/-- The iterated integral of two chords that end on the third strand. -/
theorem fallingIntegral_zero_two :
    fallingIntegral (twistBeside s hs) ![(0, 2), (1, 2)] = 0 := by
  set F := fallingForm (twistBeside s hs) with hF
  have hi {i : Fin 3} (h : i ≠ 2) : IntervalIntegrable (F (i, 2)) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_fallingForm (falls_twistBeside hs) h)
  have hc {i : Fin 3} (h : i ≠ 2) : Continuous (gapLog s i) := continuous_gapLog hs h
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hp (i : Fin 3) : gapLog s i 1 = gapLog s i 0 := by
    rw [← zero_add (1 : ℝ), gapLog_add_one]
  -- both summands of the integration by parts have one value
  have h1 : ∫ t in (0 : ℝ)..1, gapLog s 0 t * F (1, 2) t =
      ∫ t in (0 : ℝ)..1, F (0, 2) t * gapLog s 1 t := by
    have h : Function.Periodic (fun t => F (0, 2) t * gapLog s 1 t) 1 := fun t => by
      simp only [gapLog_add_one, hF, fallingForm_twistBeside, turn_add_one]
    have h1 := h.intervalIntegral_add_eq (1 / 2) 0
    rw [zero_add, add_comm (1 / 2 : ℝ) 1] at h1
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
      (fun t => F (0, 2) t * gapLog s 1 t) (1 / 2)
    rw [zero_add] at h2
    rw [← h1, ← h2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [(gapLog_add_half s t).2, hF, fallingForm_add_half]
    exact mul_comm _ _
  have h2 := intervalIntegral.integral_deriv_mul_eq_sub (fun t _ => hasDerivAt_gapLog hs h02 t)
    (fun t _ => hasDerivAt_gapLog hs h12 t) (hi h02) (hi h12)
  rw [intervalIntegral.integral_add ((hi h02).mul_continuousOn (hc h12).continuousOn)
    ((hi h12).continuousOn_mul (hc h02).continuousOn), h1, hp, hp, sub_self, ← two_mul] at h2
  have h3 := setIntegral_fallingForm hs h02 (right_mem_Icc.2 zero_le_one)
  rw [hp, sub_self, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    at h3
  have h : ∀ t ∈ Ioo (0 : ℝ) 1, F (0, 2) t * ∫ u in Ioo 0 t, F (1, 2) u =
      F (0, 2) t * gapLog s 1 t - F (0, 2) t * gapLog s 1 0 := fun t ht => by
    rw [setIntegral_fallingForm hs h12 (Ioo_subset_Icc_self ht), mul_sub]
  rw [fallingIntegral_two (falls_twistBeside hs) h02 h12]
  refine (setIntegral_congr_fun measurableSet_Ioo h).trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub ((hi h02).mul_continuousOn (hc h12).continuousOn)
      ((hi h02).mul_const _), intervalIntegral.integral_mul_const, h3, zero_mul, sub_zero]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The first term of the integral over the chords does not depend on the place of the third
strand. -/
theorem unframedTerm_one_twistBeside :
    unframedTerm (twistBeside s hs) 1 = -ofFeet (chordsWord ![((0 : Fin 3), (1 : Fin 3))]) := by
  have h3 : (Finset.univ.filter fun a : Fin 3 × Fin 3 => a.1 < a.2) = {(0, 1), (0, 2), (1, 2)} := by
    decide
  have h1 : ∫ t in Ioo 0 (twistBeside s hs).height, fallingForm (twistBeside s hs) (0, 1) t =
      -(2 * Real.pi * Complex.I) := by
    simp only [fallingForm_zero_one]
    change ∫ t in Ioo (0 : ℝ) 1, _ = _
    simp
  have h2 {i : Fin 3} (hi : i ≠ 2) :
      ∫ t in Ioo 0 (twistBeside s hs).height, fallingForm (twistBeside s hs) (i, 2) t = 0 := by
    refine (setIntegral_fallingForm hs hi (right_mem_Icc.2 zero_le_one)).trans ?_
    rw [← zero_add (1 : ℝ), gapLog_add_one, sub_self]
  rw [unframedTerm_one_of_falls (falls_twistBeside hs), h3, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2 (by decide), h2 (by decide),
    zero_smul, zero_smul, add_zero, add_zero, smul_smul, mul_neg, inv_mul_cancel₀
      Complex.two_pi_I_ne_zero, neg_one_smul]

/-- **The second term** of the integral over the chords depends on the place of the third strand. -/
theorem so3Strands_unframedTerm_two_twistBeside :
    Jacobi.so3Strands ℂ ![1, 1, 2] ![2, 0, 0] (unframedTerm (twistBeside s hs) 2) =
      (2 * Real.pi * Complex.I)⁻¹ * Real.log ((s - 3 / 8) / (s - 1 / 8)) := by
  have h := Complex.two_pi_I_ne_zero
  have h0 : turn 0 = 1 := by simp [turn]
  have h1 : 0 < s - 3 / 8 := sub_pos.2 hs.1
  have hl0 : gapLog s 0 0 = Real.log (s - 1 / 8) := by
    rw [gapLog, h0, Complex.ofReal_log (by linarith)]
    congr 1
    simp [besideRadius]
    ring
  have hl1 : gapLog s 1 0 = Real.log (s - 3 / 8) := by
    rw [gapLog, h0, Complex.ofReal_log h1.le]
    congr 1
    simp [besideRadius]
    ring
  rw [so3Strands_unframedTerm_two_of_falls (falls_twistBeside hs), fallingIntegral_zero_two,
    fallingIntegral_zero_one hs (by decide), fallingIntegral_zero_one hs (by decide),
    integral_gapLog, hl0, hl1, Real.log_div h1.ne' (by linarith)]
  push_cast
  field_simp
  ring

/-- The terms of the Kontsevich integral of the strands. -/
theorem component_stringLinkIntegral_twistBeside (d : ℕ) :
    GradedCompletion.component _ d (stringLinkIntegral (twistBeside s hs) 0) =
      unframedTerm (twistBeside s hs) d := by
  rw [GradedCompletion.component_apply, coeff_stringLinkIntegral, term_eq_unframedTerm fun i =>
    numMaxima_eq_zero_of_deriv_ne_zero fun t => ?_]
  have h := (((hasDerivAt_id' t).const_sub 1).const_mul (1 : ℝ)).deriv
  exact h.trans_ne (by norm_num)

/-- **The logarithm of the integral over the chords depends on the places of the ends.** When the
ends of the third strand slide, its term of degree two changes. -/
theorem component_two_log_stringLinkIntegral_twistBeside_ne {s' : ℝ} (hs' : s' ∈ Ioo (3 / 8 : ℝ) 1)
    (hne : s ≠ s') :
    GradedCompletion.component _ 2
        (GradedCompletion.log (stringLinkIntegral (twistBeside s hs) 0)) ≠
      GradedCompletion.component _ 2
        (GradedCompletion.log (stringLinkIntegral (twistBeside s' hs') 0)) := by
  intro h
  rw [GradedCompletion.component_two_log (component_zero_stringLinkIntegral _ _),
    GradedCompletion.component_two_log (component_zero_stringLinkIntegral _ _)] at h
  simp only [component_stringLinkIntegral_twistBeside, unframedTerm_one_twistBeside] at h
  have h1 := congrArg (Jacobi.so3Strands ℂ ![1, 1, 2] ![2, 0, 0]) (sub_left_injective h)
  rw [so3Strands_unframedTerm_two_twistBeside, so3Strands_unframedTerm_two_twistBeside] at h1
  have h2 := Complex.ofReal_injective (mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero) h1)
  have p1 : 0 < s - 3 / 8 := sub_pos.2 hs.1
  have p2 : 0 < s' - 3 / 8 := sub_pos.2 hs'.1
  have p3 : 0 < s - 1 / 8 := by linarith
  have p4 : 0 < s' - 1 / 8 := by linarith
  have h3 := Real.log_injOn_pos (div_pos p1 p3) (div_pos p2 p4) h2
  rw [div_eq_div_iff p3.ne' p4.ne'] at h3
  exact hne (by linarith)

end ComparisonTheorems.StringLinkLog

end
