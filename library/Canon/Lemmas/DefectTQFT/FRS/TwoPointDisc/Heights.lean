/-
The heights along the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Apart

/-!
# The heights along the two-point drawing

The height of the loop grows with the sine of the direction, so the arc around the back turns at
the lowest and at the highest point only, the arc between the squares and the upper leg do not
turn and the lower leg turns once; all turns are nondegenerate.

## Main definitions

* `DefectTQFT.TwoPointDisc.loopHeight`: the height of the loop over the sine of the direction.

## Main results

* `DefectTQFT.TwoPointDisc.fst_lt_of_snd_eq`: at one height further out is further right.
* `DefectTQFT.TwoPointDisc.exists_profile`: where the strokes rise and fall.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The height of the loop in the directions of sine `σ`. -/
def loopHeight (σ : ℝ) : ℝ := σ * √(loopSq (σ ^ 2))

theorem snd_polarPt_zero (t : ℝ) : (polarPt 0 t).2 = loopHeight (sin t) := by
  simp [polarPt, radial, radiusSq, loopHeight, mul_comm]

/-- Along a quarter of the loop the squared height has positive speed, the end included. -/
theorem gauge_sub_mul_deriv_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < gauge u - u * deriv gauge u := by
  have hd : deriv gauge u = -400 + 90 * deriv bulge u := by
    have h := ((((hasDerivAt_id u).const_sub 1).const_mul 400).add
      (((contDiff_bulge.differentiable (by simp)) u).hasDerivAt.const_mul 90)).deriv
    simp only [mul_neg, mul_one] at h
    exact h
  have h1 : gauge u = 400 * (1 - u) + 90 * bulge u := rfl
  rw [hd, h1]
  nlinarith [bulge_nonneg u, deriv_bulge_le u, hu.1, hu.2]

theorem sq_mem_of_mem {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) : σ ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg σ, by nlinarith [hσ.1, hσ.2]⟩

theorem contDiffAt_loopHeight {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) :
    ContDiffAt ℝ ∞ loopHeight σ :=
  contDiffAt_id.mul (ContDiffAt.sqrt
    ((contDiff_gauge.contDiffAt.comp σ (contDiffAt_id.pow 2)).inv
      (gauge_pos (sq_mem_of_mem hσ).2).ne')
    (loopSq_pos (sq_mem_of_mem hσ).2).ne')

theorem deriv_loopHeight_pos {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) : 0 < deriv loopHeight σ := by
  have hu := sq_mem_of_mem hσ
  set u := σ ^ 2 with hu'
  have hg := gauge_pos hu.2
  have hl := loopSq_pos hu.2
  have hd : HasDerivAt (fun x => loopSq (x ^ 2)) (-(deriv gauge u * (2 * σ)) / gauge u ^ 2) σ := by
    have h' : HasDerivAt (fun x => gauge (x ^ 2)) _ σ :=
      HasDerivAt.comp (h₂ := gauge) (h := fun x => x ^ 2) σ
        ((contDiff_gauge.differentiable (by simp)) (σ ^ 2)).hasDerivAt (hasDerivAt_pow 2 σ)
    have h := h'.fun_inv (show gauge (σ ^ 2) ≠ 0 from hg.ne')
    exact h.congr_deriv (by simp [hu'])
  have hh : HasDerivAt loopHeight ((gauge u - u * deriv gauge u) / gauge u ^ 2 / √(loopSq u))
      σ := by
    refine ((hasDerivAt_id σ).mul (hd.sqrt hl.ne')).congr_deriv ?_
    have hs := sqrt_pos.2 hl
    have key : ∀ X : ℝ, σ * (X / (2 * √(loopSq u))) * √(loopSq u) = σ * X / 2 := fun X => by
      field_simp
    simp only [id, one_mul, ← hu']
    rw [eq_div_iff hs.ne', add_mul, mul_self_sqrt hl.le, key, loopSq]
    field_simp
    rw [hu']
    ring
  rw [hh.deriv]
  exact div_pos (div_pos (gauge_sub_mul_deriv_pos hu) (by positivity)) (sqrt_pos.2 hl)

theorem one_tenth_lt_loopHeight : 1 / 10 < loopHeight 1 := by
  have h : (1 / 90 : ℝ) ≤ loopSq 1 := by
    rw [loopSq, le_inv_comm₀ (by norm_num) (gauge_pos le_rfl)]
    have := bulge_le_one 1
    norm_num [gauge]
    linarith
  rw [loopHeight, one_mul, one_pow]
  exact (lt_sqrt (by norm_num)).2 (lt_of_lt_of_le (by norm_num) h)

/-- The sine squared of a point at the height `y` falls with the parameter. -/
theorem sq_fst_lt_of_snd_eq {δ δ' t t' : ℝ} (h : 0 ≤ δ) (hlt : δ < δ') (h' : δ' ≤ 1)
    (hy : (polarPt δ t).2 = (polarPt δ' t').2) (hne : (polarPt δ t).2 ≠ 0) :
    (polarPt δ t).1 ^ 2 < (polarPt δ' t').1 ^ 2 := by
  have hu := sin_sq_mem t
  have hu' := sin_sq_mem t'
  have hR := radiusSq_pos_of_nonneg h hu
  have hR' := radiusSq_pos_of_nonneg (h.trans hlt.le) hu'
  set u := sin t ^ 2
  set u' := sin t' ^ 2
  have ey : ∀ {d a : ℝ}, 0 < radiusSq d (sin a ^ 2) →
      (polarPt d a).2 ^ 2 = radiusSq d (sin a ^ 2) * sin a ^ 2 ∧
        (polarPt d a).1 ^ 2 = radiusSq d (sin a ^ 2) * (1 - sin a ^ 2) := fun {d a} hd => by
    constructor
    · show (√(radiusSq d (sin a ^ 2)) * sin a) ^ 2 = _
      rw [mul_pow, sq_sqrt hd.le]
    · show (√(radiusSq d (sin a ^ 2)) * cos a) ^ 2 = _
      rw [mul_pow, sq_sqrt hd.le, cos_sq']
  obtain ⟨ey1, ex1⟩ := ey hR
  obtain ⟨ey2, ex2⟩ := ey hR'
  have hsq : radiusSq δ u * u = radiusSq δ' u' * u' := by rw [← ey1, ← ey2, hy]
  have hu0 : 0 < u := by
    refine hu.1.lt_of_ne fun h0 => hne ?_
    have : (polarPt δ t).2 ^ 2 = 0 := ey1.trans (mul_eq_zero_of_right _ h0.symm)
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have hlt' : u' < u := by
    by_contra hc
    push Not at hc
    have hG : u * loopSq u ≤ u' * loopSq u' :=
      strictMonoOn_mul_loopSq.monotoneOn hu hu' hc
    have hl : u * loopSq u < u := by nlinarith [loopSq_le hu.2]
    unfold radiusSq at hsq
    nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ δ' by linarith),
      mul_le_mul_of_nonneg_left hG (sub_nonneg.2 h'),
      mul_pos (sub_pos.2 hlt) (sub_pos.2 hl)]
  rw [ex1, ex2]
  nlinarith [mul_lt_mul_of_pos_left hlt' (mul_pos hR hR'), hsq, mul_pos hR hu0]

/-- **At one height the points further out are further to the right.** -/
theorem fst_lt_of_snd_eq {δ δ' t t' : ℝ} (h : 0 ≤ δ) (hlt : δ < δ') (h' : δ' ≤ 1)
    (hy : (polarPt δ t).2 = (polarPt δ' t').2) (hne : (polarPt δ t).2 ≠ 0)
    (hx : 0 ≤ (polarPt δ' t').1) : (polarPt δ t).1 < (polarPt δ' t').1 :=
  lt_of_abs_lt (abs_of_nonneg hx ▸ sq_lt_sq.1 (sq_fst_lt_of_snd_eq h hlt h' hy hne))

/-- The height along a stroke that starts at the parameter `capParam`. -/
def strokeHeight (i : Fin 4) (s : ℝ) : ℝ := (stroke capParam i s).2

theorem contDiff_strokeHeight (i : Fin 4) : ContDiff ℝ ∞ (strokeHeight i) :=
  (contDiff_stroke (by linarith [capParam_mem.1]) i).snd

theorem hasDerivAt_strokeHeight_arc (b : Bool) (s : ℝ) :
    HasDerivAt (fun s => (arcPt b s).2) (deriv loopHeight (sin (arcAngle b s)) *
      (cos (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1))) s := by
  simp only [arcPt, snd_polarPt_zero]
  exact HasDerivAt.comp (h₂ := loopHeight) (h := fun s => sin (arcAngle b s)) s
    ((contDiffAt_loopHeight (sin_mem_Icc _)).differentiableAt (by simp)).hasDerivAt
    (hasDerivAt_arcAngle b s).sin

theorem deriv_deriv_arc_ne_zero (b : Bool) {s : ℝ} (hc : cos (arcAngle b s) = 0) :
    deriv (deriv fun s => (arcPt b s).2) s ≠ 0 := by
  rw [show deriv (fun s => (arcPt b s).2) = fun s => deriv loopHeight (sin (arcAngle b s)) *
    (cos (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1)) from
      funext fun s => (hasDerivAt_strokeHeight_arc b s).deriv]
  have hA : DifferentiableAt ℝ (fun s => deriv loopHeight (sin (arcAngle b s))) s := by
    refine DifferentiableAt.comp (g := deriv loopHeight) (f := fun s => sin (arcAngle b s)) s ?_
      (hasDerivAt_arcAngle b s).sin.differentiableAt
    exact ((contDiffAt_loopHeight (sin_mem_Icc _)).derivWithin (m := 1)
        (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have hB : HasDerivAt (fun s => cos (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1))
      (-sin (arcAngle b s) * ((arcEnds b).2 - (arcEnds b).1) *
        ((arcEnds b).2 - (arcEnds b).1)) s :=
    (hasDerivAt_arcAngle b s).cos.mul_const _
  rw [(hA.hasDerivAt.fun_mul hB).deriv, hc, zero_mul, mul_zero, zero_add]
  have hs : sin (arcAngle b s) ≠ 0 := fun h => by
    simpa [h, hc] using sin_sq_add_cos_sq (arcAngle b s)
  exact mul_ne_zero (deriv_loopHeight_pos (sin_mem_Icc _)).ne' (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.2 hs) (sub_ne_zero.2 (arcEnds_lt b).ne))
    (sub_ne_zero.2 (arcEnds_lt b).ne))

/-- The parameter along a leg. -/
abbrev capLeg (b : Bool) : ℝ → ℝ := legParam capParam (attachParam (legSlope b))

theorem capLeg_mem (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capLeg b s ∈ Icc (attachParam (legSlope b)) capParam ∧ capLeg b s ∈ Ioc (0 : ℝ) 1 :=
  legParam_attach_mem ⟨capParam_mem.1.le, by linarith [capParam_mem.2]⟩ b hs

theorem hasDerivAt_strokeHeight_leg (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => (legPt capParam b s).2)
      (deriv (legHeight (legAngle b)) (capLeg b s) *
        (capLeg b s * log (attachParam (legSlope b) / capParam))) s :=
  ((contDiffAt_legHeight (contDiff_legAngle b)
    (Ioc_subset_Icc_self (capLeg_mem b hs).2)).differentiableAt (by simp)).hasDerivAt.comp s
      (hasDerivAt_legParam _ _ s)

theorem strictAnti_capLeg (b : Bool) : StrictAnti (capLeg b) :=
  strictAnti_legParam (attachParam_mem b).1
    (by linarith [(attachParam_mem b).2, capParam_mem.1])

theorem log_capLeg_neg (b : Bool) (s : ℝ) :
    capLeg b s * log (attachParam (legSlope b) / capParam) < 0 :=
  legParam_deriv_neg (attachParam_mem b).1
    (by linarith [(attachParam_mem b).2, capParam_mem.1]) s

/-- **Where the strokes rise and fall.** -/
theorem exists_profile : ∃ sU sA sB : ℝ,
    (0 < sU ∧ sU < 1) ∧ (0 < sA ∧ sA < sB ∧ sB < 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, deriv (strokeHeight 0) s < 0 ∧ deriv (strokeHeight 2) s < 0) ∧
    (∀ s ∈ Ico 0 sU, 0 < deriv (strokeHeight 1) s) ∧
    (∀ s ∈ Ioc sU 1, deriv (strokeHeight 1) s < 0) ∧
    (deriv (strokeHeight 1) sU = 0 ∧ deriv (deriv (strokeHeight 1)) sU ≠ 0 ∧
      strokeHeight 1 sU ∈ Ioo (1 / 200 : ℝ) (1 / 50)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ((s < sA ∨ sB < s) → deriv (strokeHeight 3) s < 0 ∧
        0 < (stroke capParam 3 s).1) ∧
      (sA < s ∧ s < sB → 0 < deriv (strokeHeight 3) s ∧ (stroke capParam 3 s).1 < 0)) ∧
    (deriv (strokeHeight 3) sA = 0 ∧ deriv (deriv (strokeHeight 3)) sA ≠ 0 ∧
      strokeHeight 3 sA = -loopHeight 1) ∧
    (deriv (strokeHeight 3) sB = 0 ∧ deriv (deriv (strokeHeight 3)) sB ≠ 0 ∧
      strokeHeight 3 sB = loopHeight 1) := by
  obtain ⟨δt, ht, hz, hnd, hup, hdown, -, hmax⟩ := exists_turn
  obtain ⟨a0, a1⟩ := attachParam_mem false
  have hc := capParam_mem
  obtain ⟨sU, hsU, hpU⟩ : ∃ sU ∈ Ioo (0 : ℝ) 1, capLeg false sU = δt := by
    refine intermediate_value_Ioo' zero_le_one (contDiff_legParam _ _).continuous.continuousOn ?_
    rw [legParam_one (by linarith [hc.1]) a0, legParam_zero]
    exact ⟨by linarith [ht.1], by linarith [ht.2, hc.1]⟩
  have h3 : arctan (13 / 10) < π / 2 ∧ -(π / 2) < arctan (-(1 / 10)) ∧
      0 < arctan (13 / 10) ∧ arctan (-(1 / 10)) < π / 2 :=
    ⟨arctan_lt_pi_div_two _, neg_pi_div_two_lt_arctan _, arctan_pos.2 (by norm_num),
      arctan_lt_pi_div_two _⟩
  set a := arctan (-(1 / 10)) with ha
  set c := arctan (13 / 10) with hc'
  have hw : c - 2 * π - a < 0 := by linarith [h3.1, h3.2.1, pi_pos]
  have hθ : ∀ s, arcAngle false s = a + (c - 2 * π - a) * s := fun s => rfl
  set sA := (-(π / 2) - a) / (c - 2 * π - a) with hA
  set sB := (-(3 * π / 2) - a) / (c - 2 * π - a) with hB
  have hθA : arcAngle false sA = -(π / 2) := by rw [hθ, hA, mul_div_cancel₀ _ hw.ne]; ring
  have hθB : arcAngle false sB = -(3 * π / 2) := by rw [hθ, hB, mul_div_cancel₀ _ hw.ne]; ring
  have hlt : ∀ s t, s < t ↔ arcAngle false t < arcAngle false s := fun s t => by
    rw [hθ, hθ]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hends : arcAngle false 0 = a ∧ arcAngle false 1 = c - 2 * π :=
    ⟨arcAngle_zero false, arcAngle_one false⟩
  have hder : ∀ s, deriv (strokeHeight 3) s = deriv loopHeight (sin (arcAngle false s)) *
      (cos (arcAngle false s) * (c - 2 * π - a)) := fun s =>
    (hasDerivAt_strokeHeight_arc false s).deriv
  have hx : ∀ s, (stroke capParam 3 s).1 =
      √(radiusSq 0 (sin (arcAngle false s) ^ 2)) * cos (arcAngle false s) := fun s => rfl
  have hr : ∀ s, 0 < √(radiusSq 0 (sin (arcAngle false s) ^ 2)) := fun s =>
    sqrt_pos.2 (radiusSq_pos_of_nonneg le_rfl (sin_sq_mem _))
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, (s < sA ∨ sB < s) → 0 < cos (arcAngle false s) := by
    rintro s hs (h | h)
    · refine cos_pos_of_mem_Ioo ⟨by linarith [(hlt s sA).1 h], ?_⟩
      rcases hs.1.lt_or_eq with h0 | h0
      · linarith [(hlt 0 s).1 h0, h3.2.2.2]
      · rw [← h0, hends.1]
        exact h3.2.2.2
    · rw [← cos_add_two_pi]
      refine cos_pos_of_mem_Ioo ⟨?_, by linarith [(hlt sB s).1 h]⟩
      rcases hs.2.lt_or_eq with h1 | h1
      · linarith [(hlt s 1).1 h1, h3.2.2.1, pi_pos]
      · rw [h1, hends.2]
        linarith [h3.2.2.1, pi_pos]
  have hnegc : ∀ s, sA < s ∧ s < sB → cos (arcAngle false s) < 0 := fun s hs => by
    have := cos_pos_of_mem_Ioo (x := arcAngle false s + π)
      ⟨by linarith [(hlt s sB).1 hs.2], by linarith [(hlt sA s).1 hs.1]⟩
    rw [cos_add_pi] at this
    linarith
  have hL : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (fun s => (legPt capParam b s).2) s = deriv (legHeight (legAngle b)) (capLeg b s) *
        (capLeg b s * log (attachParam (legSlope b) / capParam)) :=
    fun b s hs => (hasDerivAt_strokeHeight_leg b hs).deriv
  refine ⟨sU, sA, sB, ⟨hsU.1, hsU.2⟩, ⟨(hlt 0 sA).2 ?_, (hlt sA sB).2 ?_, (hlt sB 1).2 ?_⟩,
    fun s hs => ⟨?_, ?_⟩, fun s hs => ?_, fun s hs => ?_, ⟨?_, ?_, ?_, ?_⟩,
    fun s hs => ⟨fun h => ?_, fun h => ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hends.1, hθA]; exact h3.2.1
  · rw [hθA, hθB]; linarith [pi_pos]
  · rw [hθB, hends.2]; linarith [h3.1]
  · show deriv (fun s => (legPt capParam true s).2) s < 0
    rw [hL true s hs]
    exact mul_neg_of_pos_of_neg
      (deriv_legHeight_north_pos (Ioc_subset_Icc_self (capLeg_mem true hs).2))
      (log_capLeg_neg true s)
  · show deriv (fun s => (arcPt true s).2) s < 0
    rw [(hasDerivAt_strokeHeight_arc true s).deriv]
    refine mul_neg_of_pos_of_neg (deriv_loopHeight_pos (sin_mem_Icc _))
      (mul_neg_of_pos_of_neg ?_ (sub_neg.2 (arcEnds_lt true)))
    have hm := arcAngle_mem true hs
    simp only [arcEnds, if_true, mem_Icc] at hm
    exact cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_div_two_lt_arctan (1 / 10 : ℝ)],
      by linarith [arctan_lt_pi_div_two (11 / 10 : ℝ)]⟩
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2, hsU.2]⟩
    show 0 < deriv (fun s => (legPt capParam false s).2) s
    rw [hL false s hs']
    exact mul_pos_of_neg_of_neg (hdown _ ⟨hpU ▸ strictAnti_capLeg false hs.2,
      (capLeg_mem false hs').2.2⟩) (log_capLeg_neg false s)
  · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hsU.1], hs.2⟩
    show deriv (fun s => (legPt capParam false s).2) s < 0
    rw [hL false s hs']
    exact mul_neg_of_pos_of_neg (hup _ ⟨(capLeg_mem false hs').2.1.le,
      hpU ▸ strictAnti_capLeg false hs.1⟩) (log_capLeg_neg false s)
  · show deriv (fun s => (legPt capParam false s).2) sU = 0
    rw [hL false sU (Ioo_subset_Icc_self hsU), hpU]
    exact mul_eq_zero_of_left hz _
  · have hev : deriv (strokeHeight 1) =ᶠ[𝓝 sU] fun s =>
        deriv (legHeight southAngle) (capLeg false s) *
          (capLeg false s * log (attachParam (legSlope false) / capParam)) := by
      filter_upwards [Icc_mem_nhds hsU.1 hsU.2] with s hs using hL false s hs
    have hd1 : DifferentiableAt ℝ (deriv (legHeight southAngle)) (capLeg false sU) := by
      refine ((contDiffAt_legHeight contDiff_southAngle
        (Ioc_subset_Icc_self (capLeg_mem false (Ioo_subset_Icc_self hsU)).2)).derivWithin (m := 1)
          (by exact WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
    have hB' : DifferentiableAt ℝ
        (fun s => capLeg false s * log (attachParam (legSlope false) / capParam)) sU :=
      ((contDiff_legParam _ _).differentiable (by simp) _).mul_const _
    have hA' : HasDerivAt (fun s => deriv (legHeight southAngle) (capLeg false s)) _ sU :=
      hd1.hasDerivAt.comp sU (hasDerivAt_legParam _ _ sU)
    rw [hev.deriv_eq, (hA'.fun_mul hB'.hasDerivAt).deriv]
    rw [show deriv (legHeight southAngle) (capLeg false sU) = 0 by rw [hpU]; exact hz, zero_mul,
      add_zero]
    have hne := log_capLeg_neg false sU
    refine mul_ne_zero (mul_ne_zero ?_ hne.ne) hne.ne
    rw [hpU]
    exact hnd.ne
  · show 1 / 200 < legHeight southAngle (capLeg false sU)
    have h1 : legHeight southAngle (attachParam (legSlope false)) = 1 / 200 := by
      have := congrArg Prod.snd (legPt_one (L := capParam) (by linarith [hc.1]) false)
      rw [legPt, legParam_one (by linarith [hc.1]) a0] at this
      exact this.trans (by norm_num [legSlope])
    rw [hpU, ← h1]
    refine strictMonoOn_of_deriv_pos (convex_Icc (attachParam (legSlope false)) δt)
      (fun x hx => (contDiffAt_legHeight contDiff_southAngle
        ⟨by linarith [hx.1], by linarith [hx.2, ht.2]⟩).continuousAt.continuousWithinAt)
      (fun x hx => ?_) (left_mem_Icc.2 (by linarith [ht.1])) (right_mem_Icc.2 (by linarith [ht.1]))
      (by linarith [ht.1])
    rw [interior_Icc] at hx
    exact hup x ⟨by linarith [hx.1], hx.2⟩
  · show legHeight southAngle (capLeg false sU) < 1 / 50
    rwa [hpU]
  · refine ⟨?_, by rw [hx]; exact mul_pos (hr s) (hpos s hs h)⟩
    rw [hder]
    exact mul_neg_of_pos_of_neg (deriv_loopHeight_pos (sin_mem_Icc _))
      (mul_neg_of_pos_of_neg (hpos s hs h) hw)
  · refine ⟨?_, by rw [hx]; exact mul_neg_of_pos_of_neg (hr s) (hnegc s h)⟩
    rw [hder]
    exact mul_pos (deriv_loopHeight_pos (sin_mem_Icc _)) (mul_pos_of_neg_of_neg (hnegc s h) hw)
  · simp [hder, hθA]
  · exact deriv_deriv_arc_ne_zero false (by simp [hθA])
  · show (arcPt false sA).2 = _
    simp [arcPt, snd_polarPt_zero, hθA, loopHeight]
  · rw [hder, hθB, show -(3 * π / 2) = π / 2 - 2 * π by ring, cos_sub_two_pi, cos_pi_div_two]
    ring
  · refine deriv_deriv_arc_ne_zero false ?_
    rw [hθB, show -(3 * π / 2) = π / 2 - 2 * π by ring, cos_sub_two_pi, cos_pi_div_two]
  · show (arcPt false sB).2 = _
    rw [arcPt, snd_polarPt_zero, hθB, show -(3 * π / 2) = π / 2 - 2 * π by ring, sin_sub_two_pi,
      sin_pi_div_two]

end DefectTQFT.TwoPointDisc

end
