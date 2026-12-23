/-
The coordinates of the middle corner of the triangle up to the edges.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The middle corner of the triangle

The coordinates of the middle corner identify, up to the edges, the half strip `τ < 0` with the
triangle left of the line `s = 1/2`.  The origin is the time `-∞`.

## Main results

* `FarFloer.Signs.contDiffOn_cornerPoint`, `FarFloer.Signs.contDiffOn_cornerCoordinate`: both
  changes of coordinates are smooth.
* `FarFloer.Signs.cornerPoint_mem`, `FarFloer.Signs.cornerCoordinate_mem`,
  `FarFloer.Signs.cornerPoint_cornerCoordinate`: they are inverse bijections.
* `FarFloer.Signs.hasFDerivAt_cornerPoint`: the derivative.
* `FarFloer.Signs.exists_cornerCoordinate_lt`: points near the origin have early times.
-/

open scoped ContDiff Topology
open Set HeegaardFloer Complex
open FarFloer.ContactIndependence (triangleStrip halfPlanePoint cornerPoint cornerCoordinate
  cornerDerivative one_lt_norm_halfPlanePoint norm_halfPlanePoint halfPlanePoint_equivRealProd
  halfPlanePoint_cornerPoint)

noncomputable section

namespace FarFloer.Signs

/-- The half plane point is smooth. -/
theorem contDiff_halfPlanePoint : ContDiff ℝ ∞ halfPlanePoint :=
  (contDiff_const.mul ((ofRealCLM.contDiff.comp contDiff_fst).add
    (contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_snd)))).cexp

/-- The half plane point of the strip lies in the closed upper half plane. -/
theorem halfPlanePoint_im_nonneg {q : ℝ × ℝ} (hq : q ∈ strip) : 0 ≤ (halfPlanePoint q).im := by
  rw [halfPlanePoint, exp_im]
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
    nlinarith [Real.pi_pos, hq.1.1, hq.1.2]

/-- At negative times the quotient lies in the right half plane. -/
theorem re_cornerQuotient_pos {q : ℝ × ℝ} (hq : q.2 < 0) :
    0 < ((halfPlanePoint q - 1) / (halfPlanePoint q + 1)).re := by
  rw [div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 (ContactIndependence.add_one_ne_zero hq))
  have h : 1 < normSq (halfPlanePoint q) := by
    rw [normSq_eq_norm_sq]
    nlinarith [one_lt_norm_halfPlanePoint hq]
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
  rw [normSq_apply] at h
  linarith

/-- The change of coordinates is smooth at negative times, across the edges too. -/
theorem contDiffOn_cornerPoint : ContDiffOn ℝ ∞ cornerPoint {q : ℝ × ℝ | q.2 < 0} := by
  intro q hq
  have hw := contDiff_halfPlanePoint
  have hd : ContDiffAt ℝ ∞ (fun q => (halfPlanePoint q - 1) / (halfPlanePoint q + 1)) q :=
    (hw.contDiffAt.sub contDiffAt_const).mul
      ((hw.contDiffAt.add contDiffAt_const).inv (ContactIndependence.add_one_ne_zero hq))
  have hl := ((contDiffAt_log (n := ∞) (Or.inl (re_cornerQuotient_pos hq))).restrict_scalars
    ℝ).comp q hd
  exact (equivRealProdCLM.contDiff.contDiffAt.comp q
    (hl.div_const (I * Real.pi))).contDiffWithinAt

/-- The abscissa of a logarithm in units of `i π`. -/
theorem fst_equivRealProd_log (z : ℂ) :
    (equivRealProd (log z / (I * Real.pi))).1 = arg z / Real.pi := by
  simp [equivRealProd_apply, div_re, normSq_apply, log_im]
  field_simp

/-- The ordinate of a logarithm in units of `i π`. -/
theorem snd_equivRealProd_log (z : ℂ) :
    (equivRealProd (log z / (I * Real.pi))).2 = -(Real.log ‖z‖ / Real.pi) := by
  simp [equivRealProd_apply, div_im, normSq_apply, log_re]
  field_simp

/-- The half strip of negative times goes to the triangle left of the middle line. -/
theorem cornerPoint_mem {q : ℝ × ℝ} (hs : q ∈ strip) (hq : q.2 < 0) :
    cornerPoint q ∈ triangleStrip ∧ (cornerPoint q).1 < 1 / 2 := by
  set z := (halfPlanePoint q - 1) / (halfPlanePoint q + 1) with hz
  have hre : 0 < z.re := re_cornerQuotient_pos hq
  have him : 0 ≤ z.im := by
    rw [hz, div_im, ← sub_div]
    refine div_nonneg ?_ (normSq_nonneg _)
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, sub_zero, add_zero]
    nlinarith [halfPlanePoint_im_nonneg hs]
  have h0 : 0 ≤ arg z := arg_nonneg_iff.2 him
  have h1 : arg z < Real.pi / 2 := arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have e : (cornerPoint q).1 = arg z / Real.pi := fst_equivRealProd_log z
  refine ⟨⟨⟨⟨by rw [e]; positivity, ?_⟩, mem_univ _⟩, fun h => ?_⟩, ?_⟩
  · rw [e, div_le_one Real.pi_pos]
    linarith [Real.pi_pos]
  · have h' := halfPlanePoint_cornerPoint hq
    rw [mem_singleton_iff.1 h, show halfPlanePoint (0 : ℝ × ℝ) = 1 by simp [halfPlanePoint],
      eq_div_iff (ContactIndependence.add_one_ne_zero hq), one_mul] at h'
    exact two_ne_zero (α := ℂ) (by linear_combination h')
  · rw [e, div_lt_iff₀ Real.pi_pos]
    linarith

/-- Of the triangle left of the middle line the half plane point is not one and has positive real
part. -/
theorem halfPlanePoint_left {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hs : p.1 < 1 / 2) :
    1 - halfPlanePoint p ≠ 0 ∧ 0 < (halfPlanePoint p).re := by
  refine ⟨fun h => hp.2 ?_, ?_⟩
  · have h1 := norm_halfPlanePoint p
    rw [← sub_eq_zero.1 h, norm_one] at h1
    have ht : p.2 = 0 := by
      have := (Real.exp_eq_one_iff _).1 h1.symm
      simpa [Real.pi_ne_zero] using this
    have h2 := congrArg re (sub_eq_zero.1 h).symm
    rw [halfPlanePoint, exp_re] at h2
    simp [ht] at h2
    have hs0 : Real.pi * p.1 = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by nlinarith [Real.pi_pos, hp.1.1.1]) (by nlinarith [Real.pi_pos])).1 h2
    exact mem_singleton_iff.2 (Prod.ext (by simpa [Real.pi_ne_zero] using hs0) ht)
  · rw [halfPlanePoint, exp_re]
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, add_re, add_im]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos, hp.1.1.1]

/-- Off the point minus one the inverse quotient of a point of the triangle lies in the closed
upper half plane. -/
theorem im_inverseQuotient_nonneg {p : ℝ × ℝ} (hp : p ∈ strip) :
    0 ≤ ((1 + halfPlanePoint p) / (1 - halfPlanePoint p)).im := by
  rw [div_im, ← sub_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im, zero_sub, zero_add]
  nlinarith [halfPlanePoint_im_nonneg hp]

/-- The inverse change of coordinates left of the middle line has negative times. -/
theorem cornerCoordinate_mem {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hs : p.1 < 1 / 2) :
    cornerCoordinate p ∈ strip ∧ (cornerCoordinate p).2 < 0 := by
  obtain ⟨h1, hre⟩ := halfPlanePoint_left hp hs
  set z := (1 + halfPlanePoint p) / (1 - halfPlanePoint p) with hz
  have e1 : (cornerCoordinate p).1 = arg z / Real.pi := fst_equivRealProd_log z
  have e2 : (cornerCoordinate p).2 = -(Real.log ‖z‖ / Real.pi) := snd_equivRealProd_log z
  refine ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
  · rw [e1]
    exact div_nonneg (arg_nonneg_iff.2 (im_inverseQuotient_nonneg hp.1)) Real.pi_pos.le
  · rw [e1, div_le_one Real.pi_pos]
    exact arg_le_pi _
  · rw [e2, neg_lt_zero]
    refine div_pos (Real.log_pos ?_) Real.pi_pos
    rw [hz, norm_div, one_lt_div (norm_pos_iff.2 h1)]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]
    nlinarith

/-- Left of the middle line the changes of coordinates are inverse. -/
theorem cornerPoint_cornerCoordinate {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hs : p.1 < 1 / 2) :
    cornerPoint (cornerCoordinate p) = p := by
  obtain ⟨h1, hre⟩ := halfPlanePoint_left hp hs
  have hz : (1 + halfPlanePoint p) / (1 - halfPlanePoint p) ≠ 0 := div_ne_zero (fun h => by
    have h' := congrArg re h
    simp at h'
    linarith) h1
  have hw : halfPlanePoint (cornerCoordinate p) =
      (1 + halfPlanePoint p) / (1 - halfPlanePoint p) := by
    rw [cornerCoordinate, halfPlanePoint_equivRealProd,
      mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
    exact exp_log hz
  have e : ((1 + halfPlanePoint p) / (1 - halfPlanePoint p) - 1) /
      ((1 + halfPlanePoint p) / (1 - halfPlanePoint p) + 1) = halfPlanePoint p := by
    rw [div_sub_one h1, div_add_one h1, div_div_div_cancel_right₀ h1]
    ring
  rw [cornerPoint, hw, e, halfPlanePoint, log_exp (by simp; nlinarith [Real.pi_pos, hp.1.1.1])
    (by simp; nlinarith [Real.pi_pos]),
    mul_div_cancel_left₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))]
  simp [equivRealProd_apply]

/-- On the closed upper half plane without zero the logarithm is that of the point turned back to
the right half plane, plus a quarter turn. -/
theorem log_eq_log_rotated {z : ℂ} (hz : 0 ≤ z.im) (hne : z ≠ 0) :
    log z = log (-I * z) + Real.pi / 2 * I := by
  have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-I * z).re by simpa using hz))
  have h := log_exp (x := log (-I * z) + Real.pi / 2 * I)
    (by simp [log_im] at harg ⊢; linarith [Real.pi_pos, harg.1])
    (by simp [log_im] at harg ⊢; linarith [Real.pi_pos, harg.2])
  rwa [exp_add, exp_log (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hne), exp_pi_div_two_mul_I,
    show -I * z * I = z by linear_combination (-z) * I_mul_I] at h

/-- The inverse change of coordinates is smooth left of the middle line, up to the edges. -/
theorem contDiffOn_cornerCoordinate :
    ContDiffOn ℝ ∞ cornerCoordinate (triangleStrip ∩ {p | p.1 < 1 / 2}) := by
  intro p hp
  obtain ⟨h1, hre⟩ := halfPlanePoint_left hp.1 hp.2
  have hw := contDiff_halfPlanePoint
  set Z : ℝ × ℝ → ℂ := fun p => (1 + halfPlanePoint p) / (1 - halfPlanePoint p)
  have hZ : ContDiffAt ℝ ∞ (fun a => -I * Z a) p := contDiffAt_const.mul
    ((contDiffAt_const.add hw.contDiffAt).mul ((contDiffAt_const.sub hw.contDiffAt).inv h1))
  have hZ0 : Z p ≠ 0 := div_ne_zero (fun h => by
    have h' := congrArg re h
    simp at h'
    linarith) h1
  have hslit : -I * Z p ∈ slitPlane := by
    rcases (im_inverseQuotient_nonneg hp.1.1).lt_or_eq with h | h
    · exact Or.inl (by simpa [Z] using h)
    · refine Or.inr fun h0 => hZ0 (Complex.ext ?_ h.symm)
      simpa [Z] using h0
  set g : ℝ × ℝ → ℝ × ℝ := fun a =>
    equivRealProdCLM ((log (-I * Z a) + Real.pi / 2 * I) / (I * Real.pi))
  have hg : ContDiffAt ℝ ∞ g p := equivRealProdCLM.contDiff.contDiffAt.comp p
    (((((contDiffAt_log (n := ∞) hslit).restrict_scalars ℝ).comp p hZ).add
      contDiffAt_const).div_const _)
  have key : ∀ a ∈ triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2}, cornerCoordinate a = g a := by
    intro a ha
    obtain ⟨a1, are⟩ := halfPlanePoint_left ha.1 ha.2
    have ane : Z a ≠ 0 := div_ne_zero (fun h => by
      have h' := congrArg re h
      simp at h'
      linarith) a1
    show equivRealProd (log (Z a) / (I * Real.pi)) = _
    rw [show log (Z a) = log (-I * Z a) + Real.pi / 2 * I from
      log_eq_log_rotated (im_inverseQuotient_nonneg ha.1.1) ane]
    rfl
  exact hg.contDiffWithinAt.congr key (key p hp)

/-- The derivative of the change of coordinates is the multiplication by `cornerDerivative`. -/
theorem hasFDerivAt_cornerPoint {q : ℝ × ℝ} (hq : q.2 < 0) :
    HasFDerivAt cornerPoint
      (equivRealProdCLM.toContinuousLinearMap.comp
        ((((ContinuousLinearMap.id ℂ ℂ).smulRight (cornerDerivative q)).restrictScalars ℝ).comp
          equivRealProdCLM.symm.toContinuousLinearMap)) q := by
  set z := equivRealProdCLM.symm q with hz
  have ez : equivRealProd z = q := equivRealProdCLM.apply_symm_apply q
  have hw : HasDerivAt (fun z => halfPlanePoint (equivRealProd z))
      (halfPlanePoint q * (I * Real.pi)) z := by
    have h := ((hasDerivAt_id z).const_mul (I * (Real.pi : ℂ))).cexp
    rw [show (fun z => halfPlanePoint (equivRealProd z)) = fun z => exp (I * Real.pi * z) from
      funext halfPlanePoint_equivRealProd, ← ez, halfPlanePoint_equivRealProd]
    exact h.congr_deriv (by simp)
  have hp := ContactIndependence.add_one_ne_zero hq
  have hd : HasDerivAt (fun z => equivRealProd.symm (cornerPoint (equivRealProd z)))
      (cornerDerivative q) z := by
    simp only [cornerPoint, Equiv.symm_apply_apply]
    refine ((((hw.sub_const 1).div (hw.add_const 1) (by rwa [ez])).clog
      (by rw [Pi.div_apply, ez]; exact Or.inl (re_cornerQuotient_pos hq))).div_const
        (I * Real.pi)).congr_deriv ?_
    have hsq : halfPlanePoint q ^ 2 - 1 ≠ 0 := by
      rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
      exact mul_ne_zero (ContactIndependence.sub_one_ne_zero hq) hp
    have hip : I * (Real.pi : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    have hm := ContactIndependence.sub_one_ne_zero hq
    rw [cornerDerivative, Pi.div_apply, ez]
    field_simp
    ring
  refine ((equivRealProdCLM.toContinuousLinearMap.hasFDerivAt).comp
    (f := fun q => (fun z => equivRealProd.symm (cornerPoint (equivRealProd z)))
      (equivRealProdCLM.symm q)) q
    ((hd.hasFDerivAt.restrictScalars ℝ).comp (f := equivRealProdCLM.symm) q
      equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a => ?_)
  show cornerPoint a = equivRealProd (equivRealProd.symm (cornerPoint (equivRealProd
    (equivRealProd.symm a))))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- At negative times the derivative of the change of coordinates does not vanish. -/
theorem cornerDerivative_ne_zero {q : ℝ × ℝ} (hq : q.2 < 0) : cornerDerivative q ≠ 0 := by
  refine div_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) ?_
  rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  exact mul_ne_zero (ContactIndependence.sub_one_ne_zero hq)
    (ContactIndependence.add_one_ne_zero hq)

/-- That derivative is smooth. -/
theorem contDiffOn_cornerDerivative : ContDiffOn ℝ ∞ cornerDerivative {q : ℝ × ℝ | q.2 < 0} := by
  intro q hq
  have hw := contDiff_halfPlanePoint.contDiffAt (x := q)
  refine ((contDiffAt_const.mul hw).mul
    (((hw.pow 2).sub contDiffAt_const).inv ?_)).contDiffWithinAt
  rw [show halfPlanePoint q ^ 2 - 1 = (halfPlanePoint q - 1) * (halfPlanePoint q + 1) by ring]
  exact mul_ne_zero (ContactIndependence.sub_one_ne_zero hq)
    (ContactIndependence.add_one_ne_zero hq)

/-- Points near the origin have early times. -/
theorem exists_cornerCoordinate_lt (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p ∈ triangleStrip, ‖p‖ < ε →
      (cornerCoordinate p).2 < -R := by
  have hf : ContinuousAt (fun p : ℝ × ℝ => ‖(1 - halfPlanePoint p) / (1 + halfPlanePoint p)‖)
      0 := by
    have hw : Continuous halfPlanePoint := contDiff_halfPlanePoint.continuous
    exact ((continuousAt_const.sub hw.continuousAt).div (continuousAt_const.add hw.continuousAt)
      (by simp [halfPlanePoint])).norm
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf (Real.exp (-(Real.pi * R))) (Real.exp_pos _)
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun p hp hn => ?_⟩
  have hs : p.1 < 1 / 2 := by
    have := (le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)
    linarith [min_le_right δ (1 / 4 : ℝ)]
  obtain ⟨h1, hre⟩ := halfPlanePoint_left hp hs
  have h2 : (1 : ℂ) + halfPlanePoint p ≠ 0 := fun h => by
    have h' := congrArg re h
    simp at h'
    linarith
  have h := hδf (x := p) (by
    rw [dist_zero_right]
    exact hn.trans_le (min_le_left _ _))
  rw [show halfPlanePoint (0 : ℝ × ℝ) = 1 by simp [halfPlanePoint], sub_self, zero_div, norm_zero,
    dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at h
  have e : (cornerCoordinate p).2 =
      Real.log ‖(1 - halfPlanePoint p) / (1 + halfPlanePoint p)‖ / Real.pi := by
    rw [cornerCoordinate, snd_equivRealProd_log, ← neg_div, ← Real.log_inv, ← norm_inv, inv_div]
  rw [e, div_lt_iff₀ Real.pi_pos]
  have hpos : 0 < ‖(1 - halfPlanePoint p) / (1 + halfPlanePoint p)‖ :=
    norm_pos_iff.2 (div_ne_zero h1 h2)
  have := Real.log_lt_log hpos h
  rw [Real.log_exp] at this
  linarith

end FarFloer.Signs
