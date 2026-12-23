/-
The corner seen from a point next to a band.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Section

/-!
# The corners of the upper ball at a band

A band has four corners of white faces at its two state circles, named by the face, `true` for
`q > 0`, and the circle, `true` for `p = 1`.  A point next to the band that is not under the middle
leaf sees one of them: the face is given by its side of the middle leaf, the circle by its side of
the plane through the band, except near the undercrossing arc beside the state circles, where it
is that of the nearer circle.  The corners of the two ways round the undercrossing arc are
`(false, false)` and `(true, true)`.

## Main definitions

* `SkeinStructure.Guts.BoxLeaf.sideCorner`: the corner seen from a point.

## Main results

* `SkeinStructure.Guts.BoxLeaf.eventually_sideCorner`: where it is locally constant.
* `SkeinStructure.Guts.BoxLeaf.eventually_separated_band`,
  `SkeinStructure.Guts.BoxLeaf.eventually_separated_wall`: the values near band and walls.
-/

open Real Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open Classical in
/-- The corner `(face, circle)` seen from a point next to a band. -/
def sideCorner (h : ℝ → ℝ) (r c : ℝ) (P : ℝ × ℝ × ℝ) : Bool × Bool :=
  (decide (0 < sideGap h r c P),
    decide (if P.1 * (P.2.1 + P.1) < 0 ∧ 1 / 2 < |P.1| then 0 < P.1 else (sectionCoord h P).im < 0))

variable {h : ℝ → ℝ} {r c : ℝ} {P : ℝ × ℝ × ℝ} {p q z u : ℝ}

/-- The coordinate about the lower end of the band is continuous. -/
theorem continuous_sectionCoord (hh : IsHeight h c) : Continuous (sectionCoord h) := by
  have hc := hh.continuous
  have hden : Continuous fun Q : ℝ × ℝ × ℝ => (⟨Q.1, h Q.1⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hnum : Continuous fun Q : ℝ × ℝ × ℝ => (⟨Q.2.1 + Q.1, Q.2.2 + h Q.1⟩ : ℂ) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact hnum.div hden fun Q => hh.mk_ne_zero Q.1

/-- Off the plane of the band the opposite of the coordinate is off the slit. -/
theorem neg_sectionCoord_mem_slitPlane (him : (sectionCoord h P).im ≠ 0) :
    -sectionCoord h P ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (by simpa using him))

/-- Beside the line of the band the middle leaf is on the lower side. -/
theorem sideGap_sign_of_im (hh : IsHeight h c) (hp : P.1 ∈ Icc (-1 : ℝ) 1) :
    (P.1 ≤ 0 → (sectionCoord h P).im < 0 → 0 < sideGap h r c P) ∧
      (0 ≤ P.1 → 0 < (sectionCoord h P).im → sideGap h r c P < 0) := by
  refine ⟨fun hp0 him => ?_, fun hp0 him => ?_⟩
  · have ha : π < sectionAngle h P := by
      have h1 : 0 ≤ Complex.arg (-sectionCoord h P) :=
        Complex.arg_nonneg_iff.2 (by simpa using him.le)
      have h2 : Complex.arg (-sectionCoord h P) ≠ 0 := fun e =>
        him.ne (by simpa using (Complex.arg_eq_zero_iff.1 e).2)
      simp only [sectionAngle]
      linarith [lt_of_le_of_ne h1 (Ne.symm h2)]
    simp only [sideGap, sub_pos]
    exact lt_of_le_of_lt ((midAngle_sign hh hp _).1 hp0) ha
  · have ha : sectionAngle h P < π := by
      have := Complex.arg_neg_iff.2 (show (-sectionCoord h P).im < 0 by simpa using him)
      simp only [sectionAngle]
      linarith
    simp only [sideGap, sub_neg]
    exact lt_of_lt_of_le ha ((midAngle_sign hh hp _).2 hp0)

/-- Above the plane, away from the lower end, the middle leaf is under the point. -/
theorem sideGap_sign_of_pos (hh : IsHeight h c) (hr : r < outer) (hz : 0 < P.2.2)
    (hρ : outer ≤ ‖sectionCoord h P‖) :
    ((sectionCoord h P).im < 0 → 0 < sideGap h r c P) ∧
      (0 < (sectionCoord h P).im → sideGap h r c P < 0) := by
  have hsp := sectionPoint_sectionCoord hh P
  obtain ⟨p, q, z⟩ := P
  simp only at hsp hz hρ ⊢
  set α := sectionAngle h (p, q, z) with hα
  set ρ := ‖sectionCoord h (p, q, z)‖
  set v := α - downAngle (h p) p with hv
  rw [show α = downAngle (h p) p + v by simp [v], sectionPoint_down (hh.nonneg p) (hh.ne_zero p)]
    at hsp
  simp only [Prod.mk.injEq, true_and] at hsp
  have hcos : ¬ 0 ≤ cos v := fun hc => by
    nlinarith [hh.nonneg p, mul_nonneg (norm_nonneg (sectionCoord h (p, q, z)))
      (mul_nonneg (halfLength_pos (hh.ne_zero p)).le hc)]
  have hgap : sideGap h r c (p, q, z) = v - arcsin (outer * sin (tilt p 0) / ρ) := by
    rw [sideGap, midAngle, midWeight_of_le hr hρ, max_eq_left hρ, sub_self, zero_mul, one_mul,
      zero_add, ← hα, hv]
    ring
  have hd := neg_pi_div_two_le_arcsin (p / halfLength (h p) p)
  have hd' := arcsin_le_pi_div_two (p / halfLength (h p) p)
  have hs := neg_pi_div_two_le_arcsin (outer * sin (tilt p 0) / ρ)
  have hs' := arcsin_le_pi_div_two (outer * sin (tilt p 0) / ρ)
  rw [hgap, sub_pos, sub_neg]
  refine ⟨fun him => lt_of_not_ge fun hle => hcos ?_, fun him => lt_of_not_ge fun hle => hcos ?_⟩
  · refine cos_nonneg_of_mem_Icc ⟨?_, hle.trans hs'⟩
    have h1 : 0 ≤ Complex.arg (-sectionCoord h (p, q, z)) :=
      Complex.arg_nonneg_iff.2 (by simpa using him.le)
    simp only [v, hα, sectionAngle, downAngle]
    linarith
  · refine cos_nonneg_of_mem_Icc ⟨hs.trans hle, ?_⟩
    have := Complex.arg_neg_iff.2 (show (-sectionCoord h (p, q, z)).im < 0 by simpa using him)
    simp only [v, hα, sectionAngle, downAngle]
    linarith

/-- Where neither the gap nor the side vanishes the corner is locally constant. -/
theorem eventually_sideCorner (hh : IsHeight h c) (hr : r < outer)
    (hgap : sideGap h r c P ≠ 0) (him : (sectionCoord h P).im ≠ 0)
    (hturn : 0 < P.1 * (P.2.1 + P.1) ∨ |P.1| < 1 / 2 ∨
      (1 / 2 < |P.1| ∧ ((sectionCoord h P).im < 0 ↔ 0 < P.1))) :
    ∀ᶠ Q in 𝓝 P, sideCorner h r c Q = sideCorner h r c P := by
  classical
  have sign : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContinuousAt f P → f P ≠ 0 →
      ∀ᶠ Q in 𝓝 P, ((0 < f Q) ↔ (0 < f P)) ∧ (f Q < 0 ↔ f P < 0) := fun {f} hf h0 => by
    rcases lt_or_gt_of_ne h0 with h' | h'
    · filter_upwards [hf.eventually (eventually_lt_nhds h')] with Q hQ
      exact ⟨iff_of_false hQ.not_gt h'.not_gt, iff_of_true hQ h'⟩
    · filter_upwards [hf.eventually (eventually_gt_nhds h')] with Q hQ
      exact ⟨iff_of_true hQ h', iff_of_false hQ.not_gt h'.not_gt⟩
  have hg := sign (continuousAt_sideGap hh hr (neg_sectionCoord_mem_slitPlane him)) hgap
  have hi := sign (f := fun Q => (sectionCoord h Q).im)
    (Complex.continuous_im.comp (continuous_sectionCoord hh)).continuousAt him
  have hp : ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.1) P := continuousAt_fst
  have ha : ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.1 * (Q.2.1 + Q.1)) P := by fun_prop
  rcases hturn with h0 | h0 | ⟨h0, h1⟩
  · filter_upwards [hg, hi, ha.eventually (eventually_gt_nhds h0)] with Q g i hQ
    simp only [sideCorner, g.1, i.2, if_neg fun e : _ ∧ _ => hQ.not_gt e.1,
      if_neg fun e : _ ∧ _ => h0.not_gt e.1]
  · filter_upwards [hg, hi, hp.abs.eventually (eventually_lt_nhds h0)] with Q g i hQ
    simp only [sideCorner, g.1, i.2, if_neg fun e : _ ∧ _ => hQ.not_gt e.2,
      if_neg fun e : _ ∧ _ => h0.not_gt e.2]
  · have hp0 : P.1 ≠ 0 := fun e => by
      rw [e, abs_zero] at h0
      linarith
    filter_upwards [hg, hi, sign hp hp0] with Q g i hQ
    simp only [sideCorner, g.1, Prod.mk.injEq, true_and, decide_eq_decide]
    split_ifs <;> simp only [i.2, hQ.1, h1]

/-- In the plane of a section the coordinates of a band point. -/
theorem sectionCoord_band (hh : IsHeight h c) (p u : ℝ) :
    sectionCoord h (p, u * p, u * h p) = (((1 + u : ℝ)) : ℂ) := by
  rw [sectionCoord, div_eq_iff (hh.mk_ne_zero p)]
  refine Complex.ext ?_ ?_ <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- On the line of a band, strictly between its ends, are band points. -/
theorem mem_band_of_im_eq_zero (hh : IsHeight h c) (him : (sectionCoord h P).im = 0)
    (hre : (sectionCoord h P).re ∈ Icc (0 : ℝ) 2) :
    ∃ v ∈ Icc (-1 : ℝ) 1, P = (P.1, v * P.1, v * h P.1) := by
  obtain ⟨p, q, z⟩ := P
  obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul hh (p, q, z))
  simp only [Complex.mul_re, Complex.mul_im, him, zero_mul, sub_zero, add_zero] at e1 e2
  refine ⟨(sectionCoord h (p, q, z)).re - 1, ⟨by linarith [hre.1], by linarith [hre.2]⟩, ?_⟩
  simp only [Prod.mk.injEq, true_and]
  constructor <;> linarith

/-- **Next to a band**, off band, middle leaf and walls, the corner is that of the side and the
gap. -/
theorem eventually_separated_band (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer)
    (hzero : ∀ p, |p| = 1 → h p = 0) (hpos : ∀ p, |p| < 1 → 0 < h p)
    (hp : p ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, u * p, u * h p),
      Q.1 ∈ Icc (-1 : ℝ) 1 → Q ∉ midCut h r c → ¬(|Q.1| = 1 ∧ Q.2.2 ≤ 0) →
        sideGap h r c Q ≠ 0 ∧ (sectionCoord h Q).im ≠ 0 ∧
          (0 < Q.1 * (Q.2.1 + Q.1) ∨ |Q.1| < 1 / 2) ∧
          (|Q.1| = 1 → sideCorner h r c Q = (decide (Q.1 < 0), decide (Q.1 < 0))) := by
  classical
  set F := (p, u * p, u * h p)
  have hco := (continuous_sectionCoord hh).continuousAt (x := F)
  have hre : ∀ᶠ Q in 𝓝 F, (sectionCoord h Q).re ∈ Ioo (0 : ℝ) 2 :=
    (Complex.continuous_re.continuousAt.comp hco).eventually_mem
      (isOpen_Ioo.mem_nhds (by
        simp only [Function.comp_apply, F, sectionCoord_band hh, Complex.ofReal_re]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  have hfl : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 F, floor 0 < Q.2.2 := by
    refine (show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.2.2) F by fun_prop).eventually
      (eventually_gt_nhds ?_)
    have h1 : |u * h p| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (hh.nonneg p)]
      exact (mul_le_of_le_one_left (hh.nonneg p) (abs_le.2 ⟨hu.1.le, hu.2.le⟩)).trans
        (hh.le_quarter p)
    simp only [F, floor, speed, abs_zero]
    linarith [(abs_le.1 h1).1]
  have hout : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 F, 0 < Q.1 * (Q.2.1 + Q.1) ∨ |Q.1| < 1 / 2 := by
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => |Q.1|) F by fun_prop).eventually
        (eventually_lt_nhds (by simp [F]))).mono fun Q => Or.inr
    · refine ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.1 * (Q.2.1 + Q.1)) F by
        fun_prop).eventually (eventually_gt_nhds ?_)).mono fun Q => Or.inl
      show 0 < p * (u * p + p)
      nlinarith [mul_pos (show 0 < 1 + u by linarith [hu.1]) (mul_self_pos.2 hp0)]
  have hplace : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 F,
      outer ≤ ‖sectionCoord h Q‖ ∨ Q.1 * Q.2.1 < 0 ∨ Q.2.2 < 0 := by
    rcases le_or_gt (-(1 / 2)) u with h0 | h0
    · have hev : ∀ᶠ Q in 𝓝 F, outer < ‖sectionCoord h Q‖ := by
        refine hco.norm.eventually (eventually_gt_nhds ?_)
        simp only [F, sectionCoord_band hh, Complex.norm_real, Real.norm_eq_abs, outer]
        linarith [le_abs_self (1 + u)]
      exact hev.mono fun Q hQ => Or.inl hQ.le
    rcases eq_or_ne p 0 with rfl | hp0
    · refine ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.2.2) F by fun_prop).eventually
        (eventually_lt_nhds (b := 0) ?_)).mono fun Q hQ => Or.inr (Or.inr hQ)
      exact mul_neg_of_neg_of_pos (by linarith) (hpos 0 (by simp))
    · refine ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.1 * Q.2.1) F by fun_prop).eventually
        (eventually_lt_nhds (b := 0) ?_)).mono fun Q hQ => Or.inr (Or.inl hQ)
      show p * (u * p) < 0
      nlinarith [mul_self_pos.2 hp0]
  filter_upwards [hre, hfl, hout, hplace] with Q hQre hQfl hQout hQpl hQp hcut hwall
  have him : (sectionCoord h Q).im ≠ 0 := fun e => by
    obtain ⟨v, hv, hQv⟩ := mem_band_of_im_eq_zero hh e ⟨hQre.1.le, hQre.2.le⟩
    exact hcut (Or.inl ⟨v, hv, hQv⟩)
  have hone : |Q.1| = 1 → ((sectionCoord h Q).im < 0 ↔ Q.1 < 0) := fun h1 => by
    have e := sectionCoord_im hh Q
    have hz : 0 < Q.2.2 := not_le.1 fun hz => hwall ⟨h1, hz⟩
    rw [hzero _ h1] at e
    rcases eq_or_eq_neg_of_abs_eq h1 with h' | h' <;> rw [h'] at e ⊢ <;>
      [exact iff_of_false (by nlinarith) (by norm_num);
        exact iff_of_true (by nlinarith) (by norm_num)]
  have hgap : sideGap h r c Q ≠ 0 := by
    obtain ⟨hneg, hpos'⟩ := sideGap_sign_of_im (r := r) hh hQp
    by_cases hin : |Q.1| < 1 ∧ Q.2.2 ≤ 0
    · exact (sideGap_ne_zero hh hr hQp (hpos _ hin.1) hin.2 hQfl hcut).2
    rw [not_and_or, not_lt, not_le] at hin
    rcases lt_or_gt_of_ne him with hi | hi
    · rcases le_or_gt Q.1 0 with hp0 | hp0
      · exact (hneg hp0 hi).ne'
      · rcases hin with h1 | hz
        · exact absurd ((hone (le_antisymm (abs_le.2 hQp) h1)).1 hi) hp0.not_gt
        · refine ((sideGap_sign_of_pos (r := r) hh hr.2 hz ?_).1 hi).ne'
          refine hQpl.resolve_right fun e => ?_
          have hq : 0 < h Q.1 * Q.2.1 := by
            have := sectionCoord_im hh Q
            nlinarith [mul_pos hp0 hz, sq_nonneg (h Q.1)]
          rcases e with e | e
          · nlinarith [mul_pos hp0 hq, mul_nonpos_of_nonneg_of_nonpos (hh.nonneg Q.1) e.le]
          · linarith
    · rcases le_or_gt 0 Q.1 with hp0 | hp0
      · exact (hpos' hp0 hi).ne
      · rcases hin with h1 | hz
        · exact absurd ((hone (le_antisymm (abs_le.2 hQp) h1)).2 hp0) hi.not_gt
        · refine ((sideGap_sign_of_pos (r := r) hh hr.2 hz ?_).2 hi).ne
          refine hQpl.resolve_right fun e => ?_
          have hq : h Q.1 * Q.2.1 < 0 := by
            have := sectionCoord_im hh Q
            nlinarith [mul_neg_of_neg_of_pos hp0 hz, sq_nonneg (h Q.1)]
          rcases e with e | e
          · nlinarith [mul_pos_of_neg_of_neg hp0 hq,
              mul_nonpos_of_nonneg_of_nonpos (hh.nonneg Q.1) e.le]
          · linarith
  refine ⟨hgap, him, hQout, fun h1 => ?_⟩
  have hnot : ¬(Q.1 * (Q.2.1 + Q.1) < 0 ∧ 1 / 2 < |Q.1|) := fun e =>
    hQout.elim (fun h0 => h0.not_gt e.1) fun h0 => h0.not_gt e.2
  have hg : 0 < sideGap h r c Q ↔ Q.1 < 0 := by
    obtain ⟨hneg, hpos'⟩ := sideGap_sign_of_im (r := r) hh hQp
    by_cases h0 : Q.1 < 0
    · exact iff_of_true (hneg h0.le ((hone h1).2 h0)) h0
    · exact iff_of_false (hpos' (not_lt.1 h0)
        (lt_of_le_of_ne (not_lt.1 (mt (hone h1).1 h0)) him.symm)).not_gt h0
  simp only [sideCorner, if_neg hnot, hg, hone h1]

/-- **Next to a wall under the plane**, off middle leaf and wall, the corner is on the circle of
the wall and on the side of the gap. -/
theorem eventually_separated_wall (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer)
    (hzero : ∀ p, |p| = 1 → h p = 0) (hpos : ∀ p, |p| < 1 → 0 < h p)
    (hp : |p| = 1) (hz : z < 0) (hz0 : floor 0 < z) :
    ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, q, z),
      |Q.1| < 1 → Q ∉ midCut h r c →
        sideGap h r c Q ≠ 0 ∧ (sectionCoord h Q).im ≠ 0 ∧
          1 / 2 < |Q.1| ∧ ((sectionCoord h Q).im < 0 ↔ 0 < Q.1) ∧
          sideCorner h r c Q = (decide (0 < sideGap h r c Q), decide (0 < p)) := by
  classical
  have him0 : (sectionCoord h (p, q, z)).im = p * z := by
    have e := sectionCoord_im hh (p, q, z)
    simp only [hzero p hp, zero_mul, sub_zero] at e
    rwa [show p ^ 2 + 0 ^ 2 = (1 : ℝ) by rw [← sq_abs, hp]; norm_num, mul_one] at e
  have hp0 : p ≠ 0 := fun e => by simp [e] at hp
  have h1 : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, q, z),
      1 / 2 < |Q.1| ∧ Q.2.2 < 0 ∧ floor 0 < Q.2.2 :=
    ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => |Q.1|) (p, q, z) by fun_prop).eventually
      (eventually_gt_nhds (by simp only; rw [hp]; norm_num))).and
      (((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.2.2) (p, q, z) by fun_prop).eventually
      (eventually_lt_nhds hz)).and
      ((show ContinuousAt (fun Q : ℝ × ℝ × ℝ => Q.2.2) (p, q, z) by fun_prop).eventually
      (eventually_gt_nhds hz0)))
  have h2 : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, q, z),
      (0 < Q.1 ↔ 0 < p) ∧ ((sectionCoord h Q).im < 0 ↔ 0 < p) ∧ (sectionCoord h Q).im ≠ 0 := by
    have hc := (Complex.continuous_im.comp (continuous_sectionCoord hh)).continuousAt
      (x := (p, q, z))
    rcases lt_or_gt_of_ne hp0 with h' | h'
    · have h0 : 0 < (sectionCoord h (p, q, z)).im := him0 ▸ mul_pos_of_neg_of_neg h' hz
      filter_upwards [hc.eventually (eventually_gt_nhds h0),
        (continuousAt_fst (p := (p, q, z))).eventually (eventually_lt_nhds h')] with Q a b
      exact ⟨iff_of_false b.not_gt h'.not_gt, iff_of_false a.not_gt h'.not_gt, a.ne'⟩
    · have h0 : (sectionCoord h (p, q, z)).im < 0 := him0 ▸ mul_neg_of_pos_of_neg h' hz
      filter_upwards [hc.eventually (eventually_lt_nhds h0),
        (continuousAt_fst (p := (p, q, z))).eventually (eventually_gt_nhds h')] with Q a b
      exact ⟨iff_of_true b h', iff_of_true a h', a.ne⟩
  filter_upwards [h1, h2] with Q ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hQ hcut
  refine ⟨(sideGap_ne_zero hh hr (abs_le.1 hQ.le) (hpos _ hQ) a2.le a3 hcut).2, b3, a1,
    b2.trans b1.symm, ?_⟩
  simp only [sideCorner, Prod.mk.injEq, true_and, decide_eq_decide]
  split_ifs <;> [exact b1; exact b2]

end SkeinStructure.Guts.BoxLeaf

end
