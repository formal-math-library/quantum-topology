/-
The fold along the meridians of the caps.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.FoldReading
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleFrames

/-!
# The fold along a meridian

The column over the meridian of a cap, in the coordinates of the height and the relative level,
is folded into the plane of the angle of the meridian and the new core.  At the level `0` the
height `ζ` goes to the point of this line at the distance `meridianRadius r ζ` from the core,
which decreases with the height and is a sixteenth of the distance from the axis near the pole.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.CircleColumn.exists_isFoldedAs_meridian`: the fold along a meridian.
* `DefectTQFT.FRS.CircleColumn.meridianRadius_sqrt`: the distance near the pole.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR Real
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

/-- The distance from the new core of the fold of the meridian at the height `ζ` on a cap. -/
def meridianRadius (r ζ : ℝ) : ℝ :=
  2 * gap r ζ / √(1 - 4 * gap r ζ ^ 2)

theorem meridianRadius_sqrt {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    meridianRadius r √(1 - x ^ 2) = x / 16 := by
  have hζ : 1 / 2 ≤ √(1 - x ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hq : poleSq √(1 - x ^ 2) = x ^ 2 := by
    rw [poleSq_of_half_le hζ, sq_sqrt (by nlinarith)]
    ring
  have hS : 0 < √(256 + x ^ 2) := sqrt_pos.2 (by positivity)
  have hS2 : √(256 + x ^ 2) ^ 2 = 256 + x ^ 2 := sq_sqrt (by positivity)
  have e : 1 - 4 * (x / (2 * √(256 + x ^ 2))) ^ 2 = (16 / √(256 + x ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, hS2]
    field_simp
    ring
  rw [meridianRadius, gap_eq_poleRadius hr (by linarith), poleRadius, hq, sqrt_sq hx, e,
    sqrt_sq (by positivity)]
  field_simp

theorem continuousAt_meridianRadius {r ζ : ℝ} (hg : gap r ζ ^ 2 < 1 / 4) :
    ContinuousAt (meridianRadius r) ζ := by
  have hc := continuous_gap r
  exact (continuous_const.mul hc).continuousAt.div
    (continuous_const.sub (continuous_const.mul (hc.pow 2))).sqrt.continuousAt
    (sqrt_pos.2 (by linarith)).ne'

theorem one_lt_meridianRadius {r ζ : ℝ} (hg : 3 / 8 ≤ gap r ζ) (hg' : gap r ζ < 1 / 2) :
    1 < meridianRadius r ζ := by
  rw [meridianRadius, one_lt_div (sqrt_pos.2 (by nlinarith)), sqrt_lt' (by linarith)]
  nlinarith

/-- The distance decreases with the height. -/
theorem exists_hasDerivAt_meridianRadius {r ζ : ℝ} (hr : 0 < r) (hζ : ζ ∈ Ioo (-1 : ℝ) 1)
    (hg : gap r ζ < 1 / 2) :
    ∃ d < (0 : ℝ), HasDerivAt (meridianRadius r) d ζ := by
  have hg0 := gap_pos (r := r) hζ.1.le hζ.2
  have hw : 0 < 1 - 4 * gap r ζ ^ 2 := by nlinarith
  have hd := ((contDiffAt_gap r hζ.2).differentiableAt (by simp)).hasDerivAt
  have hneg := deriv_gap_neg hr hζ.1 hζ.2
  have hs : 0 < √(1 - 4 * gap r ζ ^ 2) := sqrt_pos.2 hw
  refine ⟨2 / ((1 - 4 * gap r ζ ^ 2) * √(1 - 4 * gap r ζ ^ 2)) * deriv (gap r) ζ,
    mul_neg_of_pos_of_neg (by positivity) hneg, ?_⟩
  refine ((hd.const_mul 2).div ((((hd.pow 2).const_mul 4).const_sub 1).sqrt hw.ne')
    hs.ne').congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  rw [sq_sqrt hw.le]
  push_cast
  ring

/-- The fold of the height and the level of a meridian of the cap `c` in the coordinates of the
new tube. -/
private def meridianTube (r : ℝ) (c : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (capAngle c - side c * arctan ((fold r q).2 / (fold r q).1),
    -side c * (2 * √((fold r q).1 ^ 2 + (fold r q).2 ^ 2) /
      √(1 - 4 * ((fold r q).1 ^ 2 + (fold r q).2 ^ 2))), 0)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {eY : W'.carrier → Y.sheet.carrier × ℝ}

omit [RightRigidCategory C] in
/-- The column over a meridian lands at the coordinates given. -/
private theorem columnMap_meridian (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) (c : Bool) {q : ℝ × ℝ}
    (hq : |q.1| < 1) (h1 : 0 < (fold r q).1)
    (h2 : (fold r q).1 ^ 2 + (fold r q).2 ^ 2 < 1 / 4) :
    columnMap D eX S f r c (annulusPoint (capAngle c) (side c * q.1), q.2) =
      tubePlace S (meridianTube r c q) := by
  set a := (fold r q).1 with ha
  set b := (fold r q).2 with hb
  set G := √(a ^ 2 + b ^ 2) with hG
  have hG0 : 0 < G := sqrt_pos.2 (by positivity)
  have hG2 : G ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  set R := 2 * G / √(1 - 4 * (a ^ 2 + b ^ 2)) with hR
  have hw : 0 < 1 - 4 * (a ^ 2 + b ^ 2) := by linarith
  have hw' := sqrt_pos.2 hw
  have hR0 : 0 < R := by positivity
  set θ := capAngle c - side c * arctan (b / a) with hθ
  have hsq : √(1 + (b / a) ^ 2) = G / a := by
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp, sqrt_div (by positivity),
      sqrt_sq h1.le]
  have hcos : cos θ = -side c * (a / G) := by
    cases c <;> simp [hθ, capAngle, side, cos_arctan, hsq, cos_pi_sub]
  have hsin : sin θ = b / G := by
    cases c <;> simp [hθ, capAngle, side, sin_arctan, hsq, sin_pi_sub] <;> field_simp
  set v : ℂ := (R : ℂ) * Circle.exp θ with hv
  have hnorm : ‖v‖ = R := by
    rw [hv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg hR0.le]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact hR0.ne')
  have harg : Circle.exp v.arg = Circle.exp θ := by
    refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR0.ne') ?_)
    calc (R : ℂ) * (Circle.exp v.arg : Circle) = (‖v‖ : ℂ) * Complex.exp (v.arg * Complex.I) := by
          rw [hnorm, Circle.coe_exp]
      _ = (R : ℂ) * (Circle.exp θ : Circle) := (Complex.norm_mul_exp_arg_mul_I v).trans hv
  have hre : v.re = R * (-side c * (a / G)) := by
    rw [hv, Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, hcos]
  have him : v.im = R * (b / G) := by
    rw [hv, Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
  have hden : 2 * √(1 + ‖v‖ ^ 2) = 2 / √(1 - 4 * (a ^ 2 + b ^ 2)) := by
    rw [hnorm, hR, div_pow, mul_pow, hG2, sq_sqrt hw.le]
    rw [show 1 + 2 ^ 2 * (a ^ 2 + b ^ 2) / (1 - 4 * (a ^ 2 + b ^ 2)) =
      1 / (1 - 4 * (a ^ 2 + b ^ 2)) by
        rw [eq_div_iff hw.ne', add_mul, one_mul, div_mul_cancel₀ _ hw.ne']; ring,
      sqrt_div zero_le_one, sqrt_one, mul_one_div]
  set s := side c * q.1 with hs
  have hs1 : s ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, hs, abs_side_mul']
    exact hq
  have hside : side c * (annulusPoint (capAngle c) s).2.2 = q.1 := side_mul_side_mul' c q.1
  have hfold : bandFold r c (annulusPoint (capAngle c) s, q.2) =
      tubePoint r (Circle.exp (capAngle c), v) := by
    have hne : √(1 - s ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    have hcr : ((Circle.exp (capAngle c) : Circle) : ℂ).re = cos (capAngle c) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have hci : ((Circle.exp (capAngle c) : Circle) : ℂ).im = sin (capAngle c) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have eb : v.im / (2 * √(1 + ‖v‖ ^ 2)) = b := by
      rw [him, hden, hR]
      field_simp
    have ea : r / 2 * (v.re / (2 * √(1 + ‖v‖ ^ 2))) = -side c * (r / 2) * a := by
      rw [hre, hden, hR]
      field_simp
    simp only [bandFold, tubePoint, hside]
    rw [ea, eb]
    refine Prod.ext (eq_of_mem_roundSphere_of_planar ?_ ?_ rfl) rfl
    · simp only [slideTo, latitude, annulusPoint, hcr, Prod.mk.eta]
      rw [← ha]
      field_simp
    · simp only [slideTo, latitude, annulusPoint, hci, Prod.mk.eta]
      rw [← ha]
      field_simp
  have hpole : annulusPoint (capAngle c) s ≠ pole c := fun e => by
    have := congrArg (fun p : ℝ × ℝ × ℝ => side c * p.2.2) e
    rw [show side c * (pole c).2.2 = 1 by cases c <;> simp [side, pole]] at this
    exact (abs_lt.1 hq).2.ne (hside.symm.trans this)
  rw [columnMap, if_neg hpole, hfold, liftCarry_tubePoint he hτ hv0, harg, hnorm]
  refine congrArg S.newTube (Prod.ext rfl ?_)
  refine Complex.ext ?_ ?_
  · show _ = -side c * _
    rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    cases c <;> simp [capAngle, side] <;> rfl
  · show _ = (0 : ℝ)
    rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    cases c <;> simp [capAngle]

omit [RightRigidCategory C] in
/-- **The fold along a meridian of a cap.** -/
theorem exists_isFoldedAs_meridian (hf : IsCircleCollar X f r)
    (he : D.IsConnectingManifold W eX) (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p)
    (c : Bool) {ζ : ℝ} (hζ : ζ ∈ Ioo (-r) 1) (hg : gap r ζ < 1 / 2) :
    ∃ χ : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsFoldedAs (Y := Y) (D := D) (D' := D') eX S eY
        (fun q : ℝ × ℝ => (Y.meridian c (side c * q.1),
          q.2 * √(D'.height (Y.meridian c (side c * q.1))))) χ (ζ, 0) ∧
      χ (ζ, 0) = (capAngle c, -side c * meridianRadius r ζ, 0) ∧
      (∃ d < (0 : ℝ), HasDerivAt (meridianRadius r) d ζ ∧
        fderiv ℝ χ (ζ, 0) (1, 0) = (0, -side c * d, 0)) ∧
      ∃ k > (0 : ℝ), ∃ x, fderiv ℝ χ (ζ, 0) (0, 1) = (-side c * k, x, 0) := by
  obtain ⟨hr, hr1⟩ := hf.width
  have hζ1 : ζ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hζ.1], hζ.2⟩
  have hg0 := gap_pos (r := r) hζ1.1.le hζ1.2
  have hfold0 : ∀ t, fold r (t, 0) = (gap r t, 0) := fun t => by
    simp [fold, level_zero, spread_zero]
  have hfd : DifferentiableAt ℝ (fold r) (ζ, 0) :=
    (contDiffAt_fold (p := (ζ, 0)) hζ.2 (by norm_num)).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ (meridianTube r c) (ζ, 0) := by
    have h1 : DifferentiableAt ℝ (fun q => (fold r q).1) (ζ, 0) := hfd.fst
    have h2 : DifferentiableAt ℝ (fun q => (fold r q).2) (ζ, 0) := hfd.snd
    have hG : DifferentiableAt ℝ (fun q => (fold r q).1 ^ 2 + (fold r q).2 ^ 2) (ζ, 0) :=
      (h1.pow 2).add (h2.pow 2)
    have hW : DifferentiableAt ℝ
        (fun q => 1 - 4 * ((fold r q).1 ^ 2 + (fold r q).2 ^ 2)) (ζ, 0) :=
      (hG.const_mul 4).const_sub 1
    have hang : DifferentiableAt ℝ (fun q => (fold r q).2 / (fold r q).1) (ζ, 0) :=
      h2.fun_mul (h1.fun_inv (by simp only [hfold0]; exact hg0.ne'))
    have hrad : DifferentiableAt ℝ (fun q => 2 * √((fold r q).1 ^ 2 + (fold r q).2 ^ 2) /
        √(1 - 4 * ((fold r q).1 ^ 2 + (fold r q).2 ^ 2))) (ζ, 0) :=
      ((hG.sqrt ?_).const_mul 2).fun_mul ((hW.sqrt ?_).fun_inv ?_)
    · exact ((hang.arctan.const_mul _).const_sub _).prodMk
        ((hrad.const_mul _).prodMk (differentiableAt_const _))
    all_goals simp only [hfold0]
    · positivity
    · nlinarith
    · exact (sqrt_pos.2 (by nlinarith)).ne'
  refine ⟨meridianTube r c, ⟨?_, hχd, ?_⟩, ?_, ?_, ?_⟩
  · have hmem : annulusPoint (capAngle c) (side c * ζ) ∈ sphereCap r c :=
      ⟨annulusPoint_mem_roundSphere (by rw [abs_side_mul']; exact abs_le.2 ⟨hζ1.1.le, hζ1.2.le⟩),
        by rw [show side c * (annulusPoint (capAngle c) (side c * ζ)).2.2 = ζ from
          side_mul_side_mul' c ζ]; exact hζ.1⟩
    obtain ⟨O, hO, hsub, hs⟩ := Y.cap_smooth c
    have hP : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => annulusPoint (capAngle c) (side c * q.1))
        (ζ, 0) := by
      have hs' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(1 - (side c * q.1) ^ 2)) (ζ, 0) :=
        (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).pow 2)).sqrt
          (one_sub_sq_pos (by rw [abs_side_mul']; exact abs_lt.2 hζ1)).ne'
      exact (hs'.mul contDiffAt_const).prodMk ((hs'.mul contDiffAt_const).prodMk
        (contDiffAt_const.mul contDiffAt_fst))
    have hm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ => Y.meridian c (side c * q.1)) (ζ, 0) :=
      (hs.contMDiffAt (hO.mem_nhds (hsub hmem))).comp (ζ, 0) hP.contMDiffAt
    have hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × ℝ => √(D'.height (Y.meridian c (side c * q.1)))) (ζ, 0) :=
      ContDiffAt.comp_contMDiffAt (g := fun t : ℝ => √t)
        (Real.contDiffAt_sqrt (D'.height_pos (Y.cap_positive c _ hmem).1).ne')
        ((D'.isBoundaryDefining.contMDiff _).comp (ζ, 0) hm)
    exact (hm.prodMk (contDiff_snd.contMDiff.contMDiffAt.mul hh)).mdifferentiableAt (by simp)
  · have hF : ContinuousAt (fold r) (ζ, 0) := (continuous_fold r).continuousAt
    have e1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (ζ, 0), 0 < (fold r q).1 :=
      hF.fst.eventually (lt_mem_nhds (show 0 < (fold r (ζ, 0)).1 by rw [hfold0]; exact hg0))
    have e2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (ζ, 0), (fold r q).1 ^ 2 + (fold r q).2 ^ 2 < 1 / 4 :=
      ((hF.fst.pow 2).add (hF.snd.pow 2)).eventually (gt_mem_nhds (by
        simp only [Pi.add_apply, Pi.pow_apply, hfold0]; nlinarith))
    have e3 : ∀ᶠ q : ℝ × ℝ in 𝓝 (ζ, 0), q.1 ∈ Ioo (-r) 1 :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hζ.1 hζ.2)
    filter_upwards [e1, e2, e3] with q h1 h2 h3 z hz
    have habs : |q.1| < 1 := abs_lt.2 ⟨by linarith [h3.1], h3.2⟩
    have hp : annulusPoint (capAngle c) (side c * q.1) ∈ sphereCap r c :=
      ⟨annulusPoint_mem_roundSphere (by rw [abs_side_mul']; exact habs.le),
        by rw [show side c * (annulusPoint (capAngle c) (side c * q.1)).2.2 = q.1 from
          side_mul_side_mul' c q.1]; exact h3.1⟩
    rw [foldGlue_of_cap hp (congrArg Prod.fst hz), levelOf_cap hp hz]
    exact columnMap_meridian he hτ c habs h1 h2
  · simp [meridianTube, meridianRadius, hfold0, sqrt_sq hg0.le]
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_meridianRadius hr hζ1 hg
    refine ⟨d, hd, hd', ?_⟩
    have hline : HasDerivAt (fun t : ℝ => meridianTube r c (t, 0))
        (fderiv ℝ (meridianTube r c) (ζ, 0) (1, 0)) ζ :=
      hχd.hasFDerivAt.comp_hasDerivAt_of_eq ζ
        ((hasDerivAt_id ζ).prodMk (hasDerivAt_const ζ 0)) rfl
    refine hline.unique ((((hasDerivAt_const ζ (capAngle c)).prodMk
      ((hd'.const_mul (-side c)).prodMk (hasDerivAt_const ζ (0 : ℝ))))).congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds hζ1.1 hζ1.2] with t ht
    simp [meridianTube, meridianRadius, hfold0, sqrt_sq (gap_pos (r := r) ht.1.le ht.2).le]
  · set η := straight r ζ with hη
    set L := π / 2 + η * (1 - π / 2) with hL
    have hL0 : 0 < L := by
      obtain ⟨h0, h1⟩ : η ∈ Icc (0 : ℝ) 1 := straight_mem r ζ
      rw [hL]
      nlinarith [pi_pos, mul_le_mul_of_nonneg_right h1 (show 0 ≤ π / 2 by positivity)]
    refine ⟨rise ζ * L / gap r ζ, div_pos (mul_pos (rise_pos hζ.2) hL0) hg0,
      (fderiv ℝ (meridianTube r c) (ζ, 0) (0, 1)).2.1, ?_⟩
    have hline : HasDerivAt (fun t : ℝ => meridianTube r c (ζ, t))
        (fderiv ℝ (meridianTube r c) (ζ, 0) (0, 1)) 0 :=
      hχd.hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) ζ).prodMk (hasDerivAt_id 0)) rfl
    have hlev : HasDerivAt (level η) L 0 := by
      have hsin : HasDerivAt (fun t : ℝ => sin (π * t / 2)) (π / 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul π).div_const 2).sin
      exact hsin.add (((hasDerivAt_id (0 : ℝ)).sub hsin).const_mul η)
    have hnum : HasDerivAt (fun t => (fold r (ζ, t)).2) (rise ζ * L) 0 := hlev.const_mul (rise ζ)
    obtain ⟨d1, hden⟩ : ∃ d1, HasDerivAt (fun t => (fold r (ζ, t)).1) d1 0 :=
      ⟨_, (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_const (0 : ℝ) ζ).prodMk (hasDerivAt_id 0)) rfl)⟩
    have hang : HasDerivAt (fun t => (meridianTube r c (ζ, t)).1)
        (-side c * (rise ζ * L / gap r ζ)) 0 := by
      refine (((hnum.div hden ?_).arctan.const_mul (side c)).const_sub (capAngle c)).congr_deriv
        ?_
      · simp [hfold0, hg0.ne']
      · simp [level_zero, spread_zero, fold]
        field_simp
        simp
    refine Prod.ext
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).unique
        hang) (Prod.ext rfl ?_)
    exact ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline).unique
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)))

end DefectTQFT.FRS.CircleColumn

end
