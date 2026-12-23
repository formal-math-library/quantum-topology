/-
A vertical shear of the model that lifts the tube of another slot off the cylinder of an edge.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Regions
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.ChartOpen

/-!
# Separating two tubes at a node

At a node the tube at slot `1` runs under the tube at slot `0` over both points where their
circles cross.  A vertical diffeomorphism can therefore push it below the height of the cylinder
of the edge without moving the tube at slot `0`; turning over gives the same for slot `2`.

## Main results

* `Clasper.TreeSurgery.exists_nodeShear`: the diffeomorphism, for either of the two other slots.
-/

open Set Function
open scoped Manifold ContDiff ComplexConjugate
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one monotone_step
  deriv_step_nonneg hasDerivAt_step)

noncomputable section

namespace Clasper.TreeSurgery

/-- The height of the core at slot `0` over a point of its circle, as a cubic polynomial of the
plane coordinate. -/
def heightPoly (ζ : ℂ) : ℝ := -((ζ - 1) ^ 3).im / 32

/-- The height of the core at slot `1`, as a polynomial of the plane coordinate. -/
def nextHeight (ζ : ℂ) : ℝ := heightPoly (conj (slotDir 1) * ζ)

/-- A cut-off in the plane, equal to one near the circle of slot `1`. -/
def ringWeight (ζ : ℂ) : ℝ :=
  step ((192 / 100) ^ 2) ((194 / 100) ^ 2) (Complex.normSq (conj (slotDir 1) * ζ - 1)) *
    (1 - step ((206 / 100) ^ 2) ((208 / 100) ^ 2) (Complex.normSq (conj (slotDir 1) * ζ - 1)))

/-- The vertical map which lowers the neighbourhood of the tube at slot `1` by `2`. -/
def lowerMap (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 - 2 * ringWeight p.2 * (1 - step (1 / 10) (1 / 5) (p.1 - nextHeight p.2)), p.2)

/-- The cut-off takes values in the unit interval. -/
theorem ringWeight_mem (ζ : ℂ) : 0 ≤ ringWeight ζ ∧ ringWeight ζ ≤ 1 := by
  refine ⟨mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _)), ?_⟩
  exact mul_le_one₀ (step_le_one _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
    (sub_le_self _ (step_nonneg _ _ _))

/-- Where the cut-off is not zero the distance to the centre of the circle of slot `1` is between
`48/25` and `52/25`. -/
theorem ringWeight_support {ζ : ℂ} (h : ringWeight ζ ≠ 0) :
    (192 / 100) ^ 2 ≤ Complex.normSq (conj (slotDir 1) * ζ - 1) ∧
      Complex.normSq (conj (slotDir 1) * ζ - 1) ≤ (208 / 100) ^ 2 := by
  constructor
  · by_contra hc
    exact h (by rw [ringWeight, step_of_le (by norm_num) (not_le.1 hc).le, zero_mul])
  · by_contra hc
    exact h (by rw [ringWeight, step_of_ge (a := (206 / 100 : ℝ) ^ 2) (by norm_num)
      (not_le.1 hc).le, sub_self, mul_zero])

/-- A point of the tube lies within `8/100` of the polynomial height, and its squared distance to
the centre lies between `(194/100)²` and `(206/100)²`. -/
theorem heightPoly_tube {q : ℝ × ℂ} (hq : q ∈ tubeRegion) :
    |q.1 - heightPoly q.2| ≤ 8 / 100 ∧ (194 / 100) ^ 2 ≤ Complex.normSq (q.2 - 1) ∧
      Complex.normSq (q.2 - 1) ≤ (206 / 100) ^ 2 := by
  obtain ⟨-, hr1, hr2⟩ := tubeRegion_bounds hq
  rw [← Complex.sq_norm]
  refine ⟨?_, pow_le_pow_left₀ (by norm_num) (by linarith) 2,
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hq
  rw [mem_closedBall_zero_iff] at hw
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hcube : ((stdTube (t, w)).2 - 1) ^ 3 = (((2 + w.re / 20) ^ 3 : ℝ) : ℂ) *
      Complex.exp (((3 * t : ℝ) : ℂ) * Complex.I) := by
    simp only [stdTube, add_sub_cancel_left, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
    push_cast
    ring_nf
  have hH : heightPoly (stdTube (t, w)).2 = -((2 + w.re / 20) ^ 3 * Real.sin (3 * t)) / 32 := by
    rw [heightPoly, hcube, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hs := abs_le.1 (Real.abs_sin_le_one (3 * t))
  have hR1 : (7 : ℝ) ≤ (2 + w.re / 20) ^ 3 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1947 / 1000) (by linarith) 3)
  have hR2 : (2 + w.re / 20) ^ 3 ≤ 9 := le_trans
    (pow_le_pow_left₀ (by linarith) (by linarith : 2 + w.re / 20 ≤ 2053 / 1000) 3) (by norm_num)
  rw [(stdTube_coords t w).1, hH, abs_le]
  have hR1' : (7381 / 1000 : ℝ) ≤ (2 + w.re / 20) ^ 3 := le_trans (by norm_num)
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19475 / 10000) (by linarith) 3)
  have hR2' : (2 + w.re / 20) ^ 3 ≤ 8648 / 1000 := le_trans
    (pow_le_pow_left₀ (by linarith) (by linarith : 2 + w.re / 20 ≤ 20525 / 10000) 3) (by norm_num)
  constructor <;> nlinarith

/-- Over both crossings of the circles of slots `0` and `1` the core at slot `0` is higher, by at
least `42/100`. -/
theorem heightPoly_sub_nextHeight {ζ : ℂ} (ha : (192 / 100) ^ 2 ≤ Complex.normSq (ζ - 1))
    (ha' : Complex.normSq (ζ - 1) ≤ (208 / 100) ^ 2)
    (hb : (192 / 100) ^ 2 ≤ Complex.normSq (conj (slotDir 1) * ζ - 1))
    (hb' : Complex.normSq (conj (slotDir 1) * ζ - 1) ≤ (208 / 100) ^ 2) :
    42 / 100 ≤ heightPoly ζ - nextHeight ζ := by
  obtain ⟨X, Y⟩ := ζ
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : (173 / 100 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have e1 : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by simp [slotDir_eq_cases]
  set s := Real.sqrt 3
  set a := (X - 1) * (X - 1) + Y * Y with hadef
  set b := X ^ 2 + Y ^ 2 + X - s * Y + 1 with hbdef
  have hA : Complex.normSq ((⟨X, Y⟩ : ℂ) - 1) = a := by
    simp [Complex.normSq_apply, hadef]
  have hB : Complex.normSq (conj (slotDir 1) * (⟨X, Y⟩ : ℂ) - 1) = b := by
    simp only [e1, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hbdef]
    linear_combination (X ^ 2 + Y ^ 2) / 4 * hs
  rw [hA] at ha ha'
  rw [hB] at hb hb'
  have key : heightPoly ⟨X, Y⟩ - nextHeight ⟨X, Y⟩ =
      3 * s / 32 * ((a + b) / 2 - 1 - (b - a) ^ 2 / 6) := by
    simp only [nextHeight, heightPoly, e1, pow_succ, pow_zero, one_mul, Complex.mul_re,
      Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, hadef, hbdef]
    ring_nf
    grind
  have h1 : (b - a) ^ 2 ≤ (64 / 100) ^ 2 :=
    sq_le_sq_of_abs_le (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [key]
  nlinarith [h1, hs0]

/-- The polynomial height stays within `285/1000` where the cut-off is not zero. -/
theorem abs_nextHeight_le {ζ : ℂ} (h : ringWeight ζ ≠ 0) : |nextHeight ζ| ≤ 285 / 1000 := by
  have h2 := (ringWeight_support h).2
  rw [← Complex.sq_norm] at h2
  have h3 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h2
  have h4 := (Complex.abs_im_le_norm ((conj (slotDir 1) * ζ - 1) ^ 3)).trans
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) h3 3))
  rw [abs_le] at h4
  simp only [nextHeight, heightPoly, abs_le]
  constructor <;> nlinarith [h4.1, h4.2]

/-- The lowering map is smooth. -/
theorem contDiff_lowerMap : ContDiff ℝ ∞ lowerMap := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => conj (slotDir 1) * p.2 - 1 :=
    (contDiff_const.mul contDiff_snd).sub contDiff_const
  have hH : ContDiff ℝ ∞ fun p : ℝ × ℂ => nextHeight p.2 :=
    ((Complex.imCLM.contDiff.comp (hz.pow 3)).neg).div_const _
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.normSq (conj (slotDir 1) * p.2 - 1) := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp hz).mul (Complex.reCLM.contDiff.comp hz)).add
      ((Complex.imCLM.contDiff.comp hz).mul (Complex.imCLM.contDiff.comp hz))
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℂ => ringWeight p.2 :=
    ((contDiff_step _ _).comp hn).mul (contDiff_const.sub ((contDiff_step _ _).comp hn))
  exact (contDiff_fst.sub ((contDiff_const.mul hw).mul
    (contDiff_const.sub ((contDiff_step _ _).comp (contDiff_fst.sub hH))))).prodMk contDiff_snd

/-- Along a vertical line the lowering map increases at least as fast as the height. -/
theorem lowerMap_fst_strictMono (ζ : ℂ) : StrictMono fun h : ℝ => (lowerMap (h, ζ)).1 := by
  intro h h' hh
  have hm := monotone_step (a := (1 / 10 : ℝ)) (b := 1 / 5) (by norm_num)
    (show h - nextHeight ζ ≤ h' - nextHeight ζ by linarith)
  have := mul_le_mul_of_nonneg_left hm (ringWeight_mem ζ).1
  simp only [lowerMap]
  nlinarith

/-- The lowering map is a bijection of the model. -/
theorem bijective_lowerMap : Bijective lowerMap := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · have h2 : p.2 = q.2 := (Prod.ext_iff.1 h).2
    obtain ⟨a, ζ⟩ := p
    obtain ⟨b, ζ'⟩ := q
    obtain rfl : ζ = ζ' := h2
    have h1 : (lowerMap (a, ζ)).1 = (lowerMap (b, ζ)).1 := congrArg Prod.fst h
    exact Prod.ext ((lowerMap_fst_strictMono ζ).injective h1) rfl
  · have hc : Continuous fun h : ℝ => (lowerMap (h, q.2)).1 :=
      continuous_fst.comp (contDiff_lowerMap.continuous.comp
          (continuous_id.prodMk continuous_const))
    have hb : ∀ h : ℝ, h - 2 ≤ (lowerMap (h, q.2)).1 ∧ (lowerMap (h, q.2)).1 ≤ h := fun h => by
      have h0 := step_nonneg (1 / 10) (1 / 5) (h - nextHeight q.2)
      have h1 := step_le_one (1 / 10) (1 / 5) (h - nextHeight q.2)
      obtain ⟨w0, w1⟩ := ringWeight_mem q.2
      simp only [lowerMap]
      constructor <;> nlinarith
    obtain ⟨h, -, hh⟩ := intermediate_value_Icc (by linarith : q.1 - 0 ≤ q.1 + 2) hc.continuousOn
      (show q.1 ∈ Icc _ _ from ⟨by linarith [(hb (q.1 - 0)).2], by linarith [(hb (q.1 + 2)).1]⟩)
    exact ⟨(h, q.2), Prod.ext hh rfl⟩

/-- The differential of the lowering map is bijective everywhere. -/
theorem bijective_mfderiv_lowerMap (p : ℝ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) lowerMap p) := by
  rw [mfderiv_eq_fderiv]
  have hd := (contDiff_lowerMap.differentiable (by simp) p).hasFDerivAt
  have hinj : Injective (fderiv ℝ lowerMap p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hsnd : HasFDerivAt (fun q : ℝ × ℂ => (lowerMap q).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (fderiv ℝ lowerMap p)) p := hasFDerivAt_snd.comp p hd
    have h2 : v.2 = 0 := by
      have := congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L v)
        (hsnd.unique (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
      simpa [hv] using this.symm
    have hcurve : HasDerivAt (fun h : ℝ => (lowerMap (h, p.2)).1)
        (fderiv ℝ lowerMap p (1, 0)).1 p.1 :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := lowerMap p)).comp p hd).comp_hasDerivAt_of_eq p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl
    have hformula : HasDerivAt (fun h : ℝ => (lowerMap (h, p.2)).1)
        (1 - 2 * ringWeight p.2 * -deriv (step (1 / 10) (1 / 5)) (p.1 - nextHeight p.2)) p.1 := by
      have h3 := (hasDerivAt_step (1 / 10) (1 / 5) (p.1 - nextHeight p.2)).comp p.1
        ((hasDerivAt_id p.1).sub_const (nextHeight p.2))
      refine ((hasDerivAt_id p.1).sub ((h3.const_sub 1).const_mul
        (2 * ringWeight p.2))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
        |>.congr_deriv ?_
      · rfl
      · ring
    have hpos : 0 < (fderiv ℝ lowerMap p (1, 0)).1 := by
      rw [hcurve.unique hformula]
      nlinarith [deriv_step_nonneg (show (1 / 10 : ℝ) < 1 / 5 by norm_num)
        (p.1 - nextHeight p.2), (ringWeight_mem p.2).1]
    have hv' : v = v.1 • ((1, 0) : ℝ × ℂ) := Prod.ext (by simp) (by simp [h2])
    rw [hv', map_smul] at hv
    have := congrArg Prod.fst hv
    simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, mul_eq_zero] at this
    rcases this with h | h
    · exact Prod.ext h h2
    · exact absurd h hpos.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ lowerMap p).toLinearMap)).1 hinj⟩

/-- The lowering map as a diffeomorphism. -/
theorem exists_lowerDiffeomorph :
    ∃ Ψ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ), ∀ p, Ψ p = lowerMap p := by
  refine ⟨{ toEquiv := Equiv.ofBijective _ bijective_lowerMap
            contMDiff_toFun := contDiff_lowerMap.contMDiff
            contMDiff_invFun := fun q => ?_ }, fun p => rfl⟩
  obtain ⟨p, rfl⟩ := bijective_lowerMap.2 q
  have h := SupportedIsotopy.contMDiffAt_invFunOn (I := 𝓘(ℝ, ℝ × ℂ)) (J := 𝓘(ℝ, ℝ × ℂ))
    (j := lowerMap) isOpen_univ (fun p _ => BoundarylessManifold.isInteriorPoint)
    contDiff_lowerMap.contMDiff.contMDiffOn bijective_lowerMap.1.injOn
    (fun p _ => bijective_mfderiv_lowerMap p) (mem_univ p)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  obtain ⟨r', rfl⟩ := bijective_lowerMap.2 r
  rw [bijective_lowerMap.1.injOn.leftInvOn_invFunOn (mem_univ r')]
  exact Equiv.ofBijective_symm_apply_apply _ _ _

/-- The turn commutes with the untwisted flip. -/
theorem turn_flip_comm (b : Bool) (p : ℝ × ℂ) :
    turn b (stdFlip false p) = stdFlip false (turn b p) := by
  rw [turn_stdFlip b b false p]
  simp

/-- **Separation at a node.**  For a slot `σ` other than `0` there is a vertical diffeomorphism of
the model which fixes the tube at slot `0` and the flipped inner cylinder, carries the tube at
slot `σ` to heights above `91/100` in absolute value, and brings no point from outside the heights
up to `91/100` into them. -/
theorem exists_nodeShear {σ : Fin 3} (hσ : σ ≠ 0) :
    ∃ Ψ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
      (∀ p, (Ψ p).2 = p.2) ∧
      (∀ p ∈ tubeRegion ∪ stdFlip false '' innerCylinder, Ψ p = p) ∧
      (∀ p ∈ tubeRegion, 91 / 100 < |(Ψ (slotRot σ p)).1|) ∧
      ∀ p, |(Ψ p).1| ≤ 91 / 100 → |p.1| ≤ 92 / 100 := by
  obtain ⟨L, hL⟩ := exists_lowerDiffeomorph
  have hfix : ∀ p ∈ tubeRegion ∪ stdFlip false '' innerCylinder, lowerMap p = p := by
    intro p hp
    by_cases hw : ringWeight p.2 = 0
    · simp [lowerMap, hw]
    · obtain ⟨hb, hb'⟩ := ringWeight_support hw
      rcases hp with hp | hp
      · obtain ⟨t1, t2, t3⟩ := heightPoly_tube hp
        have h := heightPoly_sub_nextHeight (le_trans (by norm_num) t2)
          (t3.trans (by norm_num)) hb hb'
        have h1 := (abs_le.1 t1).1
        refine Prod.ext ?_ rfl
        simp only [lowerMap, step_of_ge (show (1 / 10 : ℝ) < 1 / 5 by norm_num)
          (show 1 / 5 ≤ p.1 - nextHeight p.2 by linarith)]
        ring
      · exfalso
        have h1 : (21 / 10 : ℝ) ≤ p.2.re :=
          re_of_mem_flip_endCylinder (image_mono innerCylinder_subset hp)
        have h2 : ((0 : ℝ), conj (slotDir 1) * p.2) ∈ endCylinder := by
          refine ⟨by norm_num, ?_⟩
          rw [← Complex.sq_norm] at hb'
          exact (le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) hb').trans (by norm_num)
        have h3 := re_of_mem_slotRot_endCylinder (σ := 1) (by decide) h2
        simp only [slotRot] at h3
        rw [slotDir_mul_conj_cancel] at h3
        linarith
  have hrot : ∀ p ∈ tubeRegion, (lowerMap (slotRot 1 p)).1 < -(91 / 100) := by
    intro p hp
    obtain ⟨t1, t2, t3⟩ := heightPoly_tube hp
    obtain ⟨t0, -, -⟩ := tubeRegion_bounds hp
    have e : conj (slotDir 1) * (slotRot 1 p).2 = p.2 := by
      show conj (slotDir 1) * (slotDir 1 * p.2) = p.2
      rw [← mul_assoc, mul_comm (conj (slotDir 1)), slotDir_mul_conj, one_mul]
    have hw : ringWeight (slotRot 1 p).2 = 1 := by
      rw [ringWeight, e, step_of_ge (a := (192 / 100 : ℝ) ^ 2) (by norm_num) t2,
        step_of_le (a := (206 / 100 : ℝ) ^ 2) (by norm_num) t3]
      ring
    have hH : nextHeight (slotRot 1 p).2 = heightPoly p.2 := by rw [nextHeight, e]
    have h1 := (abs_le.1 t1).2
    have h2 := (abs_le.1 t0).2
    have hs := step_of_le (show (1 / 10 : ℝ) < 1 / 5 by norm_num)
      (show (slotRot 1 p).1 - nextHeight (slotRot 1 p).2 ≤ 1 / 10 by
        rw [hH]; simp only [slotRot]; linarith)
    simp only [lowerMap, hw, hs]
    simp only [slotRot]
    linarith
  have hback : ∀ p, |(lowerMap p).1| ≤ 91 / 100 → |p.1| ≤ 92 / 100 := by
    intro p hp
    obtain ⟨h1, h2⟩ := abs_le.1 hp
    by_contra hc
    by_cases hw : ringWeight p.2 = 0
    · exact hc (by simp [lowerMap, hw] at hp; linarith)
    have hH := abs_le.1 (abs_nextHeight_le hw)
    rcases lt_or_ge (92 / 100) p.1 with hpos | hneg
    · have hs := step_of_ge (show (1 / 10 : ℝ) < 1 / 5 by norm_num)
        (show 1 / 5 ≤ p.1 - nextHeight p.2 by linarith)
      simp only [lowerMap, hs] at h2
      linarith
    · have h3 : p.1 < -(92 / 100) := by
        by_contra h
        exact hc (abs_le.2 ⟨not_lt.1 h, hneg⟩)
      have h0 := step_le_one (1 / 10) (1 / 5) (p.1 - nextHeight p.2)
      have h4 := mul_nonneg (ringWeight_mem p.2).1 (sub_nonneg.2 h0)
      simp only [lowerMap] at h1
      linarith
  by_cases hσ1 : σ = 1
  · subst hσ1
    refine ⟨L, fun p => by rw [hL]; rfl, fun p hp => by rw [hL]; exact hfix p hp,
      fun p hp => ?_, fun p => by rw [hL]; exact hback p⟩
    rw [hL, lt_abs]
    right
    linarith [hrot p hp]
  · obtain rfl : σ = -1 := by revert hσ hσ1; revert σ; decide
    let T : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
      { toFun := turn true
        invFun := turn true
        left_inv := turn_turn true
        right_inv := turn_turn true
        contMDiff_toFun := (contDiff_turn true).contMDiff
        contMDiff_invFun := (contDiff_turn true).contMDiff }
    have hTfix : ∀ p ∈ tubeRegion ∪ stdFlip false '' innerCylinder,
        turn true p ∈ tubeRegion ∪ stdFlip false '' innerCylinder := by
      rintro p (hp | ⟨q, hq, rfl⟩)
      · exact Or.inl (turn_mem_tubeRegion true hp)
      · exact Or.inr ⟨turn true q, turn_mem_cylinder true hq, (turn_flip_comm true q).symm⟩
    refine ⟨(T.trans L).trans T, fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · show (turn true (L (turn true p))).2 = p.2
      rw [hL]
      simp [turn, turnOver, lowerMap]
    · show turn true (L (turn true p)) = p
      rw [hL, hfix _ (hTfix p hp), turn_turn]
    · show 91 / 100 < |(turn true (L (turn true (slotRot (-1) p)))).1|
      rw [hL, turn_slotRot]
      have h := hrot _ (turn_mem_tubeRegion true hp)
      have e : ∀ q : ℝ × ℂ, (turn true q).1 = -q.1 := fun q => rfl
      rw [e, abs_neg, lt_abs]
      right
      simp only [if_true, neg_neg]
      linarith
    · have h : |(lowerMap (turn true p)).1| ≤ 91 / 100 := by
        have h' : |(turn true (L (turn true p))).1| ≤ 91 / 100 := hp
        rw [hL] at h'
        simpa [turn, turnOver] using h'
      simpa [turn, turnOver] using hback _ h

end Clasper.TreeSurgery
