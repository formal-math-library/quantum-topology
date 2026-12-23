/-
From the first-order part of the Clifford tubes to the Clifford tubes: a family of tubes with
fixed cores.
-/
import Canon.Lemmas.Clasper.ClaspFamily
import Canon.Lemmas.Clasper.TubeStage
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Blending the linear tubes into the Clifford tubes

`Clasper.claspTube c b` are the two tubes of the Hopf link in Clifford position, seen through the
affine map `Clasper.hopfXi` (the tube `b = true` with both coordinates reflected), and
`Clasper.claspAff c b` are their first-order parts across the cores: the tubes of the curves
`Clasper.claspCore 1 b` with the frames `Clasper.claspFrame₁ 1 b`, `Clasper.claspFrame₂ 1 b`, in
the parameter `Clasper.hopfAngle` and with the frames scaled by `Clasper.claspScale c`.  The
family `Clasper.claspBlend c u b` passes from the second to the first on the discs of radius `1`,
keeping the cores and the derivative along the cores.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Clasper

/-- The tubes of the Hopf link in Clifford position, seen through the affine map
`Clasper.hopfXi`; the tube `b = true` is taken with both coordinates reflected. -/
def claspTube (c : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  if b then hopfXi (hopfTube c true (-x.1, (starRingEnd ℂ) x.2)) else hopfXi (hopfTube c false x)

/-- The scale `2c/(√2 - cos t)` of the frame of the tube `Clasper.claspTube c b` at the
parameter `t`. -/
def claspScale (c t : ℝ) : ℝ := 2 * c / (Real.sqrt 2 - Real.cos t)

/-- The first-order part of the tube `Clasper.claspTube c b` across its core. -/
def claspAff (c : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  affTube (claspCore 1 b) (claspFrame₁ 1 b) (claspFrame₂ 1 b)
    (hopfAngle x.1, (claspScale c x.1 : ℂ) * x.2)

/-- The family from the first-order part (`u = 0`) to the tube itself on the discs of radius `1`
(`u = 1`): the difference of the two is added with the factor `u` times a cut-off function of
`‖w‖²` which is `1` up to `1` and `0` from `4` on. -/
def claspBlend (c u : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  claspAff c b x + (u * Real.smoothTransition ((4 - ‖x.2‖ ^ 2) / 3)) •
    (claspTube c b x - claspAff c b x)

/-! ### Smoothness -/

/-- The affine map `Clasper.hopfXi` is smooth. -/
theorem contDiff_hopfXi : ContDiff ℝ ∞ hopfXi := by
  have h : hopfXi = fun p : ℝ × ℂ => (p.1 + p.2.im,
      ((1 + Real.sqrt 2 - Real.sqrt 2 * p.2.re : ℝ) : ℂ) + ((2 * p.1 : ℝ) : ℂ) * Complex.I) := by
    funext p
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [hopfXi]
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  rw [h]
  exact (contDiff_fst.add him).prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul hre))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const))

/-- The scale of the frames is smooth. -/
theorem contDiff_claspScale (c : ℝ) : ContDiff ℝ ∞ (claspScale c) :=
  contDiff_const.div (contDiff_const.sub Real.contDiff_cos) fun t => (sqrt_two_sub_cos_pos t).ne'

/-- The scale of the frames is `2π`-periodic. -/
theorem claspScale_add_two_pi (c t : ℝ) : claspScale c (t + 2 * Real.pi) = claspScale c t := by
  simp [claspScale]

theorem contDiff_claspAff (c : ℝ) (b : Bool) : ContDiff ℝ ∞ (claspAff c b) := by
  have hone : ContDiff ℝ ∞ fun t : ℝ => ((1 : ℝ), t) := contDiff_const.prodMk contDiff_id
  have hcore : ContDiff ℝ ∞ (claspCore 1 b) := (contDiff_claspCore b).comp hone
  have h1 : ContDiff ℝ ∞ (claspFrame₁ 1 b) := (contDiff_claspFrame₁ b).comp hone
  have h2 : ContDiff ℝ ∞ (claspFrame₂ 1 b) := (contDiff_claspFrame₂ b).comp hone
  have hang : ContDiff ℝ ∞ fun x : ℝ × ℂ => hopfAngle x.1 := contDiff_hopfAngle.comp contDiff_fst
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℂ => (claspScale c x.1 : ℂ) * x.2 :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_claspScale c).comp contDiff_fst)).mul contDiff_snd
  unfold claspAff affTube
  exact ((hcore.comp hang).add ((Complex.reCLM.contDiff.comp hw).smul (h1.comp hang))).add
    ((Complex.imCLM.contDiff.comp hw).smul (h2.comp hang))

/-- The tubes are smooth on the discs of radius `1/c`. -/
theorem contDiffOn_claspTube {c : ℝ} (hc : 0 < c) (b : Bool) :
    ContDiffOn ℝ ∞ (claspTube c b) {x : ℝ × ℂ | c * ‖x.2‖ < 1} := by
  cases b
  · have h : claspTube c false = fun x => hopfXi (hopfTube c false x) := by
      funext x
      simp [claspTube]
    rw [h]
    refine contDiff_hopfXi.comp_contDiffOn ((contDiffOn_hopfTube c false).mono fun x hx => ?_)
    change |c| * ‖x.2‖ < 1
    rw [abs_of_pos hc]
    exact hx
  · have h : claspTube c true = fun x : ℝ × ℂ =>
        hopfXi (hopfTube c true (-x.1, (starRingEnd ℂ) x.2)) := by
      funext x
      simp [claspTube]
    rw [h]
    have hr : ContDiff ℝ ∞ fun x : ℝ × ℂ => (-x.1, (starRingEnd ℂ) x.2) :=
      contDiff_fst.neg.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)
    refine contDiff_hopfXi.comp_contDiffOn
      ((contDiffOn_hopfTube c true).comp hr.contDiffOn fun x hx => ?_)
    change |c| * ‖(starRingEnd ℂ) x.2‖ < 1
    rw [abs_of_pos hc, RCLike.norm_conj]
    exact hx

/-- The cut-off function of the family is smooth. -/
theorem contDiff_smoothTransition_norm_sq :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => Real.smoothTransition ((4 - ‖p.2.2‖ ^ 2) / 3) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))).div_const 3)

/-- The family is smooth in all variables if the tubes are defined on the discs of radius `4`. -/
theorem contDiff_claspBlend {c : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => claspBlend c p.1 b p.2 := by
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => claspAff c b p.2 :=
    (contDiff_claspAff c b).comp contDiff_snd
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, t, w⟩
  by_cases hw : ‖w‖ < 4
  · -- the tube is smooth here
    have hopen : IsOpen {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < 4} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const
    have hT : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => claspTube c b p.2)
        {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < 4} := by
      refine (contDiffOn_claspTube hc b).comp contDiff_snd.contDiffOn fun p hp => ?_
      have hp' : ‖p.2.2‖ < 4 := hp
      change c * ‖p.2.2‖ < 1
      nlinarith [norm_nonneg p.2.2]
    have hB : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℂ => claspBlend c p.1 b p.2)
        {p : ℝ × ℝ × ℂ | ‖p.2.2‖ < 4} :=
      hA.contDiffOn.add ((contDiff_fst.mul contDiff_smoothTransition_norm_sq).contDiffOn.smul
        (hT.sub hA.contDiffOn))
    exact hB.contDiffAt (hopen.mem_nhds hw)
  · -- the cut-off vanishes here
    have hopen : IsOpen {p : ℝ × ℝ × ℂ | 2 < ‖p.2.2‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_snd.comp continuous_snd))
    have hmem : ((u, t, w) : ℝ × ℝ × ℂ) ∈ {p : ℝ × ℝ × ℂ | 2 < ‖p.2.2‖} := by
      change 2 < ‖w‖
      linarith [not_lt.1 hw]
    refine hA.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hp' : 2 < ‖p.2.2‖ := hp
    have h0 : Real.smoothTransition ((4 - ‖p.2.2‖ ^ 2) / 3) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith)
    simp [claspBlend, h0]

/-! ### The values of the family -/

theorem claspAff_add_two_pi (c : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    claspAff c b (t + 2 * Real.pi, w) = claspAff c b (t, w) := by
  simp only [claspAff, affTube, hopfAngle_add_two_pi, claspScale_add_two_pi, claspCore_add_two_pi,
    claspFrame₁_add_two_pi, claspFrame₂]

theorem claspTube_add_two_pi (c : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    claspTube c b (t + 2 * Real.pi, w) = claspTube c b (t, w) := by
  cases b
  · simp only [claspTube, Bool.false_eq_true, if_false, hopfTube_add_two_pi]
  · have h : hopfTube c true (-(t + 2 * Real.pi), (starRingEnd ℂ) w) =
        hopfTube c true (-t, (starRingEnd ℂ) w) := by
      rw [← hopfTube_add_two_pi c true (-(t + 2 * Real.pi))]
      congr 2
      ring
    simp only [claspTube, if_true, h]

theorem claspBlend_add_two_pi (c u : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    claspBlend c u b (t + 2 * Real.pi, w) = claspBlend c u b (t, w) := by
  simp only [claspBlend, claspAff_add_two_pi, claspTube_add_two_pi]

theorem claspAff_zero_right (c : ℝ) (b : Bool) (t : ℝ) :
    claspAff c b (t, 0) = claspCore 1 b (hopfAngle t) := by
  simp [claspAff, affTube]

theorem claspTube_zero_right (c : ℝ) (b : Bool) (t : ℝ) :
    claspTube c b (t, 0) = claspCore 1 b (hopfAngle t) := by
  cases b
  · simp only [claspTube, Bool.false_eq_true, if_false, hopfXi_hopfTube_false_zero]
  · simp only [claspTube, if_true, map_zero, hopfXi_hopfTube_true_zero]

/-- All members of the family have the same cores. -/
theorem claspBlend_zero_right (c u : ℝ) (b : Bool) (t : ℝ) :
    claspBlend c u b (t, 0) = claspCore 1 b (hopfAngle t) := by
  simp only [claspBlend, claspAff_zero_right, claspTube_zero_right, sub_self, smul_zero, add_zero]

theorem claspBlend_zero_left (c : ℝ) (b : Bool) (x : ℝ × ℂ) :
    claspBlend c 0 b x = claspAff c b x := by
  simp [claspBlend]

/-- At `u = 1` the family is the tube itself on the discs of radius `1`. -/
theorem claspBlend_one (c : ℝ) (b : Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    claspBlend c 1 b (t, w) = claspTube c b (t, w) := by
  have h1 : Real.smoothTransition ((4 - ‖w‖ ^ 2) / 3) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w])
  simp [claspBlend, h1]

/-! ### The derivative along the cores -/

/-- The derivative of the first-order part across the core. -/
theorem hasDerivAt_claspAff (c : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    HasDerivAt (fun ε : ℝ => claspAff c b ((t, 0) + ε • ((0, w) : ℝ × ℂ)))
      (claspScale c t •
        (w.re • claspFrame₁ 1 b (hopfAngle t) + w.im • claspFrame₂ 1 b (hopfAngle t))) 0 := by
  have h : ∀ ε : ℝ, claspAff c b ((t, 0) + ε • ((0, w) : ℝ × ℂ)) =
      claspCore 1 b (hopfAngle t) + ε • (claspScale c t •
        (w.re • claspFrame₁ 1 b (hopfAngle t) + w.im • claspFrame₂ 1 b (hopfAngle t))) := by
    intro ε
    simp only [claspAff, affTube, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, zero_add,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_add, smul_smul]
    rw [add_assoc]
    congr 2 <;> congr 1 <;> ring
  simp_rw [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (claspScale c t •
    (w.re • claspFrame₁ 1 b (hopfAngle t) + w.im • claspFrame₂ 1 b (hopfAngle t)))).const_add
      (claspCore 1 b (hopfAngle t))

/-- The derivative of the tube across the core is that of its first-order part. -/
theorem hasDerivAt_claspTube (c : ℝ) (b : Bool) (t : ℝ) (w : ℂ) :
    HasDerivAt (fun ε : ℝ => claspTube c b ((t, 0) + ε • ((0, w) : ℝ × ℂ)))
      (claspScale c t •
        (w.re • claspFrame₁ 1 b (hopfAngle t) + w.im • claspFrame₂ 1 b (hopfAngle t))) 0 := by
  cases b
  · have h : ∀ ε : ℝ, claspTube c false ((t, 0) + ε • ((0, w) : ℝ × ℂ)) =
        hopfXi (hopfTube c false (t, (ε : ℂ) * w)) := by
      intro ε
      simp [claspTube]
    simp_rw [h]
    exact hasDerivAt_hopfXi_hopfTube_false c t w
  · have h : ∀ ε : ℝ, claspTube c true ((t, 0) + ε • ((0, w) : ℝ × ℂ)) =
        hopfXi (hopfTube c true (-t, (ε : ℂ) * (starRingEnd ℂ) w)) := by
      intro ε
      simp [claspTube]
    simp_rw [h]
    exact hasDerivAt_hopfXi_hopfTube_true c t w

/-- All members of the family have the same derivative along the cores. -/
theorem fderiv_claspBlend_zero {c : ℝ} (hc : 0 < c) (u : ℝ) (b : Bool) (t : ℝ) :
    fderiv ℝ (claspBlend c u b) (t, 0) = fderiv ℝ (claspAff c b) (t, 0) := by
  -- the difference of the tube and its first-order part, near the core
  have hopen : IsOpen {x : ℝ × ℂ | c * ‖x.2‖ < 1} :=
    isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_snd)) continuous_const
  have hmem : ((t, 0) : ℝ × ℂ) ∈ {x : ℝ × ℂ | c * ‖x.2‖ < 1} := by
    change c * ‖(0 : ℂ)‖ < 1
    simp
  have hAd : DifferentiableAt ℝ (claspAff c b) (t, 0) :=
    (contDiff_claspAff c b).differentiable (by simp) _
  have hTd : DifferentiableAt ℝ (claspTube c b) (t, 0) :=
    ((contDiffOn_claspTube hc b).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hDd : DifferentiableAt ℝ (fun x => claspTube c b x - claspAff c b x) (t, 0) := hTd.sub hAd
  have hD0 : fderiv ℝ (fun x => claspTube c b x - claspAff c b x) (t, 0) = 0 := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨s, w⟩ := p
    have hsplit : ((s, w) : ℝ × ℂ) = (s, 0) + (0, w) := by simp
    rw [hsplit, map_add]
    have e1 : fderiv ℝ (fun x => claspTube c b x - claspAff c b x) (t, 0) (s, 0) = 0 := by
      refine fderiv_apply_eq_of_hasDerivAt hDd ?_
      have h : ∀ ε : ℝ, claspTube c b ((t, 0) + ε • ((s, 0) : ℝ × ℂ)) -
          claspAff c b ((t, 0) + ε • ((s, 0) : ℝ × ℂ)) = 0 := by
        intro ε
        simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, claspTube_zero_right,
          claspAff_zero_right, sub_self]
      simp_rw [h]
      exact hasDerivAt_const _ _
    have e2 : fderiv ℝ (fun x => claspTube c b x - claspAff c b x) (t, 0) (0, w) = 0 := by
      refine fderiv_apply_eq_of_hasDerivAt hDd ?_
      have h := (hasDerivAt_claspTube c b t w).sub (hasDerivAt_claspAff c b t w)
      rw [sub_self] at h
      exact h
    rw [e1, e2]
    simp
  have hχ : DifferentiableAt ℝ
      (fun x : ℝ × ℂ => u * Real.smoothTransition ((4 - ‖x.2‖ ^ 2) / 3)) (t, 0) := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => u * Real.smoothTransition ((4 - ‖x.2‖ ^ 2) / 3) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const 3))
    exact h.differentiable (by simp) _
  have h1 := hAd.hasFDerivAt.add (hχ.hasFDerivAt.smul hDd.hasFDerivAt)
  have h2 : HasFDerivAt (claspBlend c u b) _ (t, 0) := h1
  rw [h2.fderiv, hD0]
  simp [claspTube_zero_right, claspAff_zero_right]

end Clasper
