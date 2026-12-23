/-
A tube about the branch circle of the double cover of the trefoil, adapted to the torus bundle.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CoverMap
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn

/-!
# The tube about the branch circle

With `G` the root near one of `G² (G - 1) = -d⁶ c² / u⁶` the triples `(d³ c, i G u³, G u²)` solve
`X² + z² + w³ = 0`.  Scaled onto the sphere they form a tube about the branch circle in which the
phase of the root is the phase of `c`.

## Main definitions

* `Knot.CassonGordon.Hex.tubeRoot`, `Knot.CassonGordon.Hex.tubeScale`,
  `Knot.CassonGordon.Hex.innerRadius`.
* `Knot.CassonGordon.Hex.liftPoint`: the parametrisation.

## Main results

* `Knot.CassonGordon.Hex.exists_liftPartialDiffeomorph`: the tube.
* `Knot.CassonGordon.Hex.liftPoint_zero`: its core lifts the parametrisation of the knot.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff PeriodPair Real

noncomputable section

namespace Knot.CassonGordon.Hex

/-- A root near one of `G² (G - 1) = η`, on a small disc. -/
theorem exists_tubeRoot : ∃ (r : ℝ) (G : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ G (ball 0 r) ∧
    G 0 = 1 ∧ ∀ η ∈ ball (0 : ℂ) r, G η ^ 2 * (G η - 1) = η ∧ 1 / 2 ≤ ‖G η‖ := by
  have hf : AnalyticAt ℂ (fun v : ℂ => v ^ 2 * (v - 1)) 1 :=
    (analyticAt_id.pow 2).mul (analyticAt_id.sub analyticAt_const)
  have hd : HasDerivAt (fun v : ℂ => v ^ 2 * (v - 1)) 1 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℂ)).fun_mul ((hasDerivAt_id (1 : ℂ)).sub_const 1)
  obtain ⟨-, r, G, -, hr, h0, hGa, hG, -⟩ :=
    exists_inverse hf (by rw [hd.deriv]; norm_num) (by norm_num)
  have hev : ∀ᶠ η in 𝓝 (0 : ℂ), 1 / 2 ≤ ‖G η‖ :=
    ((hGa 0 (mem_ball_self hr)).continuousAt.norm).eventually
      (le_mem_nhds (by simp only [h0, norm_one]; norm_num))
  obtain ⟨r', hr', hball⟩ := Metric.mem_nhds_iff.1 hev
  exact ⟨min r r', G, lt_min hr hr', hGa.mono (ball_subset_ball (min_le_left _ _)), h0,
    fun η hη => ⟨hG η (ball_subset_ball (min_le_left _ _) hη),
      hball (ball_subset_ball (min_le_right _ _) hη)⟩⟩

/-- The radius of the root. -/
def rootRadius : ℝ := exists_tubeRoot.choose

/-- The root near one of `G² (G - 1) = η`. -/
def tubeRoot : ℂ → ℂ := exists_tubeRoot.choose_spec.choose

theorem rootRadius_pos : 0 < rootRadius := exists_tubeRoot.choose_spec.choose_spec.1

theorem analyticOnNhd_tubeRoot : AnalyticOnNhd ℂ tubeRoot (ball 0 rootRadius) :=
  exists_tubeRoot.choose_spec.choose_spec.2.1

theorem tubeRoot_zero : tubeRoot 0 = 1 := exists_tubeRoot.choose_spec.choose_spec.2.2.1

theorem tubeRoot_spec {η : ℂ} (h : η ∈ ball (0 : ℂ) rootRadius) :
    tubeRoot η ^ 2 * (tubeRoot η - 1) = η ∧ 1 / 2 ≤ ‖tubeRoot η‖ :=
  exists_tubeRoot.choose_spec.choose_spec.2.2.2 η h

theorem tubeRoot_ne_zero {η : ℂ} (h : η ∈ ball (0 : ℂ) rootRadius) : tubeRoot η ≠ 0 := fun e => by
  have := (tubeRoot_spec h).2
  rw [e, norm_zero] at this
  norm_num at this

/-- The sections at the cusps have small values of `℘` for small slopes. -/
theorem exists_slopeBound : ∃ ε : ℝ, 0 < ε ∧ ε ≤ sections.r ∧ ε ≤ 1 / 4 ∧
    ∀ j : Fin 3, j ≠ 0 → ∀ S : ℂ, ‖S‖ < ε → ‖℘[periods] (sections.φ j S)‖ < 1 := by
  have hev : ∀ j : Fin 3, j ≠ 0 →
      ∀ᶠ S in 𝓝 (0 : ℂ), ‖℘[periods] (sections.φ j S)‖ < 1 := by
    intro j hj
    have hp : wp (fixedPoint j) = 0 := by
      rw [fixedPoint_eq]
      fin_cases j
      · exact absurd rfl hj
      · exact wp_cusp
      · exact (wp_eq_zero_iff (neg_ne_zero.2 cusp_ne_zero)).2 (Or.inr rfl)
    have hl : fixedLift j ∉ hexLattice := fun h => hj (fixedPoint_injective (by
      simp only [fixedPoint, classOf_eq_iff]
      simpa [fixedLift] using neg_mem h))
    have h0 : ℘[periods] (fixedLift j) = 0 := by
      rwa [fixedPoint, classOf, wp_proj, ContinuousLinearEquiv.apply_symm_apply] at hp
    have hc : ContinuousAt (fun S => ‖℘[periods] (sections.φ j S)‖) 0 :=
      ((periods.analyticOnNhd_weierstrassP _ hl).continuousAt.comp_of_eq
        (sections.analytic_φ j 0 (mem_ball_self sections.r_pos)).continuousAt
        (sections.φ_zero j)).norm
    exact hc.eventually (gt_mem_nhds (by simp [sections.φ_zero, h0]))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((hev 1 (by decide)).and (hev 2 (by decide)))
  refine ⟨min ρ (min sections.r (1 / 4)), lt_min hρ (lt_min sections.r_pos (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    fun j hj S hS => ?_⟩
  have h := hball (mem_ball_zero_iff.2 (hS.trans_le (min_le_left _ _)))
  fin_cases j
  · exact absurd rfl hj
  · exact h.1
  · exact h.2

/-- A bound on the slopes met inside the tube. -/
def slopeBound : ℝ := exists_slopeBound.choose

theorem slopeBound_pos : 0 < slopeBound := exists_slopeBound.choose_spec.1

theorem slopeBound_le : slopeBound ≤ sections.r ∧ slopeBound ≤ 1 / 4 :=
  ⟨exists_slopeBound.choose_spec.2.1, exists_slopeBound.choose_spec.2.2.1⟩

theorem norm_wp_section_lt {j : Fin 3} (hj : j ≠ 0) {S : ℂ} (hS : ‖S‖ < slopeBound) :
    ‖℘[periods] (sections.φ j S)‖ < 1 :=
  exists_slopeBound.choose_spec.2.2.2 j hj S hS

/-- The radius inside which the tube is squeezed by the cube. -/
def innerRadius : ℝ := Real.exp (-1)

theorem innerRadius_pos : 0 < innerRadius := Real.exp_pos _

theorem innerRadius_lt_one : innerRadius < 1 := Real.exp_lt_one_iff.2 (by norm_num)

/-- A scale of the tube small enough for the root and for the sections. -/
theorem exists_tubeScale : ∃ d : ℝ, 0 < d ∧ 4 * d ^ 6 < rootRadius ∧
    ‖coefZ‖ * innerRadius / ‖coefW‖ * d < slopeBound := by
  have h1 : ∀ᶠ d in 𝓝 (0 : ℝ), 4 * d ^ 6 < rootRadius :=
    (by fun_prop : Continuous fun d : ℝ => 4 * d ^ 6).continuousAt.eventually
      (gt_mem_nhds (by simpa using rootRadius_pos))
  have h2 : ∀ᶠ d in 𝓝 (0 : ℝ), ‖coefZ‖ * innerRadius / ‖coefW‖ * d < slopeBound :=
    (continuous_const_mul (‖coefZ‖ * innerRadius / ‖coefW‖)).continuousAt.eventually
      (gt_mem_nhds (by simpa using slopeBound_pos))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
  have h := hball (mem_ball_zero_iff.2 (show ‖ρ / 2‖ < ρ by
    rw [Real.norm_of_nonneg (half_pos hρ).le]; exact half_lt_self hρ))
  exact ⟨ρ / 2, half_pos hρ, h.1, h.2⟩

/-- The scale of the tube. -/
def tubeScale : ℝ := exists_tubeScale.choose

theorem tubeScale_pos : 0 < tubeScale := exists_tubeScale.choose_spec.1

theorem tubeScale_spec : 4 * tubeScale ^ 6 < rootRadius ∧
    ‖coefZ‖ * innerRadius / ‖coefW‖ * tubeScale < slopeBound :=
  exists_tubeScale.choose_spec.2

/-- The argument of the root at an angle and a disc coordinate. -/
def liftEta (q : ℂ × ℂ) : ℂ := -((tubeScale : ℂ) ^ 6 * q.2 ^ 2 / q.1 ^ 6)

/-- The first coordinate of the triple. -/
def liftZ (q : ℂ × ℂ) : ℂ := Complex.I * tubeRoot (liftEta q) * q.1 ^ 3

/-- The second coordinate of the triple. -/
def liftW (q : ℂ × ℂ) : ℂ := tubeRoot (liftEta q) * q.1 ^ 2

/-- The point of four-space and root at an angle and a disc coordinate. -/
def liftVal (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (unitPoint (liftZ q) (liftW q),
    (√(weight (unitPoint (liftZ q) (liftW q))) * scale (liftZ q) (liftW q) ^ 3 *
      tubeScale ^ 3 : ℝ) * q.2)

theorem norm_liftEta {q : ℂ × ℂ} (hu : ‖q.1‖ = 1) :
    ‖liftEta q‖ = tubeScale ^ 6 * ‖q.2‖ ^ 2 := by
  simp [liftEta, hu, abs_of_pos tubeScale_pos]

theorem liftEta_mem {q : ℂ × ℂ} (hu : ‖q.1‖ = 1) (hc : ‖q.2‖ < 2) :
    liftEta q ∈ ball (0 : ℂ) rootRadius := by
  rw [mem_ball_zero_iff, norm_liftEta hu]
  have h6 := pow_pos tubeScale_pos 6
  have : ‖q.2‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg q.2]
  nlinarith [tubeScale_spec.1]

theorem liftW_ne_zero {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftW q ≠ 0 :=
  mul_ne_zero (tubeRoot_ne_zero hη) (pow_ne_zero 2 hu)

/-- **The triple solves the equation.** -/
theorem lift_equation {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    ((tubeScale : ℂ) ^ 3 * q.2) ^ 2 + liftZ q ^ 2 + liftW q ^ 3 = 0 := by
  have h := (tubeRoot_spec hη).1
  have h2 : liftEta q * q.1 ^ 6 = -((tubeScale : ℂ) ^ 6 * q.2 ^ 2) := by
    rw [liftEta, neg_mul, div_mul_cancel₀ _ (pow_ne_zero 6 hu)]
  simp only [liftZ, liftW]
  linear_combination q.1 ^ 6 * h + h2 + (tubeRoot (liftEta q) ^ 2 * q.1 ^ 6) * Complex.I_sq

theorem liftVal_mem {q : ℂ × ℂ} (hu : q.1 ≠ 0) (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftVal q ∈ cutOut.rootCover 2 := by
  refine (cutOut.mem_rootCover 2).2 ⟨unitPoint_mem (.inr (liftW_ne_zero hu hη)), ?_⟩
  show (liftVal q).2 ^ 2 = definingFunction _
  have hs : ((√(weight (unitPoint (liftZ q) (liftW q))) : ℝ) : ℂ) ^ 2 =
      (weight (unitPoint (liftZ q) (liftW q)) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (weight_pos _).le]
  rw [definingFunction]
  simp only [cusped, liftVal, unitPoint, fstC_point, sndC_point] at hs ⊢
  push_cast
  linear_combination ((scale (liftZ q) (liftW q) : ℂ) ^ 6 * (tubeScale : ℂ) ^ 6 * q.2 ^ 2) * hs +
    ((weight (point ((scale (liftZ q) (liftW q) : ℂ) ^ 3 * liftZ q)
      ((scale (liftZ q) (liftW q) : ℂ) ^ 2 * liftW q)) : ℂ) *
        (scale (liftZ q) (liftW q) : ℂ) ^ 6) * lift_equation hu hη

open Classical in
/-- The tube, with a point of the branch circle as junk value outside the domain. -/
def liftPoint (q : Circle × ℂ) : Cover :=
  if h : liftEta ((q.1 : ℂ), q.2) ∈ ball (0 : ℂ) rootRadius then
    ⟨liftVal ((q.1 : ℂ), q.2), liftVal_mem (Circle.coe_ne_zero _) h⟩
  else coverLift 0

theorem coe_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    (liftPoint q : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal ((q.1 : ℂ), q.2) := by
  rw [liftPoint, dif_pos (liftEta_mem (Circle.norm_coe _) hq)]

/-- The direction back from a point of the tube. -/
def liftTurn (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ := fstC v.1 / (Complex.I * sndC v.1)

/-- The disc coordinate back from a point of the tube. -/
def liftDisc (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ :=
  v.2 / ((√(weight v.1) * tubeScale ^ 3 * ‖liftTurn v‖ ^ 3 : ℝ) : ℂ)

theorem liftTurn_liftVal {q : ℂ × ℂ} (hu : q.1 ≠ 0)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) :
    liftTurn (liftVal q) = (scale (liftZ q) (liftW q) : ℂ) * q.1 := by
  have hμ : (scale (liftZ q) (liftW q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (scale_pos (.inr (liftW_ne_zero hu hη))).ne'
  have hG := tubeRoot_ne_zero hη
  simp only [liftTurn, liftVal, unitPoint, fstC_point, sndC_point]
  simp only [liftZ, liftW] at hμ ⊢
  field_simp

theorem liftDisc_liftVal {q : ℂ × ℂ} (hu : ‖q.1‖ = 1)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) : liftDisc (liftVal q) = q.2 := by
  have hu0 : q.1 ≠ 0 := fun h => by simp [h] at hu
  have hμ := scale_pos (.inr (liftW_ne_zero hu0 hη) : liftZ q ≠ 0 ∨ liftW q ≠ 0)
  rw [liftDisc, liftTurn_liftVal hu0 hη, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hμ.le]
  simp only [liftVal]
  have hpos : 0 < √(weight (unitPoint (liftZ q) (liftW q))) * tubeScale ^ 3 *
      scale (liftZ q) (liftW q) ^ 3 :=
    mul_pos (mul_pos (Real.sqrt_pos.2 (weight_pos _)) (pow_pos tubeScale_pos 3)) (pow_pos hμ 3)
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 hpos.ne')]
  push_cast
  ring

/-- **The tube is injective.** -/
theorem injOn_liftPoint : InjOn liftPoint ((univ : Set Circle) ×ˢ ball (0 : ℂ) 2) := by
  rintro ⟨u, c⟩ ⟨-, hc⟩ ⟨u', c'⟩ ⟨-, hc'⟩ he
  rw [mem_ball_zero_iff] at hc hc'
  have he' := congrArg Subtype.val he
  rw [coe_liftPoint hc, coe_liftPoint hc'] at he'
  have hη : liftEta ((u : ℂ), c) ∈ ball (0 : ℂ) rootRadius := liftEta_mem (Circle.norm_coe _) hc
  have hη' : liftEta ((u' : ℂ), c') ∈ ball (0 : ℂ) rootRadius := liftEta_mem (Circle.norm_coe _) hc'
  have h1 := congrArg liftTurn he'
  rw [liftTurn_liftVal (Circle.coe_ne_zero _) hη, liftTurn_liftVal (Circle.coe_ne_zero _) hη'] at h1
  have hμ := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero _) hη) :
    liftZ ((u : ℂ), c) ≠ 0 ∨ liftW ((u : ℂ), c) ≠ 0)
  have hμ' := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero _) hη') :
    liftZ ((u' : ℂ), c') ≠ 0 ∨ liftW ((u' : ℂ), c') ≠ 0)
  have hn := congrArg norm h1
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hμ.le, Real.norm_of_nonneg hμ'.le] at hn
  rw [← hn] at h1
  refine Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hμ.ne') h1)) ?_
  have h2 := congrArg liftDisc he'
  rwa [liftDisc_liftVal (Circle.norm_coe _) hη, liftDisc_liftVal (Circle.norm_coe _) hη'] at h2

theorem contDiffAt_liftVal {q : ℂ × ℂ} (hu : q.1 ≠ 0)
    (hη : liftEta q ∈ ball (0 : ℂ) rootRadius) : ContDiffAt ℝ ∞ liftVal q := by
  have h6 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1 ^ 6)⁻¹) q :=
    (contDiffAt_fst.pow 6).inv (pow_ne_zero 6 hu)
  have he : ContDiffAt ℝ ∞ liftEta q := by
    unfold liftEta
    simp only [div_eq_mul_inv]
    exact ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul h6).neg
  have hG : ContDiffAt ℝ ∞ (fun p => tubeRoot (liftEta p)) q :=
    ((analyticOnNhd_tubeRoot _ hη).contDiffAt.restrict_scalars ℝ).comp q he
  have hz : ContDiffAt ℝ ∞ liftZ q := (contDiffAt_const.mul hG).mul (contDiffAt_fst.pow 3)
  have hw : ContDiffAt ℝ ∞ liftW q := hG.mul (contDiffAt_fst.pow 2)
  have hne : liftZ q ≠ 0 ∨ liftW q ≠ 0 := .inr (liftW_ne_zero hu hη)
  have hU : ContDiffAt ℝ ∞ (fun p => unitPoint (liftZ p) (liftW p)) q :=
    (contDiffAt_unitPoint hne).comp (f := fun p => (liftZ p, liftW p)) q (hz.prodMk hw)
  have hs : ContDiffAt ℝ ∞ (fun p => scale (liftZ p) (liftW p)) q :=
    (contDiffAt_scale hne).comp (f := fun p => (liftZ p, liftW p)) q (hz.prodMk hw)
  exact hU.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
    (((((contDiff_weight.contDiffAt).comp q hU).sqrt (weight_pos _).ne').mul (hs.pow 3)).mul
      contDiffAt_const)).mul contDiffAt_snd)

/-- The tube in the angle. -/
def liftCurve (q : ℝ × ℂ) : Cover := liftPoint (Circle.exp q.1, q.2)

theorem coe_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    (liftCurve q : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal (rotation q.1, q.2) := by
  rw [liftCurve, coe_liftPoint hq, Circle.coe_exp]
  rfl

theorem contDiffAt_liftVal_curve {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q :=
  (contDiffAt_liftVal (rotation_ne_zero q.1) (liftEta_mem (norm_rotation q.1) hq)).comp
    (f := fun p : ℝ × ℂ => (rotation p.1, p.2)) q
    ((contDiff_rotation.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)

theorem contMDiffAt_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ liftCurve q := by
  have hev : ∀ᶠ p in 𝓝 q,
      (liftCurve p : EuclideanSpace ℝ (Fin 4) × ℂ) = liftVal (rotation p.1, p.2) := by
    filter_upwards [(continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)] with p hp
    exact coe_liftCurve hp
  have h := contDiffAt_liftVal_curve hq
  refine Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val (cutOut.isSubmersiveLevelSet_rootCover 2)
    CutOut.finrank_rootEq ?_ (h.contMDiffAt.congr_of_eventuallyEq hev)
  exact tendsto_subtype_rng.2 ((h.continuousAt.congr (hev.mono fun p hp => hp.symm)).tendsto)

theorem injective_fderiv_liftVal_curve {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q) := by
  obtain ⟨t₀, c₀⟩ := q
  simp only at hq
  set F := fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)
  have hF : DifferentiableAt ℝ F (t₀, c₀) :=
    (contDiffAt_liftVal_curve (q := (t₀, c₀)) hq).differentiableAt (by simp)
  have hη : liftEta (rotation t₀, c₀) ∈ ball (0 : ℂ) rootRadius :=
    liftEta_mem (norm_rotation t₀) hq
  have hμ := scale_pos (.inr (liftW_ne_zero (rotation_ne_zero t₀) hη) :
    liftZ (rotation t₀, c₀) ≠ 0 ∨ liftW (rotation t₀, c₀) ≠ 0)
  have hw : Complex.I * sndC (F (t₀, c₀)).1 ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    simp only [F, liftVal, unitPoint, sndC_point]
    exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hμ.ne'))
      (liftW_ne_zero (rotation_ne_zero t₀) hη)
  have hturn : ContDiffAt ℝ ∞ liftTurn (F (t₀, c₀)) := by
    unfold liftTurn
    simp only [div_eq_mul_inv]
    exact (contDiff_fstC.contDiffAt.comp _ contDiffAt_fst).mul
      ((contDiffAt_const.mul (contDiff_sndC.contDiffAt.comp _ contDiffAt_fst)).inv hw)
  have hne : liftTurn (F (t₀, c₀)) ≠ 0 := by
    rw [liftTurn_liftVal (rotation_ne_zero t₀) hη]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hμ.ne') (rotation_ne_zero t₀)
  let back : EuclideanSpace ℝ (Fin 4) × ℂ → ℝ × ℂ := fun v =>
    (t₀ + (Complex.log (liftTurn v / rotation t₀)).im, liftDisc v)
  have hback : DifferentiableAt ℝ back (F (t₀, c₀)) := by
    refine DifferentiableAt.prodMk ?_ ?_
    · have hq' : DifferentiableAt ℝ (fun v => liftTurn v / rotation t₀) (F (t₀, c₀)) :=
        (hturn.differentiableAt (by simp)).mul_const _
      have hl : DifferentiableAt ℝ Complex.log (liftTurn (F (t₀, c₀)) / rotation t₀) := by
        refine (Complex.differentiableAt_log ?_).restrictScalars ℝ
        rw [liftTurn_liftVal (rotation_ne_zero t₀) hη, mul_div_assoc,
          div_self (rotation_ne_zero t₀), mul_one]
        exact Complex.ofReal_mem_slitPlane.2 hμ
      exact (DifferentiableAt.comp (g := Complex.imCLM) (F (t₀, c₀))
        Complex.imCLM.differentiableAt
          (DifferentiableAt.comp (g := Complex.log) (F (t₀, c₀)) hl hq')).const_add t₀
    · have hden : ContDiffAt ℝ ∞
          (fun v => ((√(weight v.1) * tubeScale ^ 3 * ‖liftTurn v‖ ^ 3 : ℝ) : ℂ))
          (F (t₀, c₀)) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _
          ((((contDiff_weight.contDiffAt).comp _ contDiffAt_fst).sqrt (weight_pos _).ne').mul
            contDiffAt_const |>.mul ((hturn.norm ℝ hne).pow 3))
      have hd0 : ((√(weight (F (t₀, c₀)).1) * tubeScale ^ 3 *
          ‖liftTurn (F (t₀, c₀))‖ ^ 3 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (mul_pos (mul_pos (Real.sqrt_pos.2 (weight_pos _))
          (pow_pos tubeScale_pos 3)) (pow_pos (norm_pos_iff.2 hne) 3)).ne'
      have : ContDiffAt ℝ ∞ liftDisc (F (t₀, c₀)) := by
        unfold liftDisc
        simp only [div_eq_mul_inv]
        exact contDiffAt_snd.mul (hden.inv hd0)
      exact this.differentiableAt (by simp)
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), back (F p) = p := by
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), ‖p.2‖ < 2 :=
      (continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, c₀), |p.1 - t₀| < π :=
      ((continuous_fst.sub continuous_const).abs).continuousAt.eventually
        (gt_mem_nhds (by simpa using Real.pi_pos))
    filter_upwards [h1, h2] with p hp hp'
    have hηp : liftEta (rotation p.1, p.2) ∈ ball (0 : ℂ) rootRadius :=
      liftEta_mem (norm_rotation p.1) hp
    refine Prod.ext ?_ (liftDisc_liftVal (norm_rotation p.1) hηp)
    show t₀ + _ = p.1
    rw [liftTurn_liftVal (rotation_ne_zero p.1) hηp, Complex.log_im, mul_div_assoc,
      show rotation p.1 / rotation t₀ = Complex.exp ((p.1 - t₀ : ℝ) * Complex.I) by
        rw [rotation, rotation, ← Complex.exp_sub]; congr 1; push_cast; ring,
      Complex.arg_real_mul _ (scale_pos (.inr (liftW_ne_zero (rotation_ne_zero p.1) hηp))),
      Complex.arg_exp_mul_I, toIocMod_eq_self _ |>.2 ⟨by linarith [(abs_lt.1 hp').1],
        by linarith [(abs_lt.1 hp').2]⟩]
    ring
  have h := (hback.hasFDerivAt.comp (t₀, c₀) hF.hasFDerivAt).unique
    ((hasFDerivAt_id (t₀, c₀)).congr_of_eventuallyEq hev)
  intro v v' hv
  have h1 := DFunLike.congr_fun h v
  have h2 := DFunLike.congr_fun h v'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
  rw [← h1, ← h2, hv]

theorem isLocalDiffeomorphAt_liftCurve {q : ℝ × ℂ} (hq : ‖q.2‖ < 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ liftCurve q := by
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 q, ‖p.2‖ < 2 :=
    (continuous_snd.norm).continuousAt.eventually (gt_mem_nhds hq)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' q) (hev.mono fun p hp => contMDiffAt_liftCurve hp) ?_
  have hcomp := mfderiv_comp q ((cutOut.contMDiff_val 2).mdifferentiableAt (by simp)
    (x := liftCurve q)) ((contMDiffAt_liftCurve hq).mdifferentiableAt (by simp))
  have he : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      ((Subtype.val : Cover → _) ∘ liftCurve) q =
      fderiv ℝ (fun p : ℝ × ℂ => liftVal (rotation p.1, p.2)) q := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (Subtype.val : Cover → _) ∘ liftCurve)
      (f := fun p : ℝ × ℂ => liftVal (rotation p.1, p.2))
      (hev.mono fun p hp => coe_liftCurve hp), mfderiv_eq_fderiv]
  set A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) liftCurve q
  have hA : Function.Injective A := fun v v' h => by
    refine injective_fderiv_liftVal_curve hq ?_
    rw [← he, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      (Subtype.val : Cover → _) (liftCurve q)) h
  exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hA⟩

theorem isLocalDiffeomorphAt_liftPoint {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ liftPoint q := by
  obtain ⟨u, c⟩ := q
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map Circle.exp id)
    (ψ := liftPoint) (w := (t, c))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (t, c)) ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact isLocalDiffeomorphAt_liftCurve (q := (t, c)) hq

/-- **The tube.** -/
theorem exists_liftPartialDiffeomorph :
    ∃ ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) Cover ∞,
      ν.source = (univ : Set Circle) ×ˢ ball (0 : ℂ) 2 ∧
        ν.target = liftPoint '' ((univ : Set Circle) ×ˢ ball (0 : ℂ) 2) ∧
          (ν : Circle × ℂ → Cover) = liftPoint :=
  Manifold.exists_partialDiffeomorph_of_injOn
    (fun _ hq => isLocalDiffeomorphAt_liftPoint (mem_ball_zero_iff.1 hq.2)) injOn_liftPoint
    (isOpen_univ.prod isOpen_ball)

/-- The root vanishes exactly on the core. -/
theorem liftPoint_snd_eq_zero_iff {q : Circle × ℂ} (hq : ‖q.2‖ < 2) :
    (liftPoint q : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0 ↔ q.2 = 0 := by
  rw [coe_liftPoint hq]
  have hμ := scale_pos (.inr (liftW_ne_zero (Circle.coe_ne_zero q.1)
    (liftEta_mem (q := ((q.1 : ℂ), q.2)) (Circle.norm_coe _) hq)) :
      liftZ ((q.1 : ℂ), q.2) ≠ 0 ∨ liftW ((q.1 : ℂ), q.2) ≠ 0)
  simp [liftVal, hμ.ne', tubeScale_pos.ne', (Real.sqrt_pos.2 (weight_pos _)).ne']

/-- **The core lifts the knot.** -/
theorem liftPoint_zero (t : ℝ) :
    (liftPoint (Circle.exp t, 0) : EuclideanSpace ℝ (Fin 4) × ℂ) = (tubeVal (t, 0), 0) := by
  have hz : liftVal (rotation t, 0) = (tubeVal (t, 0), 0) := by
    have hs : scale (Complex.I * rotation t ^ 3) (rotation t ^ 2) = sliceScale 0 := by
      refine scale_eq (sliceScale_pos 0) ?_
      have := sliceScale_equation 0
      simp only [sliceW_zero, map_one, mul_one] at this
      simp only [map_mul, map_pow, Complex.normSq_I, Complex.normSq_eq_norm_sq (rotation t),
        norm_rotation, one_pow, mul_one]
      exact this
    simp only [liftVal, liftZ, liftW, liftEta, mul_zero, zero_div, neg_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tubeRoot_zero, mul_one, one_mul, unitPoint,
      tubeVal, sliceW_zero, hs]
    simp [mul_assoc]
  rw [coe_liftPoint (by simp), Circle.coe_exp]
  exact hz

/-- Every point of the branch circle lies on the core. -/
theorem exists_liftPoint_zero_eq {x : Cover} (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 = 0) :
    ∃ u, liftPoint (u, 0) = x := by
  have hc : cutOut.proj 2 x ∈ knot.carrier := (cutOut.proj_mem_carrier_iff 2 x).2 hx
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hc
  refine ⟨Circle.exp t, Subtype.ext ?_⟩
  rw [liftPoint_zero]
  exact Prod.ext (congrArg Subtype.val ht) hx.symm

end Knot.CassonGordon.Hex

end
