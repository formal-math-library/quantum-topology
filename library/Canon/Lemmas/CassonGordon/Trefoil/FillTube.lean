/-
The tube about the core of the torus bundle that comes from the tube about the branch circle.
-/
import Canon.Lemmas.CassonGordon.Trefoil.Squeeze

/-!
# The tube about the core of the bundle

Over the time `t` the disc coordinate `c` goes to the point of slope `k e^{2πit} c̄` near the
origin of the torus.  The identification of the bundle with the cover carries this point to the
tube about the branch circle at the direction of `c`, with root of phase `e^{6πit}` and with the
radius cubed, so the two tubes differ by exchanging the two circles.

## Main definitions

* `Knot.CassonGordon.Hex.fillPoint`, `Knot.CassonGordon.Hex.bundleSlope`.

## Main results

* `Knot.CassonGordon.Hex.coverPoint_fillPoint`: the key identity.
* `Knot.CassonGordon.Hex.isLocalDiffeomorphAt_fillPoint`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff PeriodPair Real ComplexConjugate
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The factor of the slope. -/
def slopeFactor : ℂ := coefZ * tubeScale * innerRadius / (Complex.I * coefW)

theorem slopeFactor_ne_zero : slopeFactor ≠ 0 := by
  simp [slopeFactor, coefZ_ne_zero, coefW_ne_zero, tubeScale_pos.ne', innerRadius_pos.ne']

theorem norm_slopeFactor_lt : ‖slopeFactor‖ < slopeBound := by
  have h : ‖slopeFactor‖ = ‖coefZ‖ * innerRadius / ‖coefW‖ * tubeScale := by
    simp [slopeFactor, abs_of_pos tubeScale_pos, abs_of_pos innerRadius_pos]
    ring
  exact h.trans_lt tubeScale_spec.2

/-- The slope at a disc coordinate and a time. -/
def fillSlope (q : ℂ × ℝ) : ℂ := slopeFactor * rotation (2 * π * q.2) * conj q.1

theorem norm_fillSlope_lt {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) : ‖fillSlope q‖ < slopeBound := by
  rw [fillSlope, norm_mul, norm_mul, norm_rotation, mul_one, Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hq.le).trans_lt norm_slopeFactor_lt

theorem fillSlope_mem {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) : fillSlope q ∈ ball (0 : ℂ) sections.r :=
  mem_ball_zero_iff.2 ((norm_fillSlope_lt hq).trans_le slopeBound_le.1)

theorem fillSlope_ne_zero {q : ℂ × ℝ} (hq : q.1 ≠ 0) : fillSlope q ≠ 0 := by
  simp [fillSlope, slopeFactor_ne_zero, rotation_ne_zero, hq]

theorem rotation_two_pi_third (t : ℝ) :
    rotation (2 * π * (t + 1 / 3)) = omega * rotation (2 * π * t) := by
  have h : omega = Complex.exp (((2 * π / 3 : ℝ) : ℂ) * Complex.I) := by
    have h1 := coe_phase 1
    rw [ZMod.val_one, pow_one] at h1
    rw [← h1, phase, Circle.coe_exp]
    congr 2
    norm_num [ZMod.val_one]
  rw [rotation, rotation, h, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fillSlope_third (q : ℂ × ℝ) :
    fillSlope (q.1, q.2 + 1 / 3) = omega * fillSlope q := by
  rw [fillSlope, fillSlope, rotation_two_pi_third]
  ring

/-- The section at the origin commutes with the turn. -/
theorem section_omega {z : ℂ} (hz : z ∈ ball (0 : ℂ) sections.r) :
    sections.φ 0 (omega * z) = omega * sections.φ 0 z := by
  let h : ℂ → ℂ := fun w => omega * sections.φ 0 w - sections.φ 0 (omega * w)
  have hmaps : MapsTo h (ball (0 : ℂ) sections.r) (hexLattice : Set ℂ) := fun w hw => by
    have := classOf_eq_iff.1 (sections.turn_φ 0 w hw).symm
    exact this
  have hcont : ContinuousOn h (ball (0 : ℂ) sections.r) :=
    (continuousOn_const.mul (sections.analytic_φ 0).continuousOn).sub
      ((sections.analytic_φ 0).continuousOn.comp (continuous_const_mul omega).continuousOn
        fun w hw => by simpa using hw)
  have : DiscreteTopology (hexLattice : Set ℂ) := inferInstanceAs (DiscreteTopology hexLattice)
  have h0 := (convex_ball (0 : ℂ) sections.r).isPreconnected.constant_of_mapsTo ⟨this⟩
    hcont hmaps hz
    (mem_ball_self sections.r_pos)
  simp only [h, mul_zero, sections.φ_zero, fixedLift, Matrix.cons_val_zero, sub_zero] at h0
  exact (sub_eq_zero.1 h0).symm

/-- The lift of the tube to space. -/
def fillLift (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(toComplex.symm (sections.φ 0 (fillSlope q) / (1 - omega))) 0,
    (toComplex.symm (sections.φ 0 (fillSlope q) / (1 - omega))) 1, q.2]

theorem pick_fillLift (q : ℂ × ℝ) :
    pick 0 1 (fillLift q) = toComplex.symm (sections.φ 0 (fillSlope q) / (1 - omega)) := by
  ext i
  fin_cases i <;> rfl

theorem torusCoord_fillLift (q : ℂ × ℝ) :
    torusCoord (fillLift q) = sections.φ 0 (fillSlope q) := by
  rw [torusCoord, pick_fillLift, ContinuousLinearEquiv.apply_symm_apply,
    mul_div_cancel₀ _ one_sub_omega_ne_zero]

theorem torusPoint_fillLift (q : ℂ × ℝ) :
    torusPoint (proj (fillLift q)) = classOf (sections.φ 0 (fillSlope q)) := by
  rw [torusPoint_proj, torusCoord_fillLift, classOf]

theorem timePoint_fillLift (q : ℂ × ℝ) :
    timePoint (proj (fillLift q)) = rotation (2 * π * q.2) := by
  rw [timePoint_proj]
  rfl

/-- The point of the bundle at a disc coordinate and a time. -/
def fillPoint (q : ℂ × ℝ) : Bundle := toBundle (proj (fillLift q))

/-- A third of time later the lift is turned by the deck. -/
theorem proj_fillLift_third {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    proj (fillLift (q.1, q.2 + 1 / 3)) = deck₃ (0, 1) (proj (fillLift q)) := by
  have hturn : turn (proj (toComplex.symm (sections.φ 0 (fillSlope q) / (1 - omega)))) =
      proj (toComplex.symm (sections.φ 0 (fillSlope (q.1, q.2 + 1 / 3)) / (1 - omega))) := by
    rw [turn_proj, fillSlope_third, section_omega (fillSlope_mem hq)]
    refine congrArg proj (toComplex.injective ?_)
    rw [toComplex_latticeMap_turnMatrix, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, mul_div_assoc]
  rw [deck₃, fibre_proj₃, pick_fillLift]
  simp only [deck, ZMod.val_zero, zero_nsmul, add_zero, ZMod.val_one, Function.iterate_one, hturn]
  funext i
  fin_cases i <;> simp [join₃, proj, fillLift]

/-- The point has period one third in the time. -/
theorem fillPoint_third {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    fillPoint (q.1, q.2 + 1 / 3) = fillPoint q :=
  toBundle_eq_iff.2 ⟨(0, 1), (proj_fillLift_third hq).symm⟩

theorem fillPoint_add_int {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) (n : ℤ) :
    fillPoint (q.1, q.2 + n / 3) = fillPoint q := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← fillPoint_third (q := (q.1, q.2 + (n : ℤ) / 3)) hq]
    push_cast
    ring_nf
  | pred n ih =>
    rw [← ih, ← fillPoint_third (q := (q.1, q.2 + ((-(n : ℤ) - 1 : ℤ) : ℝ) / 3)) hq]
    push_cast
    ring_nf

/-- The slope of a point of the bundle against its time. -/
def bundleSlope : Bundle → ℂ × ℂ :=
  Quotient.lift (fun q => (slope (torusPoint q) / timePoint q, timePoint q ^ 3)) fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    refine Prod.ext ?_ (timePoint_pow_three_deck₃ g q')
    show slope (torusPoint (deck₃ g q')) / _ = _
    rw [torusPoint_deck₃, timePoint_deck₃, slope_turn_iterate, mul_comm (timePoint q'),
      mul_div_mul_left _ _ (pow_ne_zero _ omega_ne_zero)]

theorem slope_torusPoint_fillLift {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    slope (torusPoint (proj (fillLift q))) = fillSlope q := by
  rw [torusPoint_fillLift, slope_classOf, sections.ratio_φ 0 _ (fillSlope_mem hq)]

theorem bundleSlope_fillPoint {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    bundleSlope (fillPoint q) = (slopeFactor * conj q.1, rotation (2 * π * q.2) ^ 3) := by
  show (slope (torusPoint (proj (fillLift q))) / _, _) = _
  rw [slope_torusPoint_fillLift hq, timePoint_fillLift, fillSlope]
  congr 1
  field_simp [rotation_ne_zero]

/-- The tube is injective up to thirds of the time. -/
theorem fillPoint_inj {q q' : ℂ × ℝ} (hq : ‖q.1‖ < 1) (hq' : ‖q'.1‖ < 1)
    (h : fillPoint q = fillPoint q') :
    q.1 = q'.1 ∧ Circle.exp (6 * π * q.2) = Circle.exp (6 * π * q'.2) := by
  have h' := congrArg bundleSlope h
  rw [bundleSlope_fillPoint hq, bundleSlope_fillPoint hq'] at h'
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  refine ⟨(starRingEnd ℂ).injective (mul_left_cancel₀ slopeFactor_ne_zero h1), Circle.ext ?_⟩
  rw [rotation, rotation, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul] at h2
  rw [Circle.coe_exp, Circle.coe_exp]
  refine Eq.trans (congrArg Complex.exp ?_) (h2.trans (congrArg Complex.exp ?_)) <;>
  · push_cast
    ring

theorem fillPoint_mem_core_iff {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) : fillPoint q ∈ core ↔ q.1 = 0 := by
  rw [fillPoint, toBundle_mem_core]
  constructor
  · intro h
    by_contra hc
    exact (slope_ne_zero_iff.1 ((slope_torusPoint_fillLift hq).symm ▸ fillSlope_ne_zero hc)).1 h
  · intro hc
    rw [torusPoint_fillLift]
    simp [fillSlope, hc, sections.φ_zero, fixedLift, classOf, Manifold.FlatTorus.proj_zero]

/-- Every point of the core is a value at the centre. -/
theorem exists_fillPoint_eq {y : Bundle} (hy : y ∈ core) : ∃ t : ℝ, fillPoint (0, t) = y := by
  obtain ⟨p, rfl⟩ := toBundle_surjective y
  obtain ⟨x, rfl⟩ := proj_surjective p
  rw [toBundle_mem_core, torusPoint] at hy
  obtain ⟨k, hk⟩ := exists_eq_nsmul_cusp hy
  refine ⟨x 2, (toBundle_eq_iff.2 ⟨(k, 0), ?_⟩).symm⟩
  have h0 : toComplex.symm (sections.φ 0 (fillSlope (0, x 2)) / (1 - omega)) = 0 := by
    simp [fillSlope, sections.φ_zero, fixedLift]
  rw [deck₃, fibre_proj₃, pick_fillLift, h0, Manifold.FlatTorus.proj_zero,
    ← join₃_fibre (proj x), hk]
  simp [deck, fillLift, proj]

/-- **The key identity.** -/
theorem coverPoint_fillPoint (u : Circle) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (t : ℝ) :
    coverPoint (fillPoint (s • (u : ℂ), t)) =
      liftPoint (u, ((innerRadius * s) ^ 3 : ℝ) * rotation (2 * π * t) ^ 3) := by
  set q := proj (fillLift (s • (u : ℂ), t))
  set ζ := rotation (2 * π * t)
  set S := fillSlope (s • (u : ℂ), t) with hSdef
  set c : ℂ := ((innerRadius * s) ^ 3 : ℝ) * ζ ^ 3
  have hn : ‖((s • (u : ℂ), t) : ℂ × ℝ).1‖ < 1 := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h0.le]
    exact h1
  have hS : S = slopeFactor * ζ * s / u := by
    simp only [S, fillSlope, Complex.real_smul, map_mul, Complex.conj_ofReal,
      ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    ring
  have hS0 : S ≠ 0 := fillSlope_ne_zero (q := (s • (u : ℂ), t))
    (by simp [h0.ne'])
  have hc : ‖c‖ < 2 := by
    have hκ : (innerRadius * s) ^ 3 ≤ 1 := pow_le_one₀ (by positivity [innerRadius_pos])
      (mul_le_one₀ innerRadius_lt_one.le h0.le h1.le)
    simp only [c, ζ, norm_mul, norm_pow, norm_rotation, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg innerRadius_pos.le h0.le)]
    linarith
  have hη := liftEta_mem (q := ((u : ℂ), c)) (Circle.norm_coe _) hc
  set G := tubeRoot (liftEta ((u : ℂ), c))
  have hk2 : slopeFactor ^ 2 =
      -(coefZ ^ 2 * (tubeScale : ℂ) ^ 2 * (innerRadius : ℂ) ^ 2) / coefW ^ 2 := by
    rw [slopeFactor, div_pow, mul_pow Complex.I, Complex.I_sq]
    field_simp [coefW_ne_zero]
  have hb := coefZ_ne_zero
  have ha := coefW_ne_zero
  have hu : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hd : (tubeScale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 tubeScale_pos.ne'
  have hκ : (innerRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 innerRadius_pos.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
  have hζ : ζ ≠ 0 := rotation_ne_zero _
  have hη6 : liftEta ((u : ℂ), c) = 16 * periods.g₃ * S ^ 6 := by
    have h6 : slopeFactor ^ 6 * (16 * periods.g₃) =
        -((tubeScale : ℂ) ^ 6 * (innerRadius : ℂ) ^ 6) := by
      rw [show slopeFactor ^ 6 = (slopeFactor ^ 2) ^ 3 by ring, hk2, div_pow,
        show (coefW ^ 2) ^ 3 = (coefW ^ 3) ^ 2 by ring, coefW_pow_three]
      field_simp
      linear_combination (-16 : ℂ) * coefZ_sq
    rw [hS, liftEta]
    simp only [c]
    push_cast
    field_simp
    linear_combination -h6
  -- the point of the torus with the values of the root
  set P := G / (4 * S ^ 2) with hPdef
  obtain ⟨p, hp0, hpw, hpd⟩ := exists_of_sq_eq (P := P) (Q := P / S) (by
    simp only [P]
    field_simp
    linear_combination (-1 : ℂ) * (tubeRoot_spec hη).1 - hη6)
  have hP0 : P ≠ 0 := div_ne_zero (tubeRoot_ne_zero hη) (by simp [hS0])
  have hslope : slope p = S := by
    rw [slope, hpw, hpd]
    field_simp
  have hSb : ‖S‖ < slopeBound := norm_fillSlope_lt hn
  obtain ⟨j, hj⟩ := sections.small p (hslope ▸ hS0)
    (by rw [hslope]; exact hSb.trans_le slopeBound_le.1)
  rw [hslope] at hj
  have hj0 : j = 0 := by
    by_contra hj0
    have h := norm_wp_section_lt hj0 hSb
    rw [show ℘[periods] (sections.φ j S) = wp p by rw [hj]; simp [classOf], hpw] at h
    have hG := (tubeRoot_spec hη).2
    rw [hPdef, norm_div, norm_mul, Complex.norm_ofNat, norm_pow,
      div_lt_one (by have := norm_pos_iff.2 hS0; positivity)] at h
    nlinarith [slopeBound_le.2, norm_nonneg S]
  rw [hj0] at hj
  have hq : torusPoint q = p := by rw [hj]; exact torusPoint_fillLift _
  have hq0 : torusPoint q ≠ 0 := hq ▸ hp0
  have ht : timePoint q = ζ := timePoint_fillLift _
  -- the triples differ by a weight
  set m := tubeScale * innerRadius * s
  have hm : 0 < m := mul_pos (mul_pos tubeScale_pos innerRadius_pos) h0
  have hz : liftZ ((u : ℂ), c) = (m : ℂ) ^ 3 * tripleZ q := by
    have h3 : slopeFactor ^ 3 * (4 * Complex.I) =
        coefZ * (tubeScale : ℂ) ^ 3 * (innerRadius : ℂ) ^ 3 := by
      have hI : slopeFactor ^ 3 =
          slopeFactor ^ 2 * (coefZ * tubeScale * innerRadius / (Complex.I * coefW)) := by
        rw [← slopeFactor]; ring
      rw [hI, hk2]
      field_simp
      linear_combination (-1 : ℂ) * coefW_pow_three
    rw [tripleZ, ht, hq, hpd, hPdef, hS, liftZ]
    simp only [m, G]
    push_cast
    field_simp [slopeFactor_ne_zero, rotation_ne_zero]
    linear_combination tubeRoot (liftEta ((u : ℂ), c)) * h3
  have hw : liftW ((u : ℂ), c) = (m : ℂ) ^ 2 * tripleW q := by
    rw [tripleW, ht, hq, hpw, hPdef, hS, liftW]
    simp only [m, G]
    push_cast
    field_simp [slopeFactor_ne_zero, rotation_ne_zero]
    rw [hk2]
    field_simp
    linear_combination (-tubeRoot (liftEta ((u : ℂ), c))) * coefW_pow_three
  have hne := triple_ne_zero hq0
  refine Subtype.ext ?_
  rw [show fillPoint (s • (u : ℂ), t) = toBundle q from rfl, coverPoint_toBundle,
    coe_coverLift hq0, coe_liftPoint (q := (u, c)) hc]
  refine Prod.ext ?_ ?_
  · simp only [liftVal, coverVal, hz, hw, unitPoint_weighted hne hm]
  · simp only [liftVal, coverVal, coverRoot, hz, hw, unitPoint_weighted hne hm,
      scale_weighted hne hm, ht]
    simp only [c, m]
    push_cast
    field_simp

/-- The lift to space has injective differential. -/
theorem injective_fderiv_fillLift {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    ContDiffAt ℝ ∞ fillLift q ∧ Function.Injective (fderiv ℝ fillLift q) := by
  have hrot : ContDiff ℝ ∞ fun t : ℝ => rotation (2 * π * t) :=
    contDiff_rotation.comp (contDiff_const.mul contDiff_id)
  have hS : ContDiff ℝ ∞ fillSlope :=
    (contDiff_const.mul (hrot.comp contDiff_snd)).mul (Complex.conjCLE.contDiff.comp contDiff_fst)
  have hw : ContDiffAt ℝ ∞ (fun p => toComplex.symm (sections.φ 0 (fillSlope p) / (1 - omega))) q :=
    toComplex.symm.contDiff.contDiffAt.comp q
      (((((sections.analytic_φ 0) _ (fillSlope_mem hq)).contDiffAt.restrict_scalars ℝ).comp q
        hS.contDiffAt).div_const _)
  have hL : ContDiffAt ℝ ∞ fillLift q := by
    refine contDiffAt_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_euclidean.1 hw 0
    · exact contDiffAt_euclidean.1 hw 1
    · exact contDiffAt_snd
  refine ⟨hL, ?_⟩
  let back : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun x =>
    (conj (ratio (torusCoord x) / (slopeFactor * rotation (2 * π * x 2))), x 2)
  have hr : DifferentiableAt ℝ (fun x => ratio (torusCoord x)) (fillLift q) := by
    refine DifferentiableAt.comp (g := ratio) _ ?_
      (contDiff_torusCoord.differentiable (by simp) _)
    rw [torusCoord_fillLift]
    exact (analyticAt_ratio (sections.φ_mem 0 _ (fillSlope_mem hq))).differentiableAt.restrictScalars
      ℝ
  have hback : DifferentiableAt ℝ back (fillLift q) := by
    refine DifferentiableAt.prodMk ?_ (by fun_prop)
    refine DifferentiableAt.comp (g := conj) _ Complex.conjCLE.differentiableAt ?_
    simp only [div_eq_mul_inv]
    refine hr.mul (DifferentiableAt.inv ?_ (mul_ne_zero slopeFactor_ne_zero (rotation_ne_zero _)))
    exact ((hrot.differentiable (by simp) _).comp (fillLift q) (by fun_prop)).const_mul _
  have hev : ∀ᶠ p : ℂ × ℝ in 𝓝 q, back (fillLift p) = p := by
    filter_upwards [(continuous_fst.norm).continuousAt.eventually (gt_mem_nhds hq)] with p hp
    refine Prod.ext ?_ rfl
    show conj (ratio (torusCoord (fillLift p)) / (slopeFactor * rotation (2 * π * p.2))) = p.1
    rw [torusCoord_fillLift, sections.ratio_φ 0 _ (fillSlope_mem hp), fillSlope,
      mul_div_cancel_left₀ _ (mul_ne_zero slopeFactor_ne_zero (rotation_ne_zero _)),
      Complex.conj_conj]
  have h := (hback.hasFDerivAt.comp q (hL.differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_id q).congr_of_eventuallyEq hev)
  intro v v' hv
  have e1 := DFunLike.congr_fun h v
  have e2 := DFunLike.congr_fun h v'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
  rw [← e1, ← e2, hv]

/-- **The tube is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_fillPoint {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fillPoint q := by
  have hev : ∀ᶠ p : ℂ × ℝ in 𝓝 q, ‖p.1‖ < 1 :=
    (continuous_fst.norm).continuousAt.eventually (gt_mem_nhds hq)
  have hA := (injective_fderiv_fillLift hq).2
  have hlift : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ fillLift q := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' q)
      (hev.mono fun p hp => (injective_fderiv_fillLift hp).1.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ fillLift q : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (by simp)).1 hA⟩
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ hlift (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _))
    (isLocalDiffeomorph_toBundle _)

end Knot.CassonGordon.Hex

end
