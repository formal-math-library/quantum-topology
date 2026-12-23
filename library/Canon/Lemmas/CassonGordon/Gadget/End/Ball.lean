/-
The end of the gadget with a ball centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Size
import Canon.Lemmas.CassonGordon.Gadget.End.Basic
import Canon.Lemmas.CassonGordon.Gadget.End.Squeeze
import Canon.Lemmas.CassonGordon.StarFilling.BallCoords
import Canon.Lemmas.Knot.PretzelCover.Stereographic

/-!
# The end of the gadget with a ball centre

Where the position `X` is longer than the cutoff level `R` the height is `log (|X| - R)`, the
shift scales `X`, and the projection sends the point to the squeezed outer piece over `X / |X|`,
the second entry being the `n`-th power of the angle times a fixed function of `X / |X|` which is
a given power of the direction in each disc.

## Main definitions and results

* `CassonGordon.BallEndData`: the exponents and the function on the sphere.
* `CassonGordon.BallEndData.endMaps`.
-/

open Set Function Filter Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- The distance from the origin is homogeneous. -/
theorem ballRadius_real_smul {c : ℝ} (hc : 0 ≤ c) (X : ℂ × ℝ) :
    ballRadius (c • X) = c * ballRadius X := by
  rw [ballRadius, ballRadius, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc,
    smul_eq_mul, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- A point of length one lies on the sphere. -/
theorem inv_ballRadius_smul_mem {X : ℂ × ℝ} (h : 0 < ballRadius X) :
    (ballRadius X)⁻¹ • X ∈ sphereTwo := by
  have h1 : ballRadius ((ballRadius X)⁻¹ • X) = 1 := by
    rw [ballRadius_real_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']
  exact Real.sqrt_eq_one.1 h1

/-- The positive multiples of a far point of the domain lie in the domain. -/
theorem smul_mem_ballDomain {c : ℝ} (hc : 0 < c) {X : ℂ × ℝ} (h : 1 ≤ ballRadius X)
    (hX : X ∈ ballDomain) : c • X ∈ ballDomain := by
  rintro i ⟨t, ht, e⟩
  have e1 := congrArg (fun Y : ℂ × ℝ => c⁻¹ • Y) e
  simp only [inv_smul_smul₀ hc.ne', Prod.smul_mk, Complex.real_smul, smul_zero] at e1
  refine hX i ⟨c⁻¹ * t, ?_, ?_⟩
  · have h1 : 0 ≤ c⁻¹ * t := mul_nonneg (inv_nonneg.2 hc.le) (zero_le_one.trans ht)
    have : ballRadius X = c⁻¹ * t := by
      rw [← e1, ballRadius, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg h1, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq h1]
    exact this ▸ h
  · rw [← e1]
    push_cast
    ring_nf

/-- The direction of a far point of the domain is no centre of a disc. -/
theorem sphere_mem_of_far {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {X : ℂ × ℝ} (h : 1 ≤ ballRadius X)
    (hX : X ∈ ballDomain) : (ballRadius X)⁻¹ • X ∈ sphereTwo ∧
      ∀ j, discRadius σ j ((ballRadius X)⁻¹ • X) ≠ 0 := by
  have h0 := zero_lt_one.trans_le h
  have hmem := inv_ballRadius_smul_mem h0
  refine ⟨hmem, fun j hj => ?_⟩
  rw [discRadius_eq_zero_iff hσ hσ1 j hmem, disc_zero] at hj
  refine hX j ⟨ballRadius X, h, ?_⟩
  have e := congrArg (fun Y : ℂ × ℝ => ballRadius X • Y) hj
  simp only [smul_inv_smul₀ h0.ne', Prod.smul_mk, Complex.real_smul, smul_zero] at e
  exact e.symm

namespace BallCentre

/-- The part of the centre where the position is far out. -/
def endSet : Set BallCentre :=
  {z | ballLevel < ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4)))}

/-- Its height. -/
def endHeight (z : BallCentre) : ℝ :=
  Real.log (ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) - ballLevel)

/-- The shift in the coordinates of `ℂ²`. -/
def shiftMap (v : EuclideanSpace ℝ (Fin 4)) (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  point (((ballLevel + Real.exp s) / ballRadius (ballPos v)) • ballPos v) (axisUnit (Leg.snd v))

open scoped Classical in
/-- The shift to a height. -/
def endShift (z : BallCentre) (s : ℝ) : BallCentre :=
  if h : shiftMap z s ∈ ballPoints then ⟨_, h⟩ else z

theorem continuous_ballRadius_pos :
    Continuous fun z : BallCentre => ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) :=
  continuous_ballRadius.comp (continuous_iff_continuousAt.2 fun z =>
    (continuousAt_ballPos z.2.1).comp continuous_subtype_val.continuousAt)

theorem isOpen_endSet : IsOpen endSet := isOpen_lt continuous_const continuous_ballRadius_pos

variable {z : BallCentre} (hz : z ∈ endSet)
include hz

theorem one_le_ballRadius : 1 ≤ ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) :=
  (one_le_ballLevel.trans_lt hz).le

theorem shiftFactor_pos (s : ℝ) :
    0 < (ballLevel + Real.exp s) / ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) :=
  div_pos (add_pos ballLevel_pos (Real.exp_pos s)) (zero_lt_one.trans_le (one_le_ballRadius hz))

theorem coe_endShift (s : ℝ) :
    (endShift z s : EuclideanSpace ℝ (Fin 4)) = shiftMap z s := by
  have h : shiftMap z s ∈ ballPoints :=
    point_mem (smul_mem_ballDomain (shiftFactor_pos hz s) (one_le_ballRadius hz) z.2.2) _
  rw [endShift, dif_pos h]

theorem ballPos_endShift (s : ℝ) :
    ballPos (endShift z s : EuclideanSpace ℝ (Fin 4)) =
      ((ballLevel + Real.exp s) / ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4)))) •
        ballPos (z : EuclideanSpace ℝ (Fin 4)) := by
  rw [coe_endShift hz, shiftMap, ballPos_point]

theorem angle_endShift (s : ℝ) : angle (endShift z s) = angle z := by
  rw [angle, coe_endShift hz, shiftMap, axisUnit_snd_point, angle]

theorem ballRadius_endShift (s : ℝ) :
    ballRadius (ballPos (endShift z s : EuclideanSpace ℝ (Fin 4))) = ballLevel + Real.exp s := by
  rw [ballPos_endShift hz, ballRadius_real_smul (shiftFactor_pos hz s).le,
    div_mul_cancel₀ _ (zero_lt_one.trans_le (one_le_ballRadius hz)).ne']

theorem endShift_mem (s : ℝ) : endShift z s ∈ endSet := by
  show ballLevel < _
  rw [ballRadius_endShift hz]
  linarith [Real.exp_pos s]

/-- The direction is unchanged. -/
theorem direction_endShift (s : ℝ) :
    (ballRadius (ballPos (endShift z s : EuclideanSpace ℝ (Fin 4))))⁻¹ •
        ballPos (endShift z s : EuclideanSpace ℝ (Fin 4)) =
      (ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))))⁻¹ •
        ballPos (z : EuclideanSpace ℝ (Fin 4)) := by
  rw [ballRadius_endShift hz, ballPos_endShift hz, smul_smul, ← mul_div_assoc,
    inv_mul_cancel₀ (add_pos ballLevel_pos (Real.exp_pos s)).ne', one_div]

theorem contDiffAt_ballRadius_pos :
    ContDiffAt ℝ ∞ (fun v => ballRadius (ballPos v)) (z : EuclideanSpace ℝ (Fin 4)) := by
  have h0 : 0 < ‖(ballPos (z : EuclideanSpace ℝ (Fin 4))).1‖ ^ 2 +
      (ballPos (z : EuclideanSpace ℝ (Fin 4))).2 ^ 2 :=
    Real.sqrt_pos.1 (zero_lt_one.trans_le (one_le_ballRadius hz))
  exact (((Leg.contDiff_fst.norm_sq ℝ).contDiffAt).add
    (((Leg.contDiff_snd.contDiffAt.norm ℝ z.2.1).log (norm_ne_zero_iff.2 z.2.1)).pow 2)).sqrt h0.ne'

theorem contDiffAt_shiftMap (s : ℝ) :
    ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => shiftMap a.1 a.2)
      ((z : EuclideanSpace ℝ (Fin 4)), s) := by
  have hf : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => Leg.fst a.1)
      ((z : EuclideanSpace ℝ (Fin 4)), s) := Leg.contDiff_fst.contDiffAt.comp _ contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => Leg.snd a.1)
      ((z : EuclideanSpace ℝ (Fin 4)), s) := Leg.contDiff_snd.contDiffAt.comp _ contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ =>
      (ballLevel + Real.exp a.2) / ballRadius (ballPos a.1))
      ((z : EuclideanSpace ℝ (Fin 4)), s) :=
    (contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp _ contDiffAt_snd)).div
      (ContDiffAt.comp (g := fun v => ballRadius (ballPos v))
        (f := fun a : EuclideanSpace ℝ (Fin 4) × ℝ => a.1) ((z : EuclideanSpace ℝ (Fin 4)), s)
        (contDiffAt_ballRadius_pos hz) contDiffAt_fst)
      (zero_lt_one.trans_le (one_le_ballRadius hz)).ne'
  have hl : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 4) × ℝ => Real.log ‖Leg.snd a.1‖)
      ((z : EuclideanSpace ℝ (Fin 4)), s) := (hg.norm ℝ z.2.1).log (norm_ne_zero_iff.2 z.2.1)
  refine ContDiffAt.congr_of_eventuallyEq (pairEquiv.contDiff.contDiffAt.comp _ (ContDiffAt.prodMk
    (hc.smul hf) (ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((Real.contDiff_exp.contDiffAt.comp _ (hc.mul hl)).div (hg.norm ℝ z.2.1)
        (norm_ne_zero_iff.2 z.2.1))) hg))) ?_
  have hne : ∀ᶠ a : EuclideanSpace ℝ (Fin 4) × ℝ in 𝓝 ((z : EuclideanSpace ℝ (Fin 4)), s),
      Leg.snd a.1 ≠ 0 := hg.continuousAt.eventually_ne z.2.1
  filter_upwards [hne] with a ha
  refine congrArg pairEquiv (Prod.ext rfl ?_)
  show ((Real.exp _ : ℝ) : ℂ) * (axisUnit (Leg.snd a.1) : ℂ) =
    (((Real.exp _ / ‖Leg.snd a.1‖ : ℝ)) : ℂ) * Leg.snd a.1
  rw [coe_axisUnit ha, Complex.ofReal_div]
  simp only [ballPos, Prod.smul_mk, smul_eq_mul]
  ring

end BallCentre

variable {n : ℕ} [NeZero n]

/-- The exponents of the arms of a ball centre and a function on the sphere without the centres
of the discs which is a given power of the direction in each disc. -/
structure BallEndData (σ : ℝ) (p : Fin 3 → ℤ) {L : Fin 3 → Leg (rootsOfUnity n ℂ)}
    (K : Centre L BallCentre) where
  /-- The powers. -/
  power : Fin 3 → ℤ
  /-- The signs. -/
  sign : Fin 3 → ℤˣ
  /-- The exponents of the angle. -/
  exponent : Fin 3 → ℕ
  /-- The weights. -/
  weight_eq : ∀ i, (L i).weight = (sign i : ℤ) * p i
  /-- The orders. -/
  order_eq : ∀ i, ((L i).order : ℤ) = (sign i : ℤ) * (p i * power i - 1)
  /-- The orders are the exponents times that of the group. -/
  exponent_mul : ∀ i, exponent i * n = (L i).order
  /-- The arms. -/
  arm_eq : ∀ i, ∀ v ∈ Leg.region, K.arm i v = BallCentre.armMap σ (L i) (exponent i) i v
  /-- The function. -/
  angleMap : ℂ × ℝ → Circle
  /-- It is continuous. -/
  continuousOn_angleMap :
    ContinuousOn angleMap {q | q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0}
  /-- In a disc it is the power of the direction. -/
  angleMap_disc : ∀ i (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
    (angleMap (disc σ i w) : ℂ) = (w / ‖w‖) ^ power i

namespace BallEndData

open BallCentre

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
  {L : Fin 3 → Leg (rootsOfUnity n ℂ)} {K : Centre L BallCentre} (E : BallEndData σ p K)

/-- The exponent is inverse to the weight. -/
theorem mul_weight (i : Fin 3) :
    ((((E.sign i : ℤ) * E.power i) * (L i).weight : ℤ) : ZMod (L i).order) = 1 := by
  have h : ((E.sign i : ℤ) * E.power i) * (L i).weight =
      1 + (E.sign i : ℤ) * ((L i).order : ℤ) := by
    rw [E.weight_eq, E.order_eq]
    rcases Int.units_eq_one_or (E.sign i) with h | h <;> rw [h] <;> push_cast <;> ring
  rw [h]
  push_cast
  rw [ZMod.natCast_self, mul_zero, add_zero]

open scoped Classical in
/-- The point of the squeezed outer piece over a direction and a power of an angle. -/
def sphereProjection [Nonempty (space σ p)] (q : ℂ × ℝ) (u : Circle) : space σ p :=
  if h : q ∈ sphereTwo ∧ ∀ j, discRadius σ j q ≠ 0 then
    squeezedOuter hσ hσ1 p q h (u * E.angleMap q)
  else Classical.arbitrary _

/-- The projection of the centre. -/
def endProjection [Nonempty (space σ p)] (z : BallCentre) : space σ p :=
  E.sphereProjection hσ hσ1 ((ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))))⁻¹ •
    ballPos (z : EuclideanSpace ℝ (Fin 4))) (angle z ^ n)

variable [Nonempty (space σ p)]

theorem endProjection_of_mem {z : BallCentre} (hz : z ∈ BallCentre.endSet) :
    E.endProjection hσ hσ1 z = squeezedOuter hσ hσ1 p _
      (sphere_mem_of_far hσ hσ1 (one_le_ballRadius hz) z.2.2)
      (angle z ^ n * E.angleMap ((ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))))⁻¹ •
        ballPos (z : EuclideanSpace ℝ (Fin 4)))) := by
  rw [endProjection, sphereProjection]
  exact dif_pos (sphere_mem_of_far hσ hσ1 (one_le_ballRadius hz) z.2.2)

theorem continuousOn_endProjection :
    ContinuousOn (E.endProjection hσ hσ1) BallCentre.endSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  let q : BallCentre.endSet → ℂ × ℝ := fun z =>
    (ballRadius (ballPos ((z : BallCentre) : EuclideanSpace ℝ (Fin 4))))⁻¹ •
      ballPos ((z : BallCentre) : EuclideanSpace ℝ (Fin 4))
  have hq : Continuous q :=
    ((continuous_ballRadius_pos.comp continuous_subtype_val).inv₀ fun z =>
      (zero_lt_one.trans_le (one_le_ballRadius z.2)).ne').smul (continuous_iff_continuousAt.2
        fun z => ContinuousAt.comp (g := ballPos)
          (f := fun z : BallCentre.endSet => ((z : BallCentre) : EuclideanSpace ℝ (Fin 4)))
          (continuousAt_ballPos (z : BallCentre).2.1)
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt)
  have hm := fun z : BallCentre.endSet =>
    sphere_mem_of_far hσ hσ1 (one_le_ballRadius z.2) (z : BallCentre).2.2
  have ha : Continuous fun z : BallCentre.endSet => angle (z : BallCentre) :=
    (continuous_snd.comp coords.continuous).comp continuous_subtype_val
  exact (continuous_squeezedOuter hσ hσ1 p hq
    ((ha.pow n).mul (E.continuousOn_angleMap.comp_continuous hq hm)) hm).congr
      fun z => (E.endProjection_of_mem hσ hσ1 z.2).symm

include hσ hσ1 E

omit [Nonempty (space σ p)] in
/-- Far out in the region an arm is the conical one. -/
theorem arm_far (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region)
    (hve : ballLevel < ‖Leg.snd v‖) :
    ∃ d : ℂ, d ≠ 0 ∧ ‖d‖ ≤ 1 ∧ d = (((1 - ‖Leg.fst v‖⁻¹) : ℝ) : ℂ) *
        ((axisUnit (Leg.snd v) * axisUnit (Leg.fst v) ^ (-(L i).weight) : Circle) : ℂ) ∧
      ballPos (K.arm i v : EuclideanSpace ℝ (Fin 4)) = ‖Leg.snd v‖ • disc σ i d ∧
      angle (K.arm i v) = axisUnit (Leg.fst v) ^ E.exponent i := by
  have hf := Leg.fst_ne_zero hv
  have hv1 : 1 < ‖Leg.fst v‖ := hv
  have hs : Leg.snd v ≠ 0 := norm_pos_iff.1 (ballLevel_pos.trans hve)
  have hl := norm_pos_iff.2 ((L i).coord_fst_ne_zero hv)
  have hw : ‖((L i).coord v).2‖ = ‖Leg.snd v‖ := (L i).norm_coord_snd hv
  set d : ℂ := (((1 - ‖Leg.fst v‖⁻¹) : ℝ) : ℂ) *
    ((axisUnit (Leg.snd v) * axisUnit (Leg.fst v) ^ (-(L i).weight) : Circle) : ℂ) with hd
  have hr : 0 < 1 - ‖Leg.fst v‖⁻¹ ∧ 1 - ‖Leg.fst v‖⁻¹ < 1 := by
    have := inv_lt_one_of_one_lt₀ hv1
    have := inv_pos.2 (zero_lt_one.trans hv1)
    constructor <;> linarith
  have hnd : ‖d‖ = 1 - ‖Leg.fst v‖⁻¹ := by
    rw [hd, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hd0 : d ≠ 0 := norm_pos_iff.1 (hnd ▸ hr.1)
  have hpos : ballArmPos σ i (‖((L i).coord v).1‖, ((L i).coord v).2) =
      ‖Leg.snd v‖ • disc σ i d := by
    rw [ballArmPos, ballArmSize_eq (q := (_, _)) (hw.symm ▸ hve.le), hw]
    refine congrArg (fun x => ‖Leg.snd v‖ • disc σ i x) ?_
    rw [(L i).norm_coord_fst hv, hd, Leg.coord, Leg.unit, Circle.coe_mul, Circle.coe_zpow,
      coe_axisUnit hs, coe_axisUnit hf]
    have h1 : ‖Leg.fst v‖ - 1 ≠ 0 := sub_ne_zero.2 hv1.ne'
    have h2 : ‖Leg.fst v‖ ≠ 0 := norm_ne_zero_iff.2 hf
    have h4 : (1 + (‖Leg.fst v‖ - 1)⁻¹)⁻¹ = 1 - ‖Leg.fst v‖⁻¹ := by
      rw [show 1 + (‖Leg.fst v‖ - 1)⁻¹ = ‖Leg.fst v‖ / (‖Leg.fst v‖ - 1) by field_simp; ring,
        inv_div, sub_div, div_self h2, one_div]
    have h3 : ((1 + (‖Leg.fst v‖ - 1)⁻¹) * ‖Leg.snd v‖)⁻¹ =
        (1 - ‖Leg.fst v‖⁻¹) / ‖Leg.snd v‖ := by
      rw [mul_inv, h4, div_eq_mul_inv]
    rw [h3, Complex.ofReal_div]
    ring
  have hmem : ballArmPos σ i (‖((L i).coord v).1‖, ((L i).coord v).2) ∈ ballDomain :=
    ballArmPos_mem hσ hσ1 i (q := (_, _)) hl
  have harm : (K.arm i v : EuclideanSpace ℝ (Fin 4)) =
      point (‖Leg.snd v‖ • disc σ i d) (axisUnit (Leg.fst v) ^ E.exponent i) := by
    rw [E.arm_eq i v hv, armMap, dif_pos hmem]
    exact congrArg (fun X => point X _) hpos
  exact ⟨d, hd0, hnd ▸ hr.2.le, hd, by rw [harm, ballPos_point],
    by rw [angle, harm, axisUnit_snd_point]⟩

omit [Nonempty (space σ p)] in
/-- Beyond the level an arm is far out exactly where the second coordinate is long. -/
theorem lt_ballRadius_arm_iff (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region)
    {R : ℝ} (hR : ballLevel ≤ R) :
    R < ballRadius (ballPos (K.arm i v : EuclideanSpace ℝ (Fin 4))) ↔ R < ‖Leg.snd v‖ := by
  have hl := norm_pos_iff.2 ((L i).coord_fst_ne_zero hv)
  rw [E.arm_eq i v hv, armMap, dif_pos (ballArmPos_mem hσ hσ1 i (q := (_, _)) hl), ballPos_point,
    ballArmPos_eq, ballRadius_smul (ballArmSize_pos hl).le (disc_mem_sphereTwo hσ hσ1 i
      (norm_ballArmCoord_lt_one (q := (_, _)) hl).le),
    lt_ballArmSize_iff (q := (_, _)) hl hR, (L i).norm_coord_snd hv]

omit [Nonempty (space σ p)] in
/-- The part of the centre meets an arm in the part of the leg. -/
theorem arm_mem_endSet_iff (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) :
    K.arm i v ∈ BallCentre.endSet ↔ v ∈ Leg.endSet ballLevel :=
  E.lt_ballRadius_arm_iff hσ hσ1 i hv le_rfl

/-- On the region the projections agree. -/
theorem endProjection_arm (i : Fin 3) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region)
    (hve : ballLevel < ‖Leg.snd v‖) :
    E.endProjection hσ hσ1 (K.arm i v) = (L i).tubeProj σ p i ((E.sign i : ℤ) * E.power i)
      (-E.sign i) (-E.sign i) v := by
  obtain ⟨d, hd0, hd1, hd, hpos, hang⟩ := E.arm_far hσ hσ1 i hv hve
  have hS : (0 : ℝ) < ‖Leg.snd v‖ := ballLevel_pos.trans hve
  have hdir : (ballRadius (ballPos (K.arm i v : EuclideanSpace ℝ (Fin 4))))⁻¹ •
      ballPos (K.arm i v : EuclideanSpace ℝ (Fin 4)) = disc σ i d := by
    rw [hpos, ballRadius_smul hS.le (disc_mem_sphereTwo hσ hσ1 i hd1), inv_smul_smul₀ hS.ne']
  have hmem := (E.arm_mem_endSet_iff hσ hσ1 i hv).2 hve
  rw [E.endProjection_of_mem hσ hσ1 hmem]
  symm
  have hnd : (d / ‖d‖ : ℂ) =
      ((axisUnit (Leg.snd v) * axisUnit (Leg.fst v) ^ (-(L i).weight) : Circle) : ℂ) := by
    have hv1 : 1 < ‖Leg.fst v‖ := hv
    have hr : 0 < 1 - ‖Leg.fst v‖⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hv1)
    rw [hd, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hf : E.angleMap (disc σ i d) =
      (axisUnit (Leg.snd v) * axisUnit (Leg.fst v) ^ (-(L i).weight)) ^ E.power i :=
    Circle.ext (by rw [E.angleMap_disc i d hd0 hd1, hnd, Circle.coe_zpow])
  refine (L i).tubeProj_eq_squeezedOuter hσ hσ1 i _ _ _ hv _ ?_ ?_
  · rw [hdir, hf, hang]
    set α := axisUnit (Leg.fst v)
    set η := axisUnit (Leg.snd v)
    rw [← pow_mul, E.exponent_mul i, Units.val_neg, ← zpow_natCast α, E.order_eq i,
      E.weight_eq i, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc,
      mul_right_comm (α ^ _), ← zpow_add]
    rcases Int.units_eq_one_or (E.sign i) with h | h <;> rw [h] <;>
      refine congrArg₂ (· * ·) (congrArg (α ^ ·) ?_) (congrArg (η ^ ·) ?_) <;> push_cast <;> ring
  · rw [hdir, hf, hd, hang]
    congr 3
    set α := axisUnit (Leg.fst v)
    set η := axisUnit (Leg.snd v)
    rw [← pow_mul, E.exponent_mul i, Units.val_neg, ← zpow_natCast α, ← zpow_natCast η,
      E.order_eq i, E.weight_eq i]
    simp only [mul_zpow, ← zpow_mul]
    rw [mul_left_comm (α ^ _), ← mul_assoc, ← zpow_add, ← zpow_add]
    rcases Int.units_eq_one_or (E.sign i) with h | h <;> rw [h] <;>
      refine congrArg₂ (· * ·) ?_ (congrArg (α ^ ·) ?_)
    all_goals first
      | (refine (zpow_one η).symm.trans (congrArg (η ^ ·) ?_); push_cast; ring)
      | (push_cast; ring)

omit hσ hσ1 E [Nonempty (space σ p)] in
/-- The shift commutes with the action. -/
theorem endShift_smul (g : rootsOfUnity n ℂ) {z : BallCentre} (hz : z ∈ BallCentre.endSet)
    (hgz : g • z ∈ BallCentre.endSet) (s : ℝ) :
    BallCentre.endShift (g • z) s = g • BallCentre.endShift z s := by
  have hp : ballPos ((g • z : BallCentre) : EuclideanSpace ℝ (Fin 4)) =
      ballPos (z : EuclideanSpace ℝ (Fin 4)) :=
    congrArg Subtype.val (congrArg Prod.fst (coords_smul g z))
  refine coords.injective ?_
  rw [coords_smul]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ballPos _ = ballPos _
    rw [ballPos_endShift hgz, ballPos_endShift hz, hp]
  · show angle _ = _ * angle _
    rw [angle_endShift hgz, angle_endShift hz]
    exact congrArg Prod.snd (coords_smul g z)

/-- **The maps of the end of the gadget with a ball centre.** -/
def endMaps : EndMaps K (space σ p) where
  centreSet := BallCentre.endSet
  legSet _ := Leg.endSet ballLevel
  centreHeight := BallCentre.endHeight
  legHeight _ := Leg.endHeight ballLevel
  centreShift := BallCentre.endShift
  legShift _ := Leg.endShift ballLevel
  centreProj := E.endProjection hσ hσ1
  legProj i := (L i).tubeProj σ p i ((E.sign i : ℤ) * E.power i) (-E.sign i) (-E.sign i)
  isOpen_centreSet := BallCentre.isOpen_endSet
  isOpen_legSet _ := Leg.isOpen_endSet
  legSet_subset i := (L i).endSet_subset ballLevel_pos.le
  smul_mem g z hz := by
    show ballLevel < ballRadius (coords (g • z)).1
    rw [coords_smul]
    exact hz
  rot_mem i h _ hv := (L i).rot_mem_endSet h hv
  centreShift_mem _ hz := BallCentre.endShift_mem hz
  legShift_mem _ _ hv := Leg.endShift_mem ballLevel_pos.le hv
  contMDiffOn_centreHeight z hz :=
    (((contDiffAt_ballRadius_pos hz).sub contDiffAt_const).log
      (sub_pos.2 hz).ne').contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
      |>.contMDiffWithinAt
  contDiffOn_legHeight _ v hv :=
    (Leg.contDiffAt_endHeight hv
      (Leg.snd_ne_zero_of_mem_endSet ballLevel_pos.le hv)).contDiffWithinAt
  contMDiffOn_centreShift := by
    rintro ⟨z, s⟩ ⟨hz, -⟩
    refine ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_).contMDiffWithinAt
    refine ((contDiffAt_shiftMap hz s).contMDiffAt.comp
      (g := fun a : EuclideanSpace ℝ (Fin 4) × ℝ => shiftMap a.1 a.2)
      (f := fun q : BallCentre × ℝ => ((q.1 : EuclideanSpace ℝ (Fin 4)), q.2)) (z, s)
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd)
        (z, s))).congr_of_eventuallyEq ?_
    filter_upwards [(BallCentre.isOpen_endSet.preimage continuous_fst).mem_nhds hz] with q hq
    exact coe_endShift hq q.2
  contDiffOn_legShift _ := fun a ha =>
    (Leg.contDiffAt_endShift ballLevel_pos.le ha.1 a.2).contDiffWithinAt
  continuousOn_centreProj := E.continuousOn_endProjection hσ hσ1
  continuousOn_legProj i := (L i).continuousOn_tubeProj hσ hσ1 i _ _ _ ballLevel_pos.le
  smul_eq g z hz := by
    have hp : ballPos ((g • z : BallCentre) : EuclideanSpace ℝ (Fin 4)) =
        ballPos (z : EuclideanSpace ℝ (Fin 4)) :=
      congrArg Subtype.val (congrArg Prod.fst (coords_smul g z))
    have hgz : g • z ∈ BallCentre.endSet := by
      show ballLevel < _
      rw [hp]
      exact hz
    refine ⟨by rw [BallCentre.endHeight, BallCentre.endHeight, hp], ?_,
      endShift_smul g hz hgz⟩
    have hang : angle (g • z) = twist g * angle z := congrArg Prod.snd (coords_smul g z)
    have hn : twist g ^ n = 1 := Circle.ext (by
      rw [Circle.coe_pow, Circle.coe_one, twist, ← Units.val_pow_eq_pow_val,
        (mem_rootsOfUnity n _).1 g.2, Units.val_one])
    simp only [endProjection, hp, hang, mul_pow, hn, one_mul]
  rot_eq i h v hv := ⟨(L i).endHeight_rot ballLevel h v,
    (L i).tubeProj_rot (E.mul_weight i) i _ _ ballLevel_pos.le h hv,
    fun s => (L i).endShift_rot ballLevel h v s⟩
  centreShift_eq z hz := by
    have h1 : 0 < ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) :=
      zero_lt_one.trans_le (one_le_ballRadius hz)
    refine ⟨coords.injective (Prod.ext (Subtype.ext ?_) ?_), fun s => ⟨?_, ?_, fun s' => ?_⟩⟩
    · show ballPos _ = ballPos _
      rw [ballPos_endShift hz, BallCentre.endHeight, Real.exp_log (sub_pos.2 hz), add_sub_cancel,
        div_self h1.ne', one_smul]
    · exact angle_endShift hz _
    · rw [BallCentre.endHeight, ballRadius_endShift hz, add_sub_cancel_left, Real.log_exp]
    · simp only [endProjection, direction_endShift hz, angle_endShift hz]
    · refine coords.injective (Prod.ext (Subtype.ext ?_) ?_)
      · show ballPos _ = ballPos _
        rw [ballPos_endShift (BallCentre.endShift_mem hz s), ballRadius_endShift hz,
          ballPos_endShift hz, ballPos_endShift hz, smul_smul,
          div_mul_div_cancel₀ (add_pos ballLevel_pos (Real.exp_pos s)).ne']
      · show angle _ = angle _
        rw [angle_endShift (BallCentre.endShift_mem hz s), angle_endShift hz, angle_endShift hz]
  legShift_eq i v hv := ⟨Leg.endShift_height ballLevel_pos.le hv, fun s =>
    ⟨Leg.endHeight_endShift ballLevel_pos.le hv s, by
      refine congrArg (tubeChart σ p i) (Subtype.ext ?_)
      have hpos : (0 : ℝ) < (ballLevel + Real.exp s) / ‖Leg.snd v‖ :=
        div_pos (add_pos ballLevel_pos (Real.exp_pos s))
          (norm_pos_iff.2 (Leg.snd_ne_zero_of_mem_endSet ballLevel_pos.le hv))
      simp only [Leg.tubeCoord, Leg.meridian, Leg.endShift, Leg.fst_pairEquiv, Leg.snd_pairEquiv,
        axisUnit_real_mul hpos],
    fun s' => Leg.endShift_endShift ballLevel_pos.le hv s s'⟩⟩
  exists_smul_of_eq z hz z' hz' ht he := by
    rw [E.endProjection_of_mem hσ hσ1 hz, E.endProjection_of_mem hσ hσ1 hz'] at he
    obtain ⟨hq, hu⟩ := squeezedOuter_inj hσ hσ1 he
    have hr : ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) =
        ballRadius (ballPos (z' : EuclideanSpace ℝ (Fin 4))) := by
      have := Real.log_injOn_pos (mem_Ioi.2 (sub_pos.2 hz)) (mem_Ioi.2 (sub_pos.2 hz')) ht
      linarith
    rw [← hr] at hq hu
    have hp : ballPos (z : EuclideanSpace ℝ (Fin 4)) = ballPos (z' : EuclideanSpace ℝ (Fin 4)) :=
      smul_right_injective _ (inv_ne_zero (zero_lt_one.trans_le (one_le_ballRadius hz)).ne') hq
    rw [← hp, mul_left_inj] at hu
    refine ⟨rootsOfUnity.mkOfPowEq (n := n) ((angle z' / angle z : Circle) : ℂ) ?_,
      coords.injective ?_⟩
    · rw [← Circle.coe_pow, div_pow, hu, div_self', Circle.coe_one]
    · rw [coords_smul]
      refine Prod.ext (Subtype.ext hp) ?_
      show twist (n := n) _ * angle z = angle z'
      refine Eq.trans ?_ (div_mul_cancel (angle z') (angle z))
      exact congrArg (· * angle z) (Circle.ext rfl)
  exists_rot_of_eq i j v hv w hw ht he := by
    obtain rfl := (L i).eq_of_tubeProj_eq he
    exact ⟨rfl, (L i).exists_rot_of_tubeProj_eq (E.mul_weight i) hσ hσ1 i _ _ hv hw ht he⟩
  mem_region_of_eq i z hz v _ _ he := by
    rw [E.endProjection_of_mem hσ hσ1 hz] at he
    exact (L i).one_lt_norm_fst_of_tubeProj_eq hσ hσ1 i _ _ _ he.symm
  arm_mem_iff i _ hv := E.arm_mem_endSet_iff hσ hσ1 i hv
  arm_eq i v hv hve := by
    obtain ⟨d, -, hd1, hd, hpos, hang⟩ := E.arm_far hσ hσ1 i hv hve
    have hS : (0 : ℝ) < ‖Leg.snd v‖ := ballLevel_pos.trans hve
    have hmem := (E.arm_mem_endSet_iff hσ hσ1 i hv).2 hve
    have hrad : ballRadius (ballPos (K.arm i v : EuclideanSpace ℝ (Fin 4))) = ‖Leg.snd v‖ := by
      rw [hpos, ballRadius_smul hS.le (disc_mem_sphereTwo hσ hσ1 i hd1)]
    refine ⟨?_, E.endProjection_arm hσ hσ1 i hv hve, fun s => ?_⟩
    · show Real.log _ = Real.log _
      rw [hrad]
    have hf : Leg.fst (Leg.endShift ballLevel v s) = Leg.fst v := Leg.fst_pairEquiv _
    have hr : Leg.endShift ballLevel v s ∈ Leg.region := by
      rw [Leg.mem_region, hf]
      exact hv
    have hve' := Leg.endShift_mem ballLevel_pos.le hve s
    obtain ⟨d', -, -, hd', hpos', hang'⟩ := E.arm_far hσ hσ1 i hr hve'
    have hn := Leg.norm_snd_endShift ballLevel_pos.le hve s
    have hax : axisUnit (Leg.snd (Leg.endShift ballLevel v s)) = axisUnit (Leg.snd v) := by
      rw [Leg.endShift, Leg.snd_pairEquiv,
        axisUnit_real_mul (div_pos (add_pos ballLevel_pos (Real.exp_pos s)) hS)]
    have hdd : d' = d := by rw [hd', hd, hax, hf]
    refine ⟨hr, coords.injective (Prod.ext (Subtype.ext ?_) ?_)⟩
    · show ballPos _ = ballPos _
      rw [ballPos_endShift hmem, hrad, hpos, hpos', hdd, hn, smul_smul, div_mul_cancel₀ _ hS.ne']
    · show angle _ = angle _
      rw [angle_endShift hmem, hang, hang', hf]
  exists_proj_eq e := by
    rcases e.2 with ⟨x, hx, he⟩ | he
    · by_cases hsmall : ∃ i, discRadius σ i x.1 < 1
      · obtain ⟨i, hi⟩ := hsmall
        obtain ⟨y, hy, -, -, hye⟩ := exists_tubeEmb_eq (p := p) hσ hσ1 hx hi
        obtain ⟨v, hv, hve⟩ := (L i).exists_tubeProj_eq (σ := σ) (p := p) i
          ((E.sign i : ℤ) * E.power i) (-E.sign i) (-E.sign i) ballLevel_pos.le ⟨y, hy⟩
        exact Or.inr ⟨i, v, hv, hve.trans (Subtype.ext (hye.trans he))⟩
      · simp only [not_exists, not_lt] at hsmall
        have hmemX : (ballLevel + 1) • (x.1 : ℂ × ℝ) ∈ ballDomain := by
          rintro j ⟨t, ht, e⟩
          have e' := congrArg (fun Y : ℂ × ℝ => (ballLevel + 1)⁻¹ • Y) e
          have hb : (ballLevel + 1) ≠ 0 := (add_pos ballLevel_pos one_pos).ne'
          have hd : ballLevel + 1 = t := by
            have e2 := congrArg ballRadius e
            rw [ballRadius_smul (add_pos ballLevel_pos one_pos).le x.1.2] at e2
            simpa [ballRadius, Circle.norm_coe, Real.sqrt_sq (zero_le_one.trans (mem_Ici.1 ht)),
              abs_of_nonneg (zero_le_one.trans (mem_Ici.1 ht))] using e2.symm
          subst hd
          simp only [inv_smul_smul₀ hb, Prod.smul_mk, Complex.real_smul, smul_zero, ← mul_assoc,
            ← Complex.ofReal_mul, inv_mul_cancel₀ hb, Complex.ofReal_one, one_mul] at e'
          have h1 := hsmall j
          rw [← e', ← disc_zero σ, discRadius_disc hσ hσ1 j (by simp), norm_zero] at h1
          linarith
        obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
          ((x.2 / E.angleMap (x.1 : ℂ × ℝ) : Circle) : ℂ) (NeZero.pos n)
        have hy1 : ‖y‖ = 1 := by
          have h := congrArg norm hy
          rw [norm_pow, Circle.norm_coe] at h
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg y) (NeZero.ne n)).1 h
        let z : BallCentre := ⟨point ((ballLevel + 1) • (x.1 : ℂ × ℝ))
          ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩, point_mem hmemX _⟩
        have hzp : ballPos (z : EuclideanSpace ℝ (Fin 4)) = (ballLevel + 1) • (x.1 : ℂ × ℝ) :=
          ballPos_point _ _
        have hzr : ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))) = ballLevel + 1 := by
          rw [hzp, ballRadius_smul (add_pos ballLevel_pos one_pos).le x.1.2]
        have hz : z ∈ BallCentre.endSet := by
          show ballLevel < _
          rw [hzr]
          linarith
        have hzq : (ballRadius (ballPos (z : EuclideanSpace ℝ (Fin 4))))⁻¹ •
            ballPos (z : EuclideanSpace ℝ (Fin 4)) = (x.1 : ℂ × ℝ) := by
          rw [hzr, hzp, inv_smul_smul₀ (add_pos ballLevel_pos one_pos).ne']
        have hza : angle z ^ n = x.2 / E.angleMap (x.1 : ℂ × ℝ) := by
          rw [show angle z = ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩ from axisUnit_snd_point _ _]
          exact Circle.ext hy
        refine Or.inl ⟨z, hz, Subtype.ext ?_⟩
        rw [E.endProjection_of_mem hσ hσ1 hz, ← he]
        refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) ?_)
        · show squeeze σ _ = _
          rw [hzq, squeeze_of_forall hsmall]
        · show angle z ^ n * E.angleMap _ = x.2
          rw [hzq, hza, div_mul_cancel]
    · obtain ⟨i, y, hy, hye⟩ := mem_iUnion.1 he
      obtain ⟨v, hv, hve⟩ := (L i).exists_tubeProj_eq (σ := σ) (p := p) i
        ((E.sign i : ℤ) * E.power i) (-E.sign i) (-E.sign i) ballLevel_pos.le ⟨y, hy⟩
      exact Or.inr ⟨i, v, hv, hve.trans (Subtype.ext hye)⟩
  isClosed_centre_tail t := by
    convert isClosed_le (continuous_const (y := ballLevel + Real.exp t))
      continuous_ballRadius_pos using 1
    ext z
    refine ⟨fun hh => ?_, fun (h : ballLevel + Real.exp t ≤ _) => ?_⟩
    · have := (Real.le_log_iff_exp_le (sub_pos.2 hh.1)).1 hh.2
      show ballLevel + Real.exp t ≤ _
      linarith
    · have h1 : z ∈ BallCentre.endSet := by
        show ballLevel < _
        linarith [Real.exp_pos t]
      exact ⟨h1, (Real.le_log_iff_exp_le (sub_pos.2 h1)).2 (by linarith)⟩
  isClosed_leg_tail i t := (L i).isClosed_tail t

end BallEndData

end CassonGordon

end
