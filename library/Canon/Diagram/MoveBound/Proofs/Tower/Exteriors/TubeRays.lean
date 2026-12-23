/-
A tube as solid tori made of rays.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.ShiftedPrism
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.LowDimensionalTopology.Tower.SphereExterior
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A tube as solid tori made of rays

The thickened edges of a closed polygon are glued to a map of `Circle × ℂ`.  Near the core it
follows rays from the polygon, on the torus of radius one it is the side of the tube, and a thin
one is an open embedding, so the tubes are solid tori.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.edgewise`: maps given edge by edge, on a circle.
* `LowDimensionalTopology.Tower.Tube.coreLoop`, `rayDir`, `rayVel`, `torusMap`.

## Main results

* `LowDimensionalTopology.Tower.Tube.torusMap_polar`: near the core there are rays.
* `LowDimensionalTopology.Tower.Tube.eventually_exists_solidTori`: thin tubes are solid tori.
-/

open Set Filter Reidemeister Metric Topology
open scoped Real

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

variable {k n : ℕ} {β X : Type*}

/-- A map given edge by edge, read on the circle. -/
def edgewise (f : Fin k × ZMod n → ℝ × β → X) (i : Fin k) (p : Circle × β) : X :=
  f (i, (⌊Complex.arg (p.1 : ℂ) * (n / (2 * π))⌋ : ℤ))
    (Int.fract (Complex.arg (p.1 : ℂ) * (n / (2 * π))), p.2)

/-- On the universal cover it is given by the whole and the fractional part. -/
theorem edgewise_exp (f : Fin k × ZMod n → ℝ × β → X) (i : Fin k) (θ : ℝ) (y : β) :
    edgewise f i (Circle.exp θ, y) =
      f (i, (⌊θ * (n / (2 * π))⌋ : ℤ)) (Int.fract (θ * (n / (2 * π))), y) := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  have h : Complex.arg (Circle.exp θ : ℂ) * (n / (2 * π)) =
      θ * (n / (2 * π)) + ((j * n : ℤ) : ℝ) := by
    rw [hj]
    push_cast
    field_simp
  simp only [edgewise, h, Int.floor_add_intCast, Int.fract_add_intCast]
  simp

/-- It is the given map on each closed edge if consecutive ones agree at their common end. -/
theorem edgewise_exp_of_mem [NeZero n] {f : Fin k × ZMod n → ℝ × β → X}
    (hglue : ∀ a y, f a (1, y) = f (cyclicNext (Fin k) n a) (0, y)) (i : Fin k) (K : ℤ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (y : β) :
    edgewise f i (Circle.exp ((K + s) * (2 * π / n)), y) = f (i, (K : ZMod n)) (s, y) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [edgewise_exp, show (K + s) * (2 * π / n) * (n / (2 * π)) = (K : ℝ) + s by field_simp,
    Int.floor_intCast_add, Int.fract_intCast_add]
  rcases hs.2.lt_or_eq with h | h
  · rw [Int.floor_eq_zero_iff.2 ⟨hs.1, h⟩, add_zero, Int.fract_eq_self.2 ⟨hs.1, h⟩]
  · subst h
    rw [Int.floor_one, Int.fract_one, hglue]
    simp [cyclicNext]

/-- A map given by continuous maps that agree at the common ends is continuous. -/
theorem continuous_edgewise [TopologicalSpace β] [TopologicalSpace X] [NeZero n]
    {f : Fin k × ZMod n → ℝ × β → X} (hf : ∀ a, Continuous (f a))
    (hglue : ∀ a y, f a (1, y) = f (cyclicNext (Fin k) n a) (0, y)) (i : Fin k) :
    Continuous (edgewise f i) := by
  have hq : IsOpenQuotientMap Circle.exp := ⟨Circle.exp_surjective, Circle.exp.continuous,
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩
  refine (hq.prodMap IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let g : ℝ × β → X := fun p => edgewise f i (Circle.exp (p.1 * (2 * π / n)), p.2)
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    set K := ⌊p.1⌋
    have hc : ∀ L : ℤ, ContinuousOn g (Icc (L : ℝ) (L + 1) ×ˢ univ) := fun L => by
      refine (show ContinuousOn (fun q : ℝ × β => f (i, (L : ZMod n)) (q.1 - L, q.2)) _ from
        ((hf (i, (L : ZMod n))).comp
          ((continuous_fst.sub continuous_const).prodMk continuous_snd)).continuousOn).congr ?_
      rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, -⟩
      have h := edgewise_exp_of_mem hglue i L (s := x - L) ⟨by linarith, by linarith⟩ y
      simpa [g] using h
    refine ((hc (K - 1)).union_of_isClosed (hc K) (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)).continuousAt (mem_of_superset
        (prod_mem_nhds (Ioo_mem_nhds (a := (K : ℝ) - 1) (b := K + 1)
          (by linarith [Int.floor_le p.1]) (Int.lt_floor_add_one p.1)) univ_mem) ?_)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases le_total x (K : ℝ) with h | h
    · exact .inl ⟨⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩, hy⟩
    · exact .inr ⟨⟨h, hx.2.le⟩, hy⟩
  have e : edgewise f i ∘ Prod.map Circle.exp id =
      fun p : ℝ × β => g (p.1 * (n / (2 * π)), p.2) := funext fun p => by
    simp only [g, Function.comp_apply, Prod.map, id]
    rw [show p.1 * (n / (2 * π)) * (2 * π / n) = p.1 by field_simp]
  rw [e]
  fun_prop

/-- The coordinates of a complex number in the plane. -/
def planeCoord (u : ℂ) : ℝ × ℝ :=
  (u.re, u.im)

/-- Only zero has zero coordinates. -/
theorem planeCoord_eq_zero {u : ℂ} : planeCoord u = 0 ↔ u = 0 := by
  simp [planeCoord, Complex.ext_iff, Prod.ext_iff]

/-- The weight of a point off the origin is positive. -/
theorem planeGauge_planeCoord_pos {u : ℂ} (hu : u ≠ 0) : 0 < planeGauge (planeCoord u) :=
  planeGauge_pos fun h => hu (planeCoord_eq_zero.1 h)

/-- The coordinates of a multiple. -/
theorem planeCoord_smul (c : ℝ) (u : ℂ) : planeCoord (c • u) = c • planeCoord u := by
  simp [planeCoord]

/-- A point is no larger than its weight. -/
theorem norm_le_planeGauge (y : ℝ × ℝ) : ‖y‖ ≤ planeGauge y := by
  have h0 := planeWeights_nonneg y 0
  have h1 := planeWeights_nonneg y 1
  have h2 := planeWeights_nonneg y 2
  have h := planeWeights_eq_point y
  conv_lhs => rw [← h]
  rw [Prod.norm_def, max_le_iff, planeGauge, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  constructor <;> constructor <;> linarith

/-- The point of weight one in the direction of a point of the circle. -/
def unitWeightPoint (u : Circle) : ℝ × ℝ :=
  (planeGauge (planeCoord u))⁻¹ • planeCoord u

/-- It has weight one. -/
theorem planeGauge_unitWeightPoint (u : Circle) : planeGauge (unitWeightPoint u) = 1 := by
  have h := planeGauge_planeCoord_pos (Circle.coe_ne_zero u)
  rw [unitWeightPoint, planeGauge_smul (inv_pos.2 h).le, inv_mul_cancel₀ h.ne']

/-- It depends continuously on the direction. -/
theorem continuous_unitWeightPoint : Continuous unitWeightPoint := by
  have hc : Continuous fun u : Circle => planeCoord u := by unfold planeCoord; fun_prop
  exact ((continuous_planeGauge.comp hc).inv₀ fun u =>
    (planeGauge_planeCoord_pos (Circle.coe_ne_zero u)).ne').smul hc

/-- The plane squashed radially onto the points of weight less than one. -/
def gaugeSquash (u : ℂ) : ℝ × ℝ :=
  (‖u‖ / ((1 + ‖u‖) * planeGauge (planeCoord u))) • planeCoord u

/-- The weight of a squashed point. -/
theorem planeGauge_gaugeSquash (u : ℂ) : planeGauge (gaugeSquash u) = ‖u‖ / (1 + ‖u‖) := by
  have h0 := planeGauge_nonneg (planeCoord u)
  rw [gaugeSquash, planeGauge_smul (by positivity)]
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have := planeGauge_planeCoord_pos hu
    field_simp

/-- A squashed point on a ray. -/
theorem gaugeSquash_smul {s : ℝ} (hs : 0 ≤ s) (u : Circle) :
    gaugeSquash (s • (u : ℂ)) = (s / (1 + s)) • unitWeightPoint u := by
  have h := planeGauge_planeCoord_pos (Circle.coe_ne_zero u)
  rw [gaugeSquash, unitWeightPoint, planeCoord_smul, planeGauge_smul hs, norm_smul,
    Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hs, smul_smul, smul_smul]
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  · congr 1
    field_simp

/-- Squashing is continuous. -/
theorem continuous_gaugeSquash : Continuous gaugeSquash := by
  have hc : Continuous fun u : ℂ => planeCoord u := by unfold planeCoord; fun_prop
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : gaugeSquash 0 = 0 := by simp [gaugeSquash]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun x => (norm_le_planeGauge _).trans
      ((planeGauge_gaugeSquash x).le.trans (div_le_self (norm_nonneg x) (by simp)))) ?_
    simpa using (continuous_norm.tendsto (0 : ℂ))
  · refine ((continuous_norm.continuousAt).div ((continuousAt_const.add
      continuous_norm.continuousAt).mul (continuous_planeGauge.comp hc).continuousAt) ?_).smul
        hc.continuousAt
    exact (mul_pos (by positivity : (0 : ℝ) < 1 + ‖u‖) (planeGauge_planeCoord_pos hu)).ne'

/-- Squashing is injective. -/
theorem injective_gaugeSquash : Function.Injective gaugeSquash := fun u v h => by
  have hn : ‖u‖ / (1 + ‖u‖) = ‖v‖ / (1 + ‖v‖) := by
    rw [← planeGauge_gaugeSquash, ← planeGauge_gaugeSquash, h]
  have hnorm : ‖u‖ = ‖v‖ := by
    field_simp at hn
    linarith
  rcases eq_or_ne u 0 with rfl | hu
  · rw [norm_zero] at hnorm
    exact (norm_eq_zero.1 hnorm.symm).symm
  have hv : v ≠ 0 := fun h0 => by simp [h0] at hnorm; exact hu hnorm
  obtain ⟨c, hc, hu'⟩ : ∃ c : ℝ, 0 < c ∧ planeCoord u = c • planeCoord v := by
    have := planeGauge_planeCoord_pos hu
    have := planeGauge_planeCoord_pos hv
    refine ⟨planeGauge (planeCoord u) / planeGauge (planeCoord v), by positivity, ?_⟩
    have : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    simp only [gaugeSquash, ← hnorm] at h
    have h' := congrArg (fun y => ((1 + ‖u‖) * planeGauge (planeCoord u) / ‖u‖) • y) h
    simp only [smul_smul] at h'
    rw [show (1 + ‖u‖) * planeGauge (planeCoord u) / ‖u‖ *
        (‖u‖ / ((1 + ‖u‖) * planeGauge (planeCoord u))) = 1 by field_simp, one_smul] at h'
    rw [show planeGauge (planeCoord u) / planeGauge (planeCoord v) = (1 + ‖u‖) *
      planeGauge (planeCoord u) / ‖u‖ * (‖u‖ / ((1 + ‖u‖) * planeGauge (planeCoord v))) by
        field_simp]
    exact h'
  have huv : u = c • v := by
    rw [Prod.ext_iff] at hu'
    exact Complex.ext (by simpa [planeCoord] using hu'.1) (by simpa [planeCoord] using hu'.2)
  rw [huv, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hnorm
  rw [huv, show c = 1 from mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (hnorm.trans (one_mul _).symm),
    one_smul]

variable (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
  (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3))

/-- A component of the polygon, read on the circle. -/
def coreLoop (i : Fin k) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  polyCurve v i (Complex.arg (z : ℂ) * (n / (2 * π)))

/-- It is the polygon at the rescaled parameter. -/
theorem coreLoop_exp (i : Fin k) (θ : ℝ) :
    coreLoop v i (Circle.exp θ) = polyCurve v i (θ * (n / (2 * π))) := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  rw [coreLoop, hj, ← (periodic_polyCurve v i).int_mul j (θ * (n / (2 * π)))]
  congr 1
  field_simp

/-- The velocity of a ray over the height `t` of an edge. -/
def rayDir (a : Fin k × ZMod n) (t : ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 3) :=
  rayOffset (o a) (o (cyclicNext (Fin k) n a)) (unitRamp (2 * t - 1 / 2)) (unitWeightPoint u)

/-- The velocities of the rays of one component. -/
def rayVel (i : Fin k) (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  edgewise (fun a q => rayDir o a q.1 q.2) i p

/-- The velocity does not change on the lower quarter of an edge. -/
theorem rayDir_of_le {t : ℝ} (ht : t ≤ 1 / 4) (a : Fin k × ZMod n) (u : Circle) :
    rayDir o a t u = ∑ j, planeWeights (unitWeightPoint u) j • o a j := by
  rw [rayDir, show unitRamp (2 * t - 1 / 2) = 0 by
    rw [unitRamp, max_eq_left ((min_le_right _ _).trans (by linarith))], rayOffset_zero]

/-- The velocity does not change on the upper quarter of an edge. -/
theorem rayDir_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) (a : Fin k × ZMod n) (u : Circle) :
    rayDir o a t u =
      ∑ j, planeWeights (unitWeightPoint u) j • o (cyclicNext (Fin k) n a) j := by
  rw [rayDir, show unitRamp (2 * t - 1 / 2) = 1 by
    rw [unitRamp, min_eq_left (by linarith), max_eq_right zero_le_one], rayOffset_one]

/-- The velocities are continuous. -/
theorem continuous_rayVel [NeZero n] (i : Fin k) : Continuous (rayVel o i) := by
  refine continuous_edgewise (f := fun a q => rayDir o a q.1 q.2) (fun a => ?_) (fun a u => ?_) i
  · exact (continuous_rayOffset (o a) (o (cyclicNext (Fin k) n a))).comp
      (f := fun q : ℝ × Circle => (unitRamp (2 * q.1 - 1 / 2), unitWeightPoint q.2))
      ((by unfold unitRamp; fun_prop : Continuous fun q : ℝ × Circle =>
        unitRamp (2 * q.1 - 1 / 2)).prodMk (continuous_unitWeightPoint.comp continuous_snd))
  · rw [rayDir_of_ge o (by norm_num), rayDir_of_le o (by norm_num)]

/-- The solid torus of the thickened edges of one component. -/
def torusMap (ε : ℝ) (i : Fin k) (p : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  edgewise (fun a q => shiftPoint (cyclicNext (Fin k) n) v o (2 * ε) a (q.1, gaugeSquash q.2)) i p

/-- The solid torus is continuous. -/
theorem continuous_torusMap [NeZero n] (ε : ℝ) (i : Fin k) : Continuous (torusMap v o ε i) :=
  continuous_edgewise (fun a => (continuous_shiftPoint _ v o (2 * ε) a).comp
      (continuous_fst.prodMk (continuous_gaugeSquash.comp continuous_snd)))
    (fun a y => shiftPoint_one _ v o (2 * ε) a (gaugeSquash y)) i

/-- **Near the core the solid torus is made of rays.** -/
theorem torusMap_polar (ε : ℝ) (i : Fin k) (z u : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 3)) :
    torusMap v o ε i (z, s • (u : ℂ)) =
      coreLoop v i z + (2 * ε * (s / (1 + s))) • rayVel o i (z, u) := by
  have hσ : planeGauge ((s / (1 + s)) • unitWeightPoint u) ≤ 1 / 4 := by
    rw [planeGauge_smul (div_nonneg hs.1 (by linarith [hs.1])), planeGauge_unitWeightPoint, mul_one,
      div_le_iff₀ (by linarith [hs.1])]
    linarith [hs.2]
  simp only [torusMap, edgewise, shiftPoint, gaugeSquash_smul hs.1, coreLoop, rayVel, rayDir,
    heightBlend_of_le_quarter hσ, rayOffset_smul _ _ _ (div_nonneg hs.1 (by linarith [hs.1] :
      (0 : ℝ) ≤ 1 + s)), smul_smul, polyCurve_eq_edgePoint, edgePoint_eq_add]

/-- The core of the solid torus is the polygon. -/
theorem torusMap_zero (ε : ℝ) (i : Fin k) (z : Circle) :
    torusMap v o ε i (z, 0) = coreLoop v i z := by
  simpa using torusMap_polar v o ε i z 1 (s := 0) ⟨le_rfl, by norm_num⟩

/-- **The torus of radius one is the side of the tube.** -/
theorem torusMap_circle (ε : ℝ) (i : Fin k) (z u : Circle) :
    torusMap v o ε i (z, (u : ℂ)) = tubePoint (cyclicNext (Fin k) n) v o ε
      (i, (⌊Complex.arg (z : ℂ) * (n / (2 * π))⌋ : ℤ))
      (Int.fract (Complex.arg (z : ℂ) * (n / (2 * π))), planeWeights (unitWeightPoint u)) := by
  have hg := planeGauge_unitWeightPoint u
  have h := shiftPoint_half (cyclicNext (Fin k) n) v o (2 * ε)
    (i, (⌊Complex.arg (z : ℂ) * (n / (2 * π))⌋ : ℤ))
    (p := (Int.fract (Complex.arg (z : ℂ) * (n / (2 * π))), planeWeights (unitWeightPoint u)))
    (planeWeights_mem hg.le) hg
  simp only [planeWeights_eq_point, mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] at h
  rw [← h]
  simp only [torusMap, edgewise]
  have e := gaugeSquash_smul zero_le_one u
  rw [one_smul, show (1 : ℝ) / (1 + 1) = 2⁻¹ by norm_num] at e
  rw [e]

/-- Every point of the side of the tube is on a torus of radius one. -/
theorem exists_torusMap_eq_tubePoint [NeZero n] (ε : ℝ) (a : Fin k × ZMod n)
    {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) (hsum : p.2 0 + p.2 1 + p.2 2 = 1) :
    ∃ z : Circle, ∃ u : Circle, ∀ (v : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3))
      (o : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)),
      torusMap v o ε a.1 (z, (u : ℂ)) = tubePoint (cyclicNext (Fin k) n) v o ε a p := by
  obtain ⟨K, hK⟩ := ZMod.intCast_surjective a.2
  set y : ℂ := ⟨p.2 0 - p.2 1 - p.2 2, p.2 1 - p.2 2⟩ with hy
  have hw : planeWeights (planeCoord y) = p.2 := planeWeights_point hp.2
  have hg : planeGauge (planeCoord y) = 1 := by rw [planeGauge, hw, hsum]
  have hy0 : y ≠ 0 := fun h => by simp [h, planeCoord, planeGauge, planeWeights] at hg
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  refine ⟨Circle.exp ((K + p.1) * (2 * π / n)), ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne'])⟩,
    fun v o => ?_⟩
  rw [torusMap, edgewise_exp_of_mem (fun b z => shiftPoint_one _ v o (2 * ε) b (gaugeSquash z))
    a.1 K hp.1, hK, show ((a.1, a.2) : Fin k × ZMod n) = a from rfl]
  have h := shiftPoint_half (cyclicNext (Fin k) n) v o (2 * ε) a hp.2 hsum
  rw [mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] at h
  rw [← h]
  congr 2
  show gaugeSquash (‖y‖⁻¹ • y) = (2 : ℝ)⁻¹ • planeCoord y
  rw [gaugeSquash, planeCoord_smul, planeGauge_smul (by positivity), hg, norm_smul, norm_inv,
    norm_norm, inv_mul_cancel₀ hyn.ne', smul_smul]
  congr 1
  field_simp
  norm_num

variable {v o}

/-- Side and core of a tube that is embedded. -/
theorem notMem_openTube_of_sum_eq_one {ε : ℝ}
    (htube : IsEmbeddedTube (cyclicNext (Fin k) n) v o ε) {a : Fin k × ZMod n}
    {p : ℝ × (Fin 3 → ℝ)} (hp : p ∈ PrismParam) (hsum : p.2 0 + p.2 1 + p.2 2 = 1) :
    tubePoint (cyclicNext (Fin k) n) v o ε a p ∉ openTube (cyclicNext (Fin k) n) v o ε := by
  rw [mem_openTube_iff htube hp, hsum]
  exact lt_irrefl 1

/-- A connected set that misses the frontier of an open set and meets it lies in it. -/
theorem subset_of_isPreconnected_of_disjoint {S O : Set X} [TopologicalSpace X] (hO : IsOpen O)
    (hS : IsPreconnected S) (hd : ∀ x ∈ S, x ∈ closure O → x ∈ O) (hne : (S ∩ O).Nonempty) :
    S ⊆ O :=
  (hS.subset_or_subset hO isClosed_closure.isOpen_compl
    (disjoint_left.2 fun x h h' => h' (subset_closure h))
    fun x hx => (em (x ∈ closure O)).imp (hd x hx) id).resolve_right fun h => by
      obtain ⟨x, hx, hxO⟩ := hne
      exact h hx (subset_closure hxO)

/-- **Thin tubes are solid tori made of rays.** -/
theorem eventually_exists_solidTori [NeZero n] (hn : 3 ≤ n)
    (hv : IsEmbedded (cyclicNext (Fin k) n) v)
    {ν : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    (hfr : IsTubeFrame (cyclicNext (Fin k) n) v ν o) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsEmbeddedTube (cyclicNext (Fin k) n) v o ε ∧
      ∃ τ : SolidTori k, τ.map = torusMap v o ε ∧
        τ.openSet = openTube (cyclicNext (Fin k) n) v o ε := by
  have hnext := cyclicNext_injective (Fin k) n
  have hfix : ∀ a : Fin k × ZMod n, cyclicNext (Fin k) n a ≠ a := fun a h => by
    have h2 := congrArg Prod.snd h
    simp only [cyclicNext, add_eq_left] at h2
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero h2
  have hdouble : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => mul_pos two_pos hε)
  filter_upwards [hdouble (eventually_shiftPoint_inj hnext hv hfr),
    eventually_tubePoint_inj hnext hv hfr] with ε hinj htube
  have hray : ∀ y : ℂ, ∀ t : ℝ, (Int.fract t, gaugeSquash y) ∈ RayParam := fun y t =>
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      rw [planeGauge_gaugeSquash, div_le_one (by positivity)]; linarith [norm_nonneg y]⟩
  have hsame : ∀ i j : Fin k, ∀ p q : Circle × ℂ,
      torusMap v o ε i p = torusMap v o ε j q → i = j ∧ p = q := by
    intro i j p q h
    obtain ⟨hab, hpq⟩ := hinj _ _ _ (hray _ _) _ (hray _ _) (Int.fract_lt_one _)
      (Int.fract_lt_one _) h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hpq
    obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1 h2
    refine ⟨h1, Prod.ext ?_ (injective_gaugeSquash h4)⟩
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1, Circle.exp_eq_exp]
    refine ⟨-l, ?_⟩
    set x := Complex.arg (p.1 : ℂ) * (n / (2 * π))
    set x' := Complex.arg (q.1 : ℂ) * (n / (2 * π))
    have hl' : (⌊x'⌋ : ℝ) - ⌊x⌋ = n * l := by exact_mod_cast hl
    have hx : Complex.arg (p.1 : ℂ) = x * (2 * π / n) := by
      simp only [x]; field_simp
    have hx' : Complex.arg (q.1 : ℂ) = x' * (2 * π / n) := by
      simp only [x']; field_simp
    rw [hx, hx', show x = x' - n * l by
      have := Int.floor_add_fract x
      have := Int.floor_add_fract x'
      linarith [show Int.fract x = Int.fract x' from h3]]
    push_cast
    field_simp
    ring
  have hopen : ∀ i, IsOpenEmbedding (torusMap v o ε i) := fun i => by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_torusMap v o ε i)
      (fun p q h => (hsame i i p q h).2) ?_
    exact Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 1) × ℂ) (F := EuclideanSpace ℝ (Fin 3))
      (by simp [Complex.finrank_real_complex]) (ι := id) continuous_id Function.injective_id
      (fun p => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) p.1).prod (OpenPartialHomeomorph.refl ℂ),
        mem_chart_source _ p.1, mem_univ _⟩)
      (fun q => ⟨OpenPartialHomeomorph.refl _, mem_univ _⟩)
      (continuous_torusMap v o ε i) fun p q h => (hsame i i p q h).2
  let τ : SolidTori k := ⟨torusMap v o ε, hopen, fun i j hij => disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq⟩ := hx'
    exact hij (hsame i j p q hq.symm).1⟩
  refine ⟨htube, τ, rfl, ?_⟩
  set O := openTube (cyclicNext (Fin k) n) v o ε
  have hO : IsOpen O := isOpen_openTube hnext hfix htube
  have hcl : ∀ x ∈ closure O, x ∈ O ∨ ∃ a, ∃ p ∈ PrismParam, p.2 0 + p.2 1 + p.2 2 = 1 ∧
      x = tubePoint (cyclicNext (Fin k) n) v o ε a p := fun x hx => by
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1
      (closure_minimal openTube_subset_tubeSet isCompact_tubeSet.isClosed hx)
    rcases hp.2.2.1.lt_or_eq with h | h
    · exact .inl ((mem_openTube_iff htube hp).2 h)
    · exact .inr ⟨a, p, hp, h, rfl⟩
  have hcoreO : ∀ (a : Fin k × ZMod n) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      tubePoint (cyclicNext (Fin k) n) v o ε a (t, 0) ∈ O := fun a t ht =>
    (mem_openTube_iff htube ⟨ht, fun _ => le_rfl, by simp, 0, rfl⟩).2 (by simp)
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun a => ?_)
  · refine subset_of_isPreconnected_of_disjoint hO (τ.isPreconnected_openPart i) ?_ ?_
    · rintro _ ⟨⟨z, y⟩, hy, rfl⟩ hcly
      refine (hcl _ hcly).resolve_right ?_
      rintro ⟨a, p, hp, hsum, he⟩
      obtain ⟨z', u, hzu⟩ := exists_torusMap_eq_tubePoint ε a hp hsum
      obtain ⟨-, h⟩ := hsame _ _ _ _ (he.trans (hzu v o).symm)
      have : y = (u : ℂ) := congrArg Prod.snd h
      simp [this, Circle.norm_coe] at hy
    · refine ⟨coreLoop v i 1, ⟨(1, 0), ⟨mem_univ _, by simp⟩, torusMap_zero v o ε i 1⟩, ?_⟩
      have := hcoreO (i, (⌊Complex.arg ((1 : Circle) : ℂ) * (n / (2 * π))⌋ : ℤ))
        (Int.fract (Complex.arg ((1 : Circle) : ℂ) * (n / (2 * π))))
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rwa [tubePoint_centre, ← polyCurve_eq_edgePoint] at this
  · rintro _ ⟨p, ⟨hp, hsum⟩, rfl⟩
    have hseg : ∀ c ∈ Icc (0 : ℝ) 1, (p.1, c • p.2) ∈ PrismParam ∧
        c * (p.2 0 + p.2 1 + p.2 2) < 1 := fun c hc => by
      obtain ⟨hs, hw, hle, j, hj⟩ := hp
      refine ⟨⟨hs, fun l => mul_nonneg hc.1 (hw l), ?_, j, by simp [hj]⟩, ?_⟩
      · simp
        nlinarith [hw 0, hw 1, hw 2, hc.1, hc.2]
      · nlinarith [hw 0, hw 1, hw 2, hc.1, hc.2]
    refine subset_of_isPreconnected_of_disjoint τ.isOpen_openSet
      (isPreconnected_Icc.image (fun c : ℝ => tubePoint (cyclicNext (Fin k) n) v o ε a
        (p.1, c • p.2)) ((continuous_tubePoint _ v o ε a).comp (by fun_prop)).continuousOn) ?_ ?_
      ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
    · rintro _ ⟨c, hc, rfl⟩ hx
      by_contra hno
      have hfront : tubePoint (cyclicNext (Fin k) n) v o ε a (p.1, c • p.2) ∈
          frontier τ.openSet := by
        rw [τ.isOpen_openSet.frontier_eq]; exact ⟨hx, hno⟩
      rw [τ.frontier_openSet] at hfront
      obtain ⟨i, ⟨z, y⟩, hy, he⟩ := mem_iUnion.1 hfront
      have hy1 : ‖y‖ = 1 := by simpa using hy
      set u : Circle := ⟨y, mem_sphere_zero_iff_norm.2 hy1⟩
      have e : torusMap v o ε i (z, y) = _ := torusMap_circle v o ε i z u
      have hg : planeWeights (unitWeightPoint u) 0 + planeWeights (unitWeightPoint u) 1 +
          planeWeights (unitWeightPoint u) 2 = 1 := planeGauge_unitWeightPoint u
      refine (notMem_openTube_of_sum_eq_one htube
        (a := (i, ((⌊Complex.arg (z : ℂ) * (n / (2 * π))⌋ : ℤ) : ZMod n)))
        (p := (Int.fract (Complex.arg (z : ℂ) * (n / (2 * π))), planeWeights (unitWeightPoint u)))
        ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, planeWeights_mem hg.le⟩ hg) ?_
      rw [← e]
      show τ.map i (z, y) ∈ O
      rw [he]
      exact (mem_openTube_iff htube (hseg c hc).1).2 (by simpa [mul_add] using (hseg c hc).2)
    · refine ⟨_, ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, mem_iUnion.2 ⟨a.1,
        (Circle.exp ((a.2.val + p.1) * (2 * π / n)), 0), ⟨mem_univ _, by simp⟩, ?_⟩⟩
      show torusMap v o ε a.1 _ = _
      rw [torusMap_zero, coreLoop_exp, show (a.2.val + p.1) * (2 * π / n) * (n / (2 * π)) =
        (a.2.val : ℝ) + p.1 by field_simp, polyCurve_val_add v a hp.1]
      simp only [zero_smul, tubePoint_centre]

end LowDimensionalTopology.Tower.Tube
