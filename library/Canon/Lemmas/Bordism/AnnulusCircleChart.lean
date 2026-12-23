import Canon.Lemmas.Bordism.AnnulusEnds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Charts of the boundary circles of the annulus by the standard circle of the plane

The standard circle of the plane, of radius `1/4` about `(1, 0)`, parametrises each circle
`{u = e}` of the annulus `S¹ × [0, 1]`: a point goes to its angle seen from the centre, counted
in turns. This file records this chart, its inverse, its smoothness along the circle, its
derivative along the unit tangent of the circle and the sign rule that follows. Nothing here
mentions open-closed cobordisms, so the file can be used with
any definition of them; the lemmas on derivatives are stated for any set that is the standard circle.

* `WindowAnnulus.stdCircle`, `WindowAnnulus.stdCircleTangent`: the circle and its unit tangent.
* `WindowAnnulus.circleAngle`: the angle of a point of the plane seen from `(1, 0)`.
* `WindowAnnulus.circleMap`: the chart of the circle `{u = e}`, on the whole plane.
* `WindowAnnulus.circleInverse`: the point of the standard circle of a given angle.
* `WindowAnnulus.contMDiffWithinAt_of_eq_circleMap`: smoothness of the chart along the circle.
* `WindowAnnulus.mfderivWithin_of_eq_circleMap`: the unit tangent goes to `(2/π, 0)`.
* `WindowAnnulus.circleChart_orientation_iff`: the sign rule for the chart of a circle.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff Real

noncomputable section

namespace WindowAnnulus

/-- The standard circle of the plane: radius `1/4`, centre `(1, 0)`. -/
def stdCircle : Set (EuclideanSpace ℝ (Fin 2)) := {q | (q 0 - 1) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2}

/-- The counterclockwise unit tangent of the standard circle: the position seen from the
centre, turned counterclockwise by a right angle and scaled to length `1`. -/
def stdCircleTangent (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(4 * q 1), 4 * (q 0 - 1)]

/-- Membership in the standard circle. -/
theorem mem_stdCircle (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ stdCircle ↔ (q 0 - 1) ^ 2 + q 1 ^ 2 = (1 / 4) ^ 2 := Iff.rfl

/-- The first coordinate of a point of the standard circle lies between `3/4` and `5/4`. -/
theorem stdCircle_coord_zero {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdCircle) :
    3 / 4 ≤ q 0 ∧ q 0 ≤ 5 / 4 := by
  rw [mem_stdCircle] at hq
  constructor <;> nlinarith [sq_nonneg (q 1)]

/-- The first coordinate of a point of the standard circle rounds to `1`. -/
theorem round_coord_zero {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdCircle) :
    round (q 0) = 1 := by
  have h := stdCircle_coord_zero hq
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith [h.1, h.2]

/-- The position of a point of the plane seen from `(1, 0)`, as a complex number. -/
def circleComplex (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((q 0 - 1 : ℝ) : ℂ) + ((q 1 : ℝ) : ℂ) * Complex.I

/-- The real part of the position seen from the centre. -/
theorem circleComplex_re (q : EuclideanSpace ℝ (Fin 2)) : (circleComplex q).re = q 0 - 1 := by
  simp [circleComplex]

/-- The imaginary part of the position seen from the centre. -/
theorem circleComplex_im (q : EuclideanSpace ℝ (Fin 2)) : (circleComplex q).im = q 1 := by
  simp [circleComplex]

/-- A point of the standard circle is at distance `1/4` from the centre. -/
theorem norm_circleComplex {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ stdCircle) :
    ‖circleComplex q‖ = 1 / 4 := by
  rw [mem_stdCircle] at hq
  have h : ‖circleComplex q‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, circleComplex_re, circleComplex_im, ← hq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h

/-- A point of the standard circle is not the centre. -/
theorem circleComplex_ne_zero {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdCircle) : circleComplex q ≠ 0 := by
  intro h
  have := norm_circleComplex hq
  rw [h, norm_zero] at this
  norm_num at this

/-- The position seen from the centre is a smooth function of the point. -/
theorem contDiff_circleComplex : ContDiff ℝ ∞ circleComplex := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q 0 - 1 :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).sub
      contDiff_const
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (Complex.ofRealCLM.contDiff.comp h0).add
    ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const)

/-- The angle of a point of the plane seen from `(1, 0)`, counted in turns, as a point of
`ℝ / ℤ`. -/
def circleAngle (q : EuclideanSpace ℝ (Fin 2)) : UnitAddCircle :=
  ((Complex.arg (circleComplex q) / (2 * π) : ℝ) : UnitAddCircle)

/-- Two real numbers that agree as angles agree as turns after division by `2π`. -/
theorem coe_div_two_pi_eq {x y : ℝ} (h : (x : Real.Angle) = y) :
    ((x / (2 * π) : ℝ) : UnitAddCircle) = ((y / (2 * π) : ℝ) : UnitAddCircle) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hx : x / (2 * π) = y / (2 * π) + k := by
    field_simp
    linarith
  rw [hx, AddCircle.coe_add]
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  rw [hk0, add_zero]

/-- The angle of `q` relative to the angle of `p`, in turns, as a real number: it is near `0`
for `q` near `p`. -/
def relAngle (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (circleComplex q * (starRingEnd ℂ) (circleComplex p)) / (2 * π)

/-- The angle of `q` is the angle of `p` plus the relative angle. -/
theorem circleAngle_eq_add {p q : EuclideanSpace ℝ (Fin 2)} (hp : circleComplex p ≠ 0)
    (hq : circleComplex q ≠ 0) :
    circleAngle q = circleAngle p + ((relAngle p q : ℝ) : UnitAddCircle) := by
  have hc : (starRingEnd ℂ) (circleComplex p) ≠ 0 := (map_ne_zero _).2 hp
  have h : ((Complex.arg (circleComplex q) : ℝ) : Real.Angle) =
      ((Complex.arg (circleComplex p) +
        Complex.arg (circleComplex q * (starRingEnd ℂ) (circleComplex p)) : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle hq hc, Complex.arg_conj_coe_angle]
    abel
  unfold circleAngle relAngle
  rw [coe_div_two_pi_eq h, ← AddCircle.coe_add, add_div]

/-- The relative angle of a point to itself is zero. -/
theorem relAngle_self (p : EuclideanSpace ℝ (Fin 2)) : relAngle p p = 0 := by
  unfold relAngle
  rw [Complex.mul_conj, Complex.arg_ofReal_of_nonneg (Complex.normSq_nonneg _), zero_div]

/-- For `q` near a point `p` other than the centre, the product that defines the relative
angle avoids the negative real axis. -/
theorem eventually_mem_slitPlane {p : EuclideanSpace ℝ (Fin 2)} (hp : circleComplex p ≠ 0) :
    ∀ᶠ q in 𝓝 p, circleComplex q * (starRingEnd ℂ) (circleComplex p) ∈ Complex.slitPlane := by
  have hc : ContinuousAt (fun q => circleComplex q * (starRingEnd ℂ) (circleComplex p)) p :=
    (contDiff_circleComplex.continuous.mul continuous_const).continuousAt
  refine hc.eventually_mem (Complex.isOpen_slitPlane.mem_nhds ?_)
  rw [Complex.mul_conj, Complex.mem_slitPlane_iff]
  exact Or.inl (by simpa using Complex.normSq_pos.2 hp)

/-- The relative angle is a smooth function near a point other than the centre. -/
theorem contDiffAt_relAngle {p : EuclideanSpace ℝ (Fin 2)} (hp : circleComplex p ≠ 0) :
    ContDiffAt ℝ ∞ (relAngle p) p := by
  have hs : circleComplex p * (starRingEnd ℂ) (circleComplex p) ∈ Complex.slitPlane :=
    (eventually_mem_slitPlane hp).self_of_nhds
  have hlog : ContDiffAt ℝ ∞ Complex.log
      (circleComplex p * (starRingEnd ℂ) (circleComplex p)) :=
    (Complex.contDiffAt_log hs).restrict_scalars ℝ
  have hin : ContDiffAt ℝ ∞
      (fun q => circleComplex q * (starRingEnd ℂ) (circleComplex p)) p :=
    (contDiff_circleComplex.mul contDiff_const).contDiffAt
  have hcomp : ContDiffAt ℝ ∞
      (Complex.log ∘ fun q => circleComplex q * (starRingEnd ℂ) (circleComplex p)) p :=
    ContDiffAt.comp p hlog hin
  have him : ContDiffAt ℝ ∞ (fun q =>
      Complex.imCLM (Complex.log (circleComplex q * (starRingEnd ℂ) (circleComplex p)))) p :=
    ContDiffAt.comp p Complex.imCLM.contDiff.contDiffAt hcomp
  have he : relAngle p = fun q => Complex.imCLM
      (Complex.log (circleComplex q * (starRingEnd ℂ) (circleComplex p))) / (2 * π) := by
    funext q
    simp [relAngle, Complex.log_im]
  rw [he]
  exact him.div_const _

/-! ### The chart of a boundary circle -/

/-- The chart of the circle `{u = e}` of the annulus, on the whole plane: a point goes to its
angle seen from `(1, 0)`. -/
def circleMap (e : unitInterval) (q : EuclideanSpace ℝ (Fin 2)) : Ann := pt (circleAngle q) e

/-- Near a point `p` other than the centre, the angle read in the window `[a, a + 1)` is the
angle of `p` plus the relative angle, provided the angle of `p` is not the class of `a`. -/
theorem eventually_angle_circleAngle {p : EuclideanSpace ℝ (Fin 2)} (hp : circleComplex p ≠ 0)
    {a : ℝ} (ha : circleAngle p ≠ (a : UnitAddCircle)) :
    ∀ᶠ q in 𝓝 p, angle a (circleAngle q) = angle a (circleAngle p) + relAngle p q := by
  have hθ : angle a (circleAngle p) ∈ Ioo a (a + 1) := angle_mem_Ioo ha
  have hc : ContinuousAt (fun q => angle a (circleAngle p) + relAngle p q) p :=
    continuousAt_const.add (contDiffAt_relAngle hp).continuousAt
  have h1 : ∀ᶠ q in 𝓝 p, angle a (circleAngle p) + relAngle p q ∈ Ioo a (a + 1) := by
    refine hc.eventually_mem (Ioo_mem_nhds ?_ ?_)
    · rw [relAngle_self, add_zero]
      exact hθ.1
    · rw [relAngle_self, add_zero]
      exact hθ.2
  filter_upwards [h1, eventually_mem_slitPlane hp] with q hq hs
  have hq0 : circleComplex q ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    exact Complex.slitPlane_ne_zero hs rfl
  have h2 : circleAngle q = ((angle a (circleAngle p) + relAngle p q : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_angle]
    exact circleAngle_eq_add hp hq0
  rw [h2]
  exact angle_coe ⟨hq.1.le, hq.2⟩

/-- In the chart of the annulus at the image of `p`, the chart of a circle reads, near a point
`p` other than the centre, `q ↦ (angle of p + relative angle of q, constant)`. -/
theorem extChartAt_circleMap_eventuallyEq (e : unitInterval) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : circleComplex p ≠ 0) :
    (fun q => extChartAt (modelWithCornersEuclideanQuadrant 2) (circleMap e p) (circleMap e q))
      =ᶠ[𝓝 p] fun q => (WithLp.toLp 2
        ![angle (base (circleAngle p)) (circleAngle p) + relAngle p q, chartCoord e e] :
          EuclideanSpace ℝ (Fin 2)) := by
  filter_upwards [eventually_angle_circleAngle hp (ne_coe_base (circleAngle p))] with q hq
  show (chartAt (EuclideanQuadrant 2) (circleMap e p)).extend
    (modelWithCornersEuclideanQuadrant 2) (circleMap e q) = _
  rw [extend_chartAt_apply]
  show (WithLp.toLp 2 ![angle (base (circleAngle p)) (circleAngle q), chartCoord e e] :
    EuclideanSpace ℝ (Fin 2)) = _
  rw [hq]

/-- The local form of the chart of a circle is smooth. -/
theorem contDiffAt_circleLocal {p : EuclideanSpace ℝ (Fin 2)} (hp : circleComplex p ≠ 0)
    (t k : ℝ) :
    ContDiffAt ℝ ∞ (fun q => (WithLp.toLp 2 ![t + relAngle p q, k] :
      EuclideanSpace ℝ (Fin 2))) p := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact contDiffAt_const.add (contDiffAt_relAngle hp)
  · exact contDiffAt_const

/-- The chart of a circle is continuous at every point other than the centre. -/
theorem continuousAt_circleMap (e : unitInterval) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : circleComplex p ≠ 0) : ContinuousAt (circleMap e) p := by
  have hev : (fun q => pt ((angle (base (circleAngle p)) (circleAngle p) + relAngle p q : ℝ) :
      UnitAddCircle) e) =ᶠ[𝓝 p] circleMap e := by
    filter_upwards [eventually_angle_circleAngle hp (ne_coe_base (circleAngle p))] with q hq
    show pt _ e = pt (circleAngle q) e
    rw [← hq, coe_angle]
  have hc : ContinuousAt (fun q => angle (base (circleAngle p)) (circleAngle p) +
      relAngle p q) p :=
    continuousAt_const.add (contDiffAt_relAngle hp).continuousAt
  have hcoe : ContinuousAt (fun q => ((angle (base (circleAngle p)) (circleAngle p) +
      relAngle p q : ℝ) : UnitAddCircle)) p :=
    (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.comp hc
  exact (hcoe.prodMk continuousAt_const : ContinuousAt (fun q => pt ((angle
    (base (circleAngle p)) (circleAngle p) + relAngle p q : ℝ) : UnitAddCircle) e) p).congr hev

/-- The chart of a circle is smooth at every point other than the centre. -/
theorem contMDiffAt_circleMap (e : unitInterval) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : circleComplex p ≠ 0) :
    ContMDiffAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ (circleMap e) p := by
  rw [contMDiffAt_iff_target]
  refine ⟨continuousAt_circleMap e hp, ?_⟩
  exact (contDiffAt_circleLocal hp _ _).contMDiffAt.congr_of_eventuallyEq
    (extChartAt_circleMap_eventuallyEq e hp)

/-- A map that agrees with the chart of a circle on a set is smooth within that set at every
point of the set other than the centre. -/
theorem contMDiffWithinAt_of_eq_circleMap (e : unitInterval)
    {J : Set (EuclideanSpace ℝ (Fin 2))} {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ J, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hpJ : p ∈ J)
    (hp : circleComplex p ≠ 0) :
    ContMDiffWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) ∞ F J p :=
  (contMDiffAt_circleMap e hp).contMDiffWithinAt.congr hF (hF p hpJ)

/-! ### The derivative along the circle -/

/-- The circle about `(1, 0)` through `p`, run counterclockwise from `p` at unit angular
speed. -/
def circleCurve (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 0] + (Real.cos s • (!₂[p 0 - 1, p 1] : EuclideanSpace ℝ (Fin 2)) +
    Real.sin s • (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)))

/-- The circle through `p` starts at `p`. -/
theorem circleCurve_zero (p : EuclideanSpace ℝ (Fin 2)) : circleCurve p 0 = p := by
  ext i
  fin_cases i <;> simp [circleCurve]

/-- The circle through a point of the standard circle stays on the standard circle. -/
theorem circleCurve_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdCircle)
    (s : ℝ) : circleCurve p s ∈ stdCircle := by
  rw [mem_stdCircle] at hp ⊢
  simp only [circleCurve, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  linear_combination hp + ((p 0 - 1) ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq s

/-- The velocity of the circle through `p` at its start is the position of `p` seen from the
centre, turned counterclockwise by a right angle. -/
theorem hasDerivAt_circleCurve (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (circleCurve p) (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)) 0 := by
  have h := (((Real.hasDerivAt_cos 0).smul_const
      (!₂[p 0 - 1, p 1] : EuclideanSpace ℝ (Fin 2))).add
    ((Real.hasDerivAt_sin 0).smul_const
      (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)))).const_add
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
  have h' : HasDerivAt (circleCurve p)
      (-Real.sin 0 • (!₂[p 0 - 1, p 1] : EuclideanSpace ℝ (Fin 2)) +
        Real.cos 0 • (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2))) 0 := h
  simpa using h'

/-- Along the circle through `p`, the product that defines the relative angle is a positive
multiple of `cos s + i sin s`. -/
theorem circleComplex_circleCurve_mul (p : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    circleComplex (circleCurve p s) * (starRingEnd ℂ) (circleComplex p) =
      ((Complex.normSq (circleComplex p) : ℝ) : ℂ) *
        (Complex.cos (s : ℂ) + Complex.sin (s : ℂ) * Complex.I) := by
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp [circleComplex, circleCurve, Complex.normSq_apply]
    ring
  · simp [circleComplex, circleCurve, Complex.normSq_apply]
    ring

/-- Along the circle through a point `p` of the standard circle, the relative angle is the
parameter, counted in turns. -/
theorem relAngle_circleCurve {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ stdCircle)
    {s : ℝ} (hs : s ∈ Ioo (-π) π) : relAngle p (circleCurve p s) = s / (2 * π) := by
  unfold relAngle
  rw [circleComplex_circleCurve_mul, Complex.arg_mul_cos_add_sin_mul_I
    (Complex.normSq_pos.2 (circleComplex_ne_zero hp)) ⟨hs.1, hs.2.le⟩]

/-- The position of a point of the standard circle seen from the centre, turned
counterclockwise by a right angle, is tangent to the standard circle. -/
theorem mem_tangentConeAt_stdCircle {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ stdCircle) :
    (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)) ∈
      tangentConeAt ℝ stdCircle p := by
  have hγ := hasDerivAt_circleCurve p
  refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun s => s⁻¹)
    (fun s => circleCurve p s - p) ?_ ?_ ?_
  · have h : Tendsto (fun s => circleCurve p s - p) (𝓝 0) (𝓝 (circleCurve p 0 - p)) :=
      (hγ.continuousAt.sub continuousAt_const).tendsto
    rw [circleCurve_zero, sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · exact Eventually.of_forall fun s => by simpa using circleCurve_mem hp s
  · have h := hγ.tendsto_slope_zero
    simpa [circleCurve_zero] using h

/-- Two derivatives of a map of the plane within a set agree on the tangent cone of the set. -/
theorem eqOn_tangentConeAt_of_hasFDerivWithinAt
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {f' g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    (h1 : HasFDerivWithinAt f f' s x) (h2 : HasFDerivWithinAt f g' s x) :
    EqOn f' g' (tangentConeAt ℝ s x) :=
  h1.unique_on h2

/-- The derivative of the chart of a circle along the standard circle: the unit tangent of the
standard circle goes to `(2/π, 0)` in the chart of the annulus at the image point, whatever
the map is off the circle. -/
theorem mfderivWithin_of_eq_circleMap (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
      (stdCircleTangent p) = (!₂[2 / π, 0] : EuclideanSpace ℝ (Fin 2)) := by
  subst hB
  have hp0 := circleComplex_ne_zero hp
  have hmd : MDifferentiableWithinAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
      stdCircle p :=
    (contMDiffWithinAt_of_eq_circleMap e hF hp hp0).mdifferentiableWithinAt (by simp)
  have hD := hmd.hasMFDerivWithinAt.2
  have hset : (extChartAt (𝓡 2) p).symm ⁻¹' stdCircle ∩ range (𝓡 2) =
      stdCircle := by
    simp [chartAt_self_eq]
  rw [hset] at hD
  set t₀ := angle (base (circleAngle p)) (circleAngle p) with ht₀
  set E : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q => WithLp.toLp 2 ![t₀ + relAngle p q, chartCoord e e] with hE
  have hL : HasFDerivAt E (fderiv ℝ E p) p :=
    ((contDiffAt_circleLocal hp0 t₀ (chartCoord e e)).differentiableAt (by simp)).hasFDerivAt
  have hWE : writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F
      =ᶠ[𝓝[stdCircle] p] E := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_circleMap_eventuallyEq e hp0),
      self_mem_nhdsWithin] with q hq hqB
    show (chartAt (EuclideanQuadrant 2) (F p)).extend (modelWithCornersEuclideanQuadrant 2)
      (F q) = _
    rw [hF q hqB, hF p hp]
    exact hq
  have hA : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F) (fderiv ℝ E p)
      stdCircle p :=
    hL.hasFDerivWithinAt.congr_of_eventuallyEq hWE (hWE.self_of_nhdsWithin hp)
  have hD' : HasFDerivWithinAt
      (writtenInExtChartAt (𝓡 2) (modelWithCornersEuclideanQuadrant 2) p F)
      (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F stdCircle p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) stdCircle p := hD
  have hU := eqOn_tangentConeAt_of_hasFDerivWithinAt hD' hA
  have hγ := hasDerivAt_circleCurve p
  have hLv : fderiv ℝ E p (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2)) := by
    have hL' : HasFDerivAt E (fderiv ℝ E p) (circleCurve p 0) := by
      rw [circleCurve_zero]
      exact hL
    have h1 : HasDerivAt (E ∘ circleCurve p)
        (fderiv ℝ E p (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2))) 0 :=
      hL'.comp_hasDerivAt 0 hγ
    have h2 : HasDerivAt (fun s : ℝ => (!₂[t₀, chartCoord e e] : EuclideanSpace ℝ (Fin 2)) +
        s • (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2)))
        ((1 : ℝ) • (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const
        (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2))).const_add
          (!₂[t₀, chartCoord e e] : EuclideanSpace ℝ (Fin 2))
    have hev : (E ∘ circleCurve p) =ᶠ[𝓝 0] fun s : ℝ =>
        (!₂[t₀, chartCoord e e] : EuclideanSpace ℝ (Fin 2)) +
          s • (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2)) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos] with s hs
      show (WithLp.toLp 2 ![t₀ + relAngle p (circleCurve p s), chartCoord e e] :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [relAngle_circleCurve hp hs]
      ext i
      fin_cases i
      · simp
        ring
      · simp
    have h3 := h2.congr_of_eventuallyEq hev
    rw [one_smul] at h3
    exact h1.unique h3
  have hτ : stdCircleTangent p =
      (4 : ℝ) • (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)) := by
    unfold stdCircleTangent
    ext i
    fin_cases i <;> simp
  have e1 := (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
    stdCircle p).map_smul (4 : ℝ)
      (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2))
  have e2 : (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F
      stdCircle p : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (!₂[-(p 1), p 0 - 1] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2)) :=
    (hU (mem_tangentConeAt_stdCircle hp)).trans hLv
  have e3 : (4 : ℝ) • (!₂[1 / (2 * π), 0] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[2 / π, 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
  rw [hτ]
  exact e1.trans ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (4 : ℝ) • w) e2).trans e3)

/-! ### The inverse of the chart -/

/-- Two readings of an angle in windows of length `1` differ by an integer. -/
theorem exists_angle_eq_add_int (a b : ℝ) (z : UnitAddCircle) :
    ∃ n : ℤ, angle a z = angle b z + n := by
  have h : ((angle a z - angle b z : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_angle, coe_angle, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  refine ⟨n, ?_⟩
  have hn' : (n : ℝ) = angle a z - angle b z := by simpa using hn
  linarith

/-- The reading of the class of a real number in a window of length `1` differs from it by an
integer. -/
theorem exists_angle_coe_eq_add_int (a t : ℝ) :
    ∃ n : ℤ, angle a (t : UnitAddCircle) = t + n := by
  have h : ((angle a (t : UnitAddCircle) - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_angle, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
  refine ⟨n, ?_⟩
  have hn' : (n : ℝ) = angle a (t : UnitAddCircle) - t := by simpa using hn
  linarith

/-- The cosine of an angle counted in turns does not depend on the window it is read in. -/
theorem cos_two_pi_angle (a b : ℝ) (z : UnitAddCircle) :
    Real.cos (2 * π * angle a z) = Real.cos (2 * π * angle b z) := by
  obtain ⟨n, hn⟩ := exists_angle_eq_add_int a b z
  rw [hn, mul_add, mul_comm (2 * π) (n : ℝ), Real.cos_add_int_mul_two_pi]

/-- The sine of an angle counted in turns does not depend on the window it is read in. -/
theorem sin_two_pi_angle (a b : ℝ) (z : UnitAddCircle) :
    Real.sin (2 * π * angle a z) = Real.sin (2 * π * angle b z) := by
  obtain ⟨n, hn⟩ := exists_angle_eq_add_int a b z
  rw [hn, mul_add, mul_comm (2 * π) (n : ℝ), Real.sin_add_int_mul_two_pi]

/-- The point of the standard circle whose angle seen from the centre is the angle coordinate
of `x`: `(1 + cos (2π z) / 4, sin (2π z) / 4)` for `x = (z, u)`. -/
def circleInverse (x : Ann) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 + Real.cos (2 * π * angle 0 (ac x)) / 4, Real.sin (2 * π * angle 0 (ac x)) / 4]

/-- The point of the angle `t` turns: `(1 + cos (2π t) / 4, sin (2π t) / 4)`. -/
theorem circleInverse_coe (t : ℝ) (u : unitInterval) :
    circleInverse (pt (t : UnitAddCircle) u) =
      !₂[1 + Real.cos (2 * π * t) / 4, Real.sin (2 * π * t) / 4] := by
  obtain ⟨n, hn⟩ := exists_angle_coe_eq_add_int 0 t
  show (!₂[1 + Real.cos (2 * π * angle 0 (t : UnitAddCircle)) / 4,
    Real.sin (2 * π * angle 0 (t : UnitAddCircle)) / 4] : EuclideanSpace ℝ (Fin 2)) = _
  rw [hn, mul_add, mul_comm (2 * π) (n : ℝ), Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-- The point of a given angle lies on the standard circle. -/
theorem circleInverse_mem (x : Ann) : circleInverse x ∈ stdCircle := by
  rw [mem_stdCircle]
  simp only [circleInverse]
  simp
  linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * π * angle 0 (ac x))

/-- The angle of the point of a given angle is that angle. -/
theorem circleAngle_circleInverse (x : Ann) : circleAngle (circleInverse x) = ac x := by
  have hw : circleComplex (circleInverse x) = ((1 / 4 : ℝ) : ℂ) *
      (Complex.cos ((2 * π * angle 0 (ac x) : ℝ) : ℂ) +
        Complex.sin ((2 * π * angle 0 (ac x) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [circleComplex, circleInverse]
      ring
    · simp [circleComplex, circleInverse]
      ring
  have hsub := Complex.arg_mul_cos_add_sin_mul_I_sub (r := 1 / 4) (by norm_num)
    (2 * π * angle 0 (ac x))
  rw [← hw] at hsub
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (circleComplex (circleInverse x)) -
      2 * π * angle 0 (ac x) = 2 * π * k := ⟨_, hsub⟩
  have harg : Complex.arg (circleComplex (circleInverse x)) / (2 * π) =
      angle 0 (ac x) + k := by
    rw [div_eq_iff hpi]
    linarith
  unfold circleAngle
  rw [harg, AddCircle.coe_add, coe_angle]
  have hk0 : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  rw [hk0, add_zero]

/-- The chart of the circle `{u = e}` sends the point of the angle of `x` to `(z, e)`. -/
theorem circleMap_circleInverse (e : unitInterval) (x : Ann) :
    circleMap e (circleInverse x) = pt (ac x) e := by
  show pt (circleAngle (circleInverse x)) e = pt (ac x) e
  rw [circleAngle_circleInverse]

/-- The point of the angle of the image of a point `q` of the standard circle is `q`. -/
theorem circleInverse_circleMap (e : unitInterval) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ stdCircle) : circleInverse (circleMap e q) = q := by
  have hq0 := circleComplex_ne_zero hq
  have hnorm := norm_circleComplex hq
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨n, hn⟩ := exists_angle_coe_eq_add_int 0 (Complex.arg (circleComplex q) / (2 * π))
  have hang : 2 * π * angle 0 (ac (circleMap e q)) =
      Complex.arg (circleComplex q) + n * (2 * π) := by
    show 2 * π * angle 0 (((Complex.arg (circleComplex q) / (2 * π) : ℝ) : UnitAddCircle)) = _
    rw [hn]
    field_simp
  have hcos : Real.cos (2 * π * angle 0 (ac (circleMap e q))) = 4 * (q 0 - 1) := by
    rw [hang, Real.cos_add_int_mul_two_pi, Complex.cos_arg hq0, hnorm, circleComplex_re]
    ring
  have hsin : Real.sin (2 * π * angle 0 (ac (circleMap e q))) = 4 * q 1 := by
    rw [hang, Real.sin_add_int_mul_two_pi, Complex.sin_arg, hnorm, circleComplex_im]
    ring
  unfold circleInverse
  rw [hcos, hsin]
  ext i
  fin_cases i
  · simp
  · simp

/-- The inverse of the charts of the circles is a smooth map of the annulus to the plane. -/
theorem contMDiff_circleInverse :
    ContMDiff (modelWithCornersEuclideanQuadrant 2) (𝓡 2) ∞ circleInverse := by
  intro x₀
  have hA : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[1 + Real.cos (2 * π * w 0) / 4, Real.sin (2 * π * w 0) / 4] :
        EuclideanSpace ℝ (Fin 2)) := by
    have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => 2 * π * w 0 :=
      contDiff_const.mul
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add ((Real.contDiff_cos.comp h0).div_const _)
    · exact (Real.contDiff_sin.comp h0).div_const _
  have he : circleInverse = (fun w : EuclideanSpace ℝ (Fin 2) =>
      (!₂[1 + Real.cos (2 * π * w 0) / 4, Real.sin (2 * π * w 0) / 4] :
        EuclideanSpace ℝ (Fin 2))) ∘
        extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ := by
    funext x
    have h0 : (extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ x) 0 =
        angle (base (ac x₀)) (ac x) := by
      show ((chartAt (EuclideanQuadrant 2) x₀).extend (modelWithCornersEuclideanQuadrant 2) x)
        0 = _
      rw [extend_chartAt_apply]
      rfl
    show circleInverse x = (!₂[1 + Real.cos (2 * π *
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ x) 0) / 4, Real.sin (2 * π *
      (extChartAt (modelWithCornersEuclideanQuadrant 2) x₀ x) 0) / 4] :
        EuclideanSpace ℝ (Fin 2))
    rw [h0, cos_two_pi_angle (base (ac x₀)) 0, sin_two_pi_angle (base (ac x₀)) 0]
    rfl
  rw [he]
  exact hA.contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt

/-! ### The two halves of the annulus and their seam -/

/-- The two halves of the annulus cover it. -/
theorem range_lowerHalf_union_range_upperHalf : range lowerHalf ∪ range upperHalf = univ := by
  rw [range_lowerHalf, range_upperHalf]
  ext p
  simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

/-- The lower half keeps the circle `{u = 0}`. -/
theorem image_lowerHalf_circ_zero : lowerHalf '' circ 0 = circ 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Subtype.ext ?_
    show (rc x : ℝ) / 2 = ((0 : unitInterval) : ℝ)
    rw [show rc x = 0 from hx]
    simp
  · intro hy
    refine ⟨y, hy, ext_coord rfl ?_⟩
    show (rc y : ℝ) / 2 = rc y
    rw [show rc y = 0 from hy]
    simp

/-- The upper half keeps the circle `{u = 1}`. -/
theorem image_upperHalf_circ_one : upperHalf '' circ 1 = circ 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine Subtype.ext ?_
    show (1 + (rc x : ℝ)) / 2 = ((1 : unitInterval) : ℝ)
    rw [show rc x = 1 from hx]
    norm_num
  · intro hy
    refine ⟨y, hy, ext_coord rfl ?_⟩
    show (1 + (rc y : ℝ)) / 2 = rc y
    rw [show rc y = 1 from hy]
    norm_num

/-! ### The sign rule for the charts of the circles -/

/-- A point of a boundary circle of the annulus has corner index `1`. -/
theorem cornerIndex_circleMap {e : unitInterval} (he : e = 0 ∨ e = 1)
    (q : EuclideanSpace ℝ (Fin 2)) : cornerIndex (m := 2) (circleMap e q) = 1 := by
  rw [cornerIndex_eq, if_pos (show rc (circleMap e q) = 0 ∨ rc (circleMap e q) = 1 from he)]

/-- The derivative of the chart of a circle along a multiple of the unit tangent of the
standard circle. The set `B` is the standard circle. -/
theorem mfderivWithin_smul_of_eq_circleMap (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B) (ε : ℝ) :
    mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
      (ε • stdCircleTangent p) = (!₂[ε * (2 / π), 0] : EuclideanSpace ℝ (Fin 2)) := by
  have e1 := (mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p).map_smul ε
    (stdCircleTangent p)
  have e2 := mfderivWithin_of_eq_circleMap e hB hF hp
  have e3 : ε • (!₂[2 / π, 0] : EuclideanSpace ℝ (Fin 2)) =
      (!₂[ε * (2 / π), 0] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i <;> simp
  exact e1.trans ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => ε • w) e2).trans e3)

/-- The sign rule for the chart of the circle `{u = e}`: a basis of the tangent plane at the
image of `p`, read in the chart of the annulus there, whose first vector is the image of `ε`
times the unit tangent of the standard circle, is positive exactly when `ε` times the radial
coordinate of its second vector has the sign of the radial chart at `e`. -/
theorem circleChart_orientation_iff (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B) (ε : ℝ)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : b 0 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
      (ε • stdCircleTangent p)) :
    b.orientation = orientation.toFun (circleMap e p) ↔
      0 < ((chartSign e : ℝˣ) : ℝ) * (ε * b 1 1) := by
  have hD := mfderivWithin_smul_of_eq_circleMap e hB hF hp ε
  rw [orientation_eq_iff (circleMap e p) b (ε * (2 / π)) (hb.trans hD)]
  show 0 < ((chartSign e : ℝˣ) : ℝ) * (ε * (2 / π) * b 1 1) ↔ _
  have hpi : (0 : ℝ) < 2 / π := by positivity
  have h : ((chartSign e : ℝˣ) : ℝ) * (ε * (2 / π) * b 1 1) =
      2 / π * (((chartSign e : ℝˣ) : ℝ) * (ε * b 1 1)) := by ring
  rw [h]
  exact mul_pos_iff_of_pos_left hpi

/-- The sign rule for a basis whose second vector is the image of `ε` times the unit tangent
of the standard circle: it is positive exactly when `ε` times the radial coordinate of its
first vector has the sign opposite to that of the radial chart at `e`. -/
theorem circleChart_orientation_iff_of_second (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B) (ε : ℝ)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hb : b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
      (ε • stdCircleTangent p)) :
    b.orientation = orientation.toFun (circleMap e p) ↔
      ((chartSign e : ℝˣ) : ℝ) * (ε * b 0 1) < 0 := by
  have hD := mfderivWithin_smul_of_eq_circleMap e hB hF hp ε
  rw [orientation_eq_iff_of_second (circleMap e p) b (ε * (2 / π)) (hb.trans hD)]
  show ((chartSign e : ℝˣ) : ℝ) * (ε * (2 / π) * b 0 1) < 0 ↔ _
  have hpi : (0 : ℝ) < 2 / π := by positivity
  have h : ((chartSign e : ℝˣ) : ℝ) * (ε * (2 / π) * b 0 1) =
      2 / π * (((chartSign e : ℝˣ) : ℝ) * (ε * b 0 1)) := by ring
  rw [h]
  constructor
  · intro h'
    by_contra hn
    exact absurd h' (not_lt.2 (mul_nonneg hpi.le (not_lt.1 hn)))
  · intro h'
    exact mul_neg_of_pos_of_neg hpi h'

/-- There is a basis of the plane whose first vector is the image of `ε` times the unit
tangent of the standard circle under the chart of a circle and whose second vector is
`(0, c)`. -/
theorem exists_basis_circleChart (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B)
    {ε c : ℝ} (hε : ε ≠ 0) (hc : c ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
        (ε • stdCircleTangent p) ∧ b 1 = !₂[0, c] := by
  have hpi : (2 / π : ℝ) ≠ 0 := by positivity
  obtain ⟨b, hb0, hb1⟩ := exists_basis_along_across (mul_ne_zero hε hpi) hc
  exact ⟨b, hb0.trans (mfderivWithin_smul_of_eq_circleMap e hB hF hp ε).symm, hb1⟩

/-- There is a basis of the plane whose first vector is `(0, c)` and whose second vector is
the image of `ε` times the unit tangent of the standard circle under the chart of a circle. -/
theorem exists_basis_circleChart_of_second (e : unitInterval)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : B = stdCircle)
    {F : EuclideanSpace ℝ (Fin 2) → Ann}
    (hF : ∀ q ∈ B, F q = circleMap e q) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B)
    {ε c : ℝ} (hε : ε ≠ 0) (hc : c ≠ 0) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = !₂[0, c] ∧ b 1 = mfderivWithin (𝓡 2) (modelWithCornersEuclideanQuadrant 2) F B p
        (ε • stdCircleTangent p) := by
  have hpi : (2 / π : ℝ) ≠ 0 := by positivity
  obtain ⟨b, hb0, hb1⟩ := exists_basis_across_along (mul_ne_zero hε hpi) hc
  exact ⟨b, hb0, hb1.trans (mfderivWithin_smul_of_eq_circleMap e hB hF hp ε).symm⟩

end WindowAnnulus
