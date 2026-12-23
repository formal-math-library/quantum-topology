import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.Axis
import Canon.Lemmas.CobordismLow.Rotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples of framed 1-bordisms

A curve in the time and the position with a smooth left inverse, together with a path of bases of
the plane, gives a height-invariant framed surface. This gives the two examples below.

## Main definitions

* `CobordismLow.Models.curveSurface`: the product of the line with a curve, framed.
* `CobordismLow.Models.twist n`: the strand at the positively framed point with a framing that
  makes `n` full turns.
* `CobordismLow.Models.elbow`: a positive and a negative point joined by an arc.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.Models

/-- A smooth curve in the time and the position with a smooth left inverse. -/
structure RetractedCurve where
  /-- The parametrisation. -/
  param : ℝ → ℝ × Ambient
  /-- The left inverse. -/
  coord : ℝ × Ambient → ℝ
  contDiff_param : ContDiff ℝ ∞ param
  contDiff_coord : ContDiff ℝ ∞ coord
  coord_param : ∀ r, coord (param r) = r

namespace RetractedCurve

variable (C : RetractedCurve)

/-- The velocity of a retracted curve does not vanish. -/
theorem deriv_ne_zero (r : ℝ) : deriv C.param r ≠ 0 := fun h ↦ by
  have h₁ := ((C.contDiff_coord.differentiable (by simp)) (C.param r)).hasFDerivAt.comp_hasDerivAt r
    ((C.contDiff_param.differentiable (by simp)) r).hasDerivAt
  have h₂ : HasDerivAt (C.coord ∘ C.param) 1 r := by
    have : C.coord ∘ C.param = id := funext C.coord_param
    rw [this]
    exact hasDerivAt_id r
  simpa [h] using h₁.unique h₂

/-- The product of the line of heights with the curve. -/
def product : Set SurfaceSpace := {q | C.param (C.coord q.2) = q.2}

/-- The vector with coordinates `v` in the basis made of the height and the velocity. -/
def velocityMap (r : ℝ) : ℝ × ℝ →ₗ[ℝ] SurfaceSpace :=
  (LinearMap.fst ℝ ℝ ℝ).prod ((LinearMap.snd ℝ ℝ ℝ).smulRight (deriv C.param r))

/-- The velocity map keeps the first coordinate and sends the second to that
multiple of the velocity. -/
@[simp]
theorem velocityMap_apply (r : ℝ) (v : ℝ × ℝ) :
    C.velocityMap r v = (v.1, v.2 • deriv C.param r) :=
  rfl

/-- The height and the velocity are independent. -/
theorem ker_velocityMap (r : ℝ) : LinearMap.ker (C.velocityMap r) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
  simp only [velocityMap_apply, Prod.mk_eq_zero, smul_eq_zero, C.deriv_ne_zero r, or_false] at hv
  exact Prod.ext hv.1 hv.2

/-- The height and the velocity span tangent vectors of the product. -/
theorem velocityMap_mem_span {q : SurfaceSpace} (hq : q ∈ C.product) (v : ℝ × ℝ) :
    C.velocityMap (C.coord q.2) v ∈ Submodule.span ℝ (tangentConeAt ℝ C.product q) := by
  set F : ℝ × ℝ → SurfaceSpace := fun x ↦ (x.1, C.param x.2)
  have hd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv C.param (C.coord q.2))).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) (q.1, C.coord q.2) := by
    refine hasFDerivAt_fst.prodMk ?_
    exact ((C.contDiff_param.differentiable (by simp)) _).hasDerivAt.hasFDerivAt.comp
      (q.1, C.coord q.2) hasFDerivAt_snd
  have h := hd.hasFDerivWithinAt.mapsTo_tangent_cone (s := univ)
    (show v ∈ tangentConeAt ℝ univ (q.1, C.coord q.2) by simp)
  have hFq : F (q.1, C.coord q.2) = q := Prod.ext rfl hq
  rw [hFq] at h
  refine Submodule.subset_span (tangentConeAt_mono ?_ (by simpa using h))
  rintro _ ⟨x, -, rfl⟩
  exact congrArg C.param (C.coord_param x.2)

end RetractedCurve

open Classical in
/-- The product of the line of heights with a retracted curve, framed at the parameter `r` by the
basis with coordinates `A r` in the height and the velocity. -/
def curveSurface (C : RetractedCurve) (A : ℝ → Fin 2 → ℝ × ℝ) (hA : ContDiff ℝ ∞ A)
    (hLI : ∀ r, LinearIndependent ℝ (A r)) : FramedSurface where
  carrier := C.product
  frame q := if q ∈ C.product then fun i ↦ C.velocityMap (C.coord q.2) (A (C.coord q.2) i) else 0
  isSubmanifold _ _ := ⟨{
    domain := univ
    source := univ
    param := fun v ↦ (v 0, C.param (v 1))
    coord := fun q ↦ ![q.1, C.coord q.2]
    isOpen_domain := isOpen_univ
    isOpen_source := isOpen_univ
    contDiffOn_param := ((contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk
      (C.contDiff_param.comp (contDiff_apply ℝ ℝ (1 : Fin 2)))).contDiffOn
    contDiffOn_coord := (contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact contDiff_fst
      · exact C.contDiff_coord.comp contDiff_snd).contDiffOn
    param_mem := fun v _ ↦ ⟨congrArg C.param (C.coord_param (v 1)), trivial⟩
    coord_mem := fun _ _ ↦ trivial
    coord_param := fun v _ ↦ by
      ext i
      fin_cases i
      · rfl
      · exact C.coord_param (v 1)
    param_coord := fun q hq ↦ Prod.ext rfl hq.1 }, trivial⟩
  contDiffOn_frame := by
    have hr : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ C.coord q.2 :=
      C.contDiff_coord.comp contDiff_snd
    have h₁ : ∀ i, ContDiff ℝ ∞ fun q : SurfaceSpace ↦ A (C.coord q.2) i := fun i ↦
      (contDiff_pi.1 hA i).comp hr
    have h₂ : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ fun i ↦
        ((A (C.coord q.2) i).1, (A (C.coord q.2) i).2 • deriv C.param (C.coord q.2)) :=
      contDiff_pi.2 fun i ↦ (h₁ i).fst.prodMk <|
        (h₁ i).snd.smul (((contDiff_infty_iff_deriv.1 C.contDiff_param).2).comp hr)
    exact h₂.contDiffOn.congr fun q hq ↦ by simp [hq]
  isTangentFrame q hq := by
    rw [if_pos hq]
    exact ⟨hq, (hLI _).map' _ (C.ker_velocityMap _), fun i ↦ C.velocityMap_mem_span hq _⟩
  frame_eq_zero q hq := if_neg hq

/-- The framing of a curve surface at one of its points. -/
theorem curveSurface_frame {C : RetractedCurve} {A : ℝ → Fin 2 → ℝ × ℝ} {hA : ContDiff ℝ ∞ A}
    {hLI : ∀ r, LinearIndependent ℝ (A r)} {q : SurfaceSpace} (hq : q ∈ C.product) :
    (curveSurface C A hA hLI).frame q =
      fun i ↦ C.velocityMap (C.coord q.2) (A (C.coord q.2) i) :=
  if_pos hq

/-- A curve surface is invariant under translation in height. -/
theorem isHeightInvariant_curveSurface (C : RetractedCurve) (A : ℝ → Fin 2 → ℝ × ℝ)
    (hA : ContDiff ℝ ∞ A) (hLI : ∀ r, LinearIndependent ℝ (A r)) :
    (curveSurface C A hA hLI).IsHeightInvariant := fun a ↦ by
  have h : ∀ q : SurfaceSpace, (q - (a, ((0 : ℝ), (0 : Ambient)))).2 = q.2 := fun q ↦ sub_zero q.2
  ext1
  · simp [FramedSurface.translate, curveSurface, RetractedCurve.product, h]
  · funext q
    set S := curveSurface C A hA hLI
    have hmem : q - (a, ((0 : ℝ), (0 : Ambient))) ∈ C.product ↔ q ∈ C.product := by
      simp only [RetractedCurve.product, mem_ofPred_eq, h]
    change S.frame (q - (a, ((0 : ℝ), (0 : Ambient)))) = S.frame q
    by_cases hq : q ∈ C.product
    · simp only [S, curveSurface_frame hq, curveSurface_frame (hmem.2 hq), h]
    · rw [S.frame_eq_zero _ hq, S.frame_eq_zero _ (mt hmem.1 hq)]

/-! ## The strand with turns -/

/-- The straight strand at the origin. -/
def strand : RetractedCurve where
  param r := (r, 0)
  coord p := p.1
  contDiff_param := contDiff_id.prodMk contDiff_const
  contDiff_coord := contDiff_fst
  coord_param _ := rfl

/-- The velocity of the straight strand. -/
theorem deriv_strand (r : ℝ) : deriv strand.param r = (1, 0) :=
  HasDerivAt.deriv (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r (0 : Ambient)))

/-- The angle of the framing of the strand with `n` turns: `0` up to time `1/3`, `2πn` from time
`2/3` on. -/
def twistAngle (n : ℤ) (t : ℝ) : ℝ :=
  2 * Real.pi * n * Real.smoothTransition (3 * t - 1)

/-- The standard basis turned by an angle. -/
def rotatedBasis (θ : ℝ) : Fin 2 → ℝ × ℝ :=
  ![(Real.cos θ, Real.sin θ), (-Real.sin θ, Real.cos θ)]

/-- A rotated basis consists of the rows of the rotation by the same angle. -/
theorem rotatedBasis_apply (θ : ℝ) (i : Fin 2) :
    rotatedBasis θ i = LinearEquiv.finTwoArrow ℝ ℝ (rotation2 θ i) := by
  fin_cases i <;> rfl

/-- A rotated basis is a basis. -/
theorem linearIndependent_rotatedBasis (θ : ℝ) : LinearIndependent ℝ (rotatedBasis θ) := by
  rw [funext (rotatedBasis_apply θ)]
  exact (linearIndependent_rotation2 θ).map' _ (LinearEquiv.finTwoArrow ℝ ℝ).ker

/-- The basis of the strand with `n` turns depends smoothly on the time. -/
theorem contDiff_twistBasis (n : ℤ) : ContDiff ℝ ∞ fun t ↦ rotatedBasis (twistAngle n t) := by
  have h : ContDiff ℝ ∞ (twistAngle n) :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  · exact h.cos.prodMk h.sin
  · exact h.sin.neg.prodMk h.cos

/-- The surface of the strand with `n` turns. -/
def twistSurface (n : ℤ) : FramedSurface :=
  curveSurface strand _ (contDiff_twistBasis n) fun _ ↦ linearIndependent_rotatedBasis _

/-- The surface of the strand with `n` turns is the plane through the origin. -/
theorem mem_twistSurface {n : ℤ} {q : SurfaceSpace} :
    q ∈ (twistSurface n).carrier ↔ q.2.2 = 0 := by
  simp [twistSurface, curveSurface, RetractedCurve.product, strand, Prod.ext_iff, eq_comm]

/-- The framing of the strand with `n` turns at a time `t` is the standard one turned by the
angle at `t`. -/
theorem twistSurface_frame {n : ℤ} {q : SurfaceSpace} (hq : q.2.2 = 0) (i : Fin 2) :
    (twistSurface n).frame q i = ((rotatedBasis (twistAngle n q.2.1) i).1,
      ((rotatedBasis (twistAngle n q.2.1) i).2, 0)) := by
  rw [twistSurface, curveSurface_frame (mem_twistSurface (n := n) |>.2 hq)]
  simp only [RetractedCurve.velocityMap_apply, deriv_strand]
  simp [strand]

/-- The twisted strand agrees with the standard framed point where the angle is a whole turn. -/
theorem twistSurface_agreeOn_sheet (n : ℤ) {U : Set SurfaceSpace}
    (hU : ∀ q ∈ U, rotatedBasis (twistAngle n q.2.1) = ![(1, 0), (0, 1)]) :
    FramedSurface.AgreeOn U (twistSurface n) FramedPoints.positive.sheet := fun q hq ↦ by
  have hmem : q ∈ (twistSurface n).carrier ↔ q ∈ FramedPoints.positive.sheet.carrier := by
    simp [mem_twistSurface, FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton]
  refine ⟨hmem, ?_⟩
  by_cases h0 : q.2.2 = 0
  · funext i
    rw [twistSurface_frame h0, hU q hq]
    simp [FramedPoints.sheet, FramedPoints.positive, FramedPoints.singleton, h0]
  · rw [(twistSurface n).frame_eq_zero _ (mt mem_twistSurface.1 h0),
      FramedPoints.positive.sheet.frame_eq_zero _ (mt hmem.2 (mt mem_twistSurface.1 h0))]

/-- The endomorphism of the positively framed point whose framing makes `n` full turns. For
`n = 1` and `n = -1` these are strands with one turn either way. -/
def twist (n : ℤ) : FramedBordism FramedPoints.positive FramedPoints.positive where
  length := 1
  toSurface := twistSurface n
  length_nonneg := zero_le_one
  isHeightInvariant := isHeightInvariant_curveSurface _ _ _ fun _ ↦ linearIndependent_rotatedBasis _
  isCompact_slab := by
    convert ((isCompact_singleton (x := (0 : ℝ))).prod
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_singleton (x := (0 : Ambient)))))
      using 1
    ext q
    simp [mem_twistSurface, heightTime, and_comm, and_assoc]
  exists_collar := by
    refine ⟨1 / 3, by norm_num, twistSurface_agreeOn_sheet n fun q hq ↦ ?_,
      twistSurface_agreeOn_sheet n fun q hq ↦ ?_⟩
    · have : twistAngle n q.2.1 = 0 := by
        simp only [twistAngle, mul_eq_zero]
        exact .inr (Real.smoothTransition.zero_of_nonpos (by
          simp only [FramedSurface.beforeTime, mem_ofPred_eq] at hq; linarith))
      simp [this, rotatedBasis]
    · have : twistAngle n q.2.1 = n * (2 * Real.pi) := by
        rw [twistAngle, Real.smoothTransition.one_of_one_le (by
          simp only [FramedSurface.afterTime, mem_ofPred_eq] at hq; linarith)]
        ring
      rw [this, rotatedBasis, Real.cos_int_mul_two_pi, Real.sin_eq_zero_iff.2 ⟨2 * n, by
        push_cast; ring⟩, neg_zero]


/-! ## The elbow -/

/-- The step from `0` before the parameter `-1/2` to `1` after `1/2`. -/
def elbowStep (r : ℝ) : ℝ := Real.smoothTransition (r + 1 / 2)

/-- A bump equal to `1` on `[-1, 1]` and to `0` outside `(-3/2, 3/2)`. -/
def elbowBump (r : ℝ) : ℝ :=
  Real.smoothTransition (3 - 2 * r) * Real.smoothTransition (3 + 2 * r)

/-- The time at the parameter `r` of the arc: `2 - |r|` for `|r| ≥ 1/2`. -/
def elbowTime (r : ℝ) : ℝ := 2 - r * (2 * elbowStep r - 1)

/-- Before the parameter `-1/2` the step is `0`. -/
theorem elbowStep_of_le {r : ℝ} (h : r ≤ -(1 / 2)) : elbowStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- After the parameter `1/2` the step is `1`. -/
theorem elbowStep_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : elbowStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The time along the outer parts of the arc. -/
theorem elbowTime_of_le {r : ℝ} (h : r ≤ -(1 / 2)) : elbowTime r = 2 + r := by
  rw [elbowTime, elbowStep_of_le h]; ring

/-- The time along the outer parts of the arc. -/
theorem elbowTime_of_ge {r : ℝ} (h : 1 / 2 ≤ r) : elbowTime r = 2 - r := by
  rw [elbowTime, elbowStep_of_ge h]; ring

/-- The arc is late near the middle of its parameter. -/
theorem le_elbowTime {r : ℝ} (h₁ : -(1 / 2) ≤ r) (h₂ : r ≤ 1 / 2) : 3 / 2 ≤ elbowTime r := by
  have := Real.smoothTransition.nonneg (r + 1 / 2)
  have := Real.smoothTransition.le_one (r + 1 / 2)
  simp only [elbowTime, elbowStep]
  nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂)]

/-- The arc never goes later than time `5/2`. -/
theorem elbowTime_le (r : ℝ) : elbowTime r ≤ 5 / 2 := by
  rcases le_total r (-(1 / 2)) with h | h
  · rw [elbowTime_of_le h]; linarith
  rcases le_total (1 / 2) r with h' | h'
  · rw [elbowTime_of_ge h']; linarith
  have := Real.smoothTransition.nonneg (r + 1 / 2)
  have := Real.smoothTransition.le_one (r + 1 / 2)
  simp only [elbowTime, elbowStep]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

/-- The parameter is at most `1` in absolute value after time `1`. -/
theorem abs_le_of_one_le_elbowTime {r : ℝ} (h : 1 ≤ elbowTime r) : |r| ≤ 1 := by
  rw [abs_le]
  rcases le_total r (-(1 / 2)) with h' | h'
  · rw [elbowTime_of_le h'] at h; constructor <;> linarith
  rcases le_total (1 / 2) r with h'' | h''
  · rw [elbowTime_of_ge h''] at h; constructor <;> linarith
  constructor <;> linarith

/-- The bump is `1` on `[-1, 1]`. -/
theorem elbowBump_of_abs_le {r : ℝ} (h : |r| ≤ 1) : elbowBump r = 1 := by
  rw [abs_le] at h
  rw [elbowBump, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The bump is `0` outside `(-3/2, 3/2)`. -/
theorem elbowBump_of_le {r : ℝ} (h : 3 / 2 ≤ r ∨ r ≤ -(3 / 2)) : elbowBump r = 0 := by
  rcases h with h | h
  · rw [elbowBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 2 * r) (by linarith), zero_mul]
  · rw [elbowBump, Real.smoothTransition.zero_of_nonpos (x := 3 + 2 * r) (by linarith), mul_zero]

/-- The arc of the elbow: it comes from the origin, turns back before time `5/2` and goes back
to `axis 0`. The second coordinate records the parameter near the turn. -/
def arc : RetractedCurve where
  param r := (elbowTime r, elbowStep r • axis 0 + (r * elbowBump r) • axis 1)
  coord p :=
    Real.smoothTransition (2 * p.1 - 2) * axisCoord 1 p.2 +
      (1 - Real.smoothTransition (2 * p.1 - 2)) * ((2 * axisCoord 0 p.2 - 1) * (2 - p.1))
  contDiff_param := by
    have hs : ContDiff ℝ ∞ elbowStep :=
      Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    have hb : ContDiff ℝ ∞ elbowBump :=
      (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    exact (contDiff_const.sub (contDiff_id.mul ((contDiff_const.mul hs).sub contDiff_const))).prodMk
      ((hs.smul contDiff_const).add ((contDiff_id.mul hb).smul contDiff_const))
  contDiff_coord := by
    have hψ : ContDiff ℝ ∞ fun p : ℝ × Ambient ↦ Real.smoothTransition (2 * p.1 - 2) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact (hψ.mul ((axisCoord 1).contDiff.comp contDiff_snd)).add
      ((contDiff_const.sub hψ).mul
        (((contDiff_const.mul ((axisCoord 0).contDiff.comp contDiff_snd)).sub contDiff_const).mul
          (contDiff_const.sub contDiff_fst)))
  coord_param r := by
    simp only [map_add, map_smul, axisCoord_axis, smul_eq_mul, one_ne_zero, zero_ne_one, if_true,
      if_false, mul_zero, mul_one, zero_add, add_zero]
    rcases le_or_gt 1 (elbowTime r) with h | h
    · rw [elbowBump_of_abs_le (abs_le_of_one_le_elbowTime h), mul_one]
      rcases le_total r (-(1 / 2)) with h' | h'
      · rw [elbowStep_of_le h', elbowTime_of_le h']; ring
      rcases le_total (1 / 2) r with h'' | h''
      · rw [elbowStep_of_ge h'', elbowTime_of_ge h'']; ring
      rw [Real.smoothTransition.one_of_one_le (by linarith [le_elbowTime h' h''])]; ring
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      rcases le_total r (-(1 / 2)) with h' | h'
      · rw [elbowStep_of_le h', elbowTime_of_le h']; ring
      rcases le_total (1 / 2) r with h'' | h''
      · rw [elbowStep_of_ge h'', elbowTime_of_ge h'']; ring
      linarith [le_elbowTime h' h'']

open Classical in
/-- The source of the elbow: the origin framed positively and `axis 0` framed negatively. -/
def elbowSource : FramedPoints where
  carrier := {0, axis 0}
  frame x := if x = 0 then ![(1, 0), (0, 1)] else if x = axis 0 then ![(1, 0), (0, -1)] else 0
  linearIndependent x hx := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    by_cases h0 : x = 0
    · rw [if_pos h0]
      exact LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h
    · rw [if_neg h0, if_pos (hx.resolve_left h0)]
      exact LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h
  frame_eq_zero x hx := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [if_neg hx.1, if_neg hx.2]

/-- The surface of the elbow, framed by the height and the velocity of the arc. -/
def elbowSurface : FramedSurface :=
  curveSurface arc (fun _ ↦ ![(1, 0), (0, 1)]) contDiff_const fun _ ↦
    LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h

/-- The elbow ends before time `5/2`. -/
theorem le_of_mem_elbowSurface {q : SurfaceSpace} (hq : q ∈ elbowSurface.carrier) :
    q.2.1 ≤ 5 / 2 :=
  (congrArg Prod.fst (show arc.param (arc.coord q.2) = q.2 from hq)).symm.trans_le (elbowTime_le _)

/-- Before time `1/2` the elbow is the sheet of its source. -/
theorem elbowSurface_agreeOn_sheet :
    FramedSurface.AgreeOn (FramedSurface.beforeTime (1 / 2)) elbowSurface elbowSource.sheet := by
  intro q hq
  simp only [FramedSurface.beforeTime, mem_ofPred_eq] at hq
  have hax : axis 0 ≠ 0 := fun h ↦ by simpa using congrArg (axisCoord 0) h
  have hψ : Real.smoothTransition (2 * q.2.1 - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have key : ∀ x : Ambient, x = 0 ∨ x = axis 0 → q.2.2 = x → arc.param (arc.coord q.2) = q.2 := by
    rintro x (rfl | rfl) hx
    · have hc : arc.coord q.2 = q.2.1 - 2 := by
        simp only [arc, hψ, hx, map_zero]; ring
      rw [hc]
      refine Prod.ext ?_ ?_
      · change elbowTime _ = _
        rw [elbowTime_of_le (by linarith)]; ring
      · change elbowStep _ • axis 0 + _ = _
        rw [elbowStep_of_le (by linarith), elbowBump_of_le (.inr (by linarith)), hx]; simp
    · have hc : arc.coord q.2 = 2 - q.2.1 := by
        simp only [arc, hψ, hx, axisCoord_axis]; norm_num
      rw [hc]
      refine Prod.ext ?_ ?_
      · change elbowTime _ = _
        rw [elbowTime_of_ge (by linarith)]; ring
      · change elbowStep _ • axis 0 + _ = _
        rw [elbowStep_of_ge (by linarith), elbowBump_of_le (.inl (by linarith)), hx]; simp
  have key' : q ∈ arc.product → q.2.2 = 0 ∧ arc.coord q.2 < -(3 / 2) ∨
      q.2.2 = axis 0 ∧ 3 / 2 < arc.coord q.2 := fun hp ↦ by
    obtain ⟨r, hr⟩ : ∃ r, arc.coord q.2 = r := ⟨_, rfl⟩
    simp only [RetractedCurve.product, mem_ofPred_eq, hr] at hp
    have ht : elbowTime r = q.2.1 := congrArg Prod.fst hp
    have hu : elbowStep r • axis 0 + (r * elbowBump r) • axis 1 = q.2.2 := congrArg Prod.snd hp
    rcases le_total r (-(1 / 2)) with h' | h'
    · rw [elbowTime_of_le h'] at ht
      left
      refine ⟨?_, by linarith⟩
      rw [← hu, elbowStep_of_le h', elbowBump_of_le (.inr (by linarith))]; simp
    rcases le_total (1 / 2) r with h'' | h''
    · rw [elbowTime_of_ge h''] at ht
      right
      refine ⟨?_, by linarith⟩
      rw [← hu, elbowStep_of_ge h'', elbowBump_of_le (.inl (by linarith))]; simp
    linarith [le_elbowTime h' h'']
  have hmem : q ∈ elbowSurface.carrier ↔ q ∈ elbowSource.sheet.carrier := by
    simp only [elbowSurface, curveSurface, elbowSource, FramedPoints.sheet, mem_ofPred_eq,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hp ↦ (key' hp).imp And.left And.left, fun h ↦ key _ h rfl⟩
  refine ⟨hmem, ?_⟩
  by_cases hp : q ∈ arc.product
  swap
  · rw [elbowSurface.frame_eq_zero _ hp, elbowSource.sheet.frame_eq_zero _ (mt hmem.2 hp)]
  funext i
  rw [elbowSurface, curveSurface_frame hp]
  obtain ⟨r, hr⟩ : ∃ r, arc.coord q.2 = r := ⟨_, rfl⟩
  rcases key' hp with ⟨hx, hlt⟩ | ⟨hx, hlt⟩ <;> rw [hr] at hlt
  · have hev : arc.param =ᶠ[𝓝 r] fun s ↦ (2 + s, (0 : Ambient)) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp only [arc, elbowTime_of_le (show s ≤ -(1 / 2) by linarith [mem_Iio.1 hs]),
        elbowStep_of_le (show s ≤ -(1 / 2) by linarith [mem_Iio.1 hs]),
        elbowBump_of_le (.inr (mem_Iio.1 hs).le), zero_smul, mul_zero, add_zero]
    have hd : deriv arc.param r = (1, 0) := hev.deriv_eq.trans
      (HasDerivAt.deriv (HasDerivAt.prodMk ((hasDerivAt_id r).const_add 2)
        (hasDerivAt_const r (0 : Ambient))))
    fin_cases i <;>
      simp [FramedPoints.sheet, elbowSource, hx, RetractedCurve.velocityMap_apply, hr, hd,
        Prod.mk_zero_zero]
  · have hev : arc.param =ᶠ[𝓝 r] fun s ↦ (2 - s, axis 0) := by
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      simp only [arc, elbowTime_of_ge (show 1 / 2 ≤ s by linarith [mem_Ioi.1 hs]),
        elbowStep_of_ge (show 1 / 2 ≤ s by linarith [mem_Ioi.1 hs]),
        elbowBump_of_le (.inl (mem_Ioi.1 hs).le), one_smul, mul_zero, zero_smul, add_zero]
    have hd : deriv arc.param r = (-1, 0) := hev.deriv_eq.trans
      (HasDerivAt.deriv (HasDerivAt.prodMk ((hasDerivAt_id r).const_sub 2)
        (hasDerivAt_const r (axis 0))))
    fin_cases i <;>
      simp [FramedPoints.sheet, elbowSource, hx, RetractedCurve.velocityMap_apply, hr, hd, hax,
        Prod.mk_zero_zero]

/-- The elbow from a positive and a negative point to the empty manifold. -/
def elbow : FramedBordism elbowSource FramedPoints.empty where
  length := 3
  toSurface := elbowSurface
  length_nonneg := by norm_num
  isHeightInvariant := isHeightInvariant_curveSurface arc _ contDiff_const fun _ ↦
    LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h
  isCompact_slab := by
    have hc : IsClosed elbowSurface.carrier :=
      isClosed_eq (arc.contDiff_param.continuous.comp
        (arc.contDiff_coord.continuous.comp continuous_snd)) continuous_snd
    refine ((isCompact_singleton (x := (0 : ℝ))).prod
      ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).image
          arc.contDiff_param.continuous)).of_isClosed_subset
      (hc.inter ((isClosed_singleton.prod isClosed_Icc).preimage continuous_heightTime)) ?_
    rintro ⟨s, p⟩ ⟨hp, hs, ht₀, -⟩
    refine ⟨hs, arc.coord p, ?_, hp⟩
    have ht : elbowTime (arc.coord p) = p.1 := congrArg Prod.fst (show arc.param _ = p from hp)
    simp only [heightTime] at ht₀
    rcases le_total (arc.coord p) (-(1 / 2)) with h' | h'
    · rw [elbowTime_of_le h'] at ht; constructor <;> linarith
    rcases le_total (1 / 2) (arc.coord p) with h'' | h''
    · rw [elbowTime_of_ge h''] at ht; constructor <;> linarith
    constructor <;> linarith
  exists_collar := by
    refine ⟨1 / 2, by norm_num, elbowSurface_agreeOn_sheet, fun q hq ↦ ?_⟩
    have hn : q ∉ elbowSurface.carrier := fun h ↦ by
      have := le_of_mem_elbowSurface h
      simp only [FramedSurface.afterTime, mem_ofPred_eq] at hq
      linarith
    have hn' : q ∉ FramedPoints.empty.sheet.carrier := by
      simp [FramedPoints.sheet, FramedPoints.empty]
    exact ⟨iff_of_false hn hn',
      (elbowSurface.frame_eq_zero _ hn).trans (FramedPoints.empty.sheet.frame_eq_zero _ hn').symm⟩

end CobordismLow.Models
