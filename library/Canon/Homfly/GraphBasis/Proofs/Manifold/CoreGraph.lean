/-
The core of a tube as a graph of the bordism.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CircleChart
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.DGGPR.Proofs.ClosedInvariant.TradeData
import Canon.Homfly.GraphBasis.Proofs.Manifold.TubeCoords
import Canon.Lemmas.CGP.GluingExists.CoreFigure

/-!
# The core of a tube as a graph

The standing circle, drawn in a narrow part of an oriented tube through polar coordinates about
its axis, is a graph without free ends whose figure is the core, framed by the longitude.

## Main definitions

* `SkeinStructure.GraphBasis.narrowCoord`, `SkeinStructure.GraphBasis.narrowCircle`.

## Main results

* `SkeinStructure.GraphBasis.exists_coreGraph`.
-/

open scoped Manifold ContDiff Topology Real
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter
open DGGPR.Spanning (planeCoord circleNhd turnMap polarMap)
open CGP.GluingExists (mfderiv_velocity)
open CGP.StandingUnknot (angleCurve circleDiagram velocity)

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

section Coordinates

variable {M N : ClosedOrientedManifold 2} {V : BordismB M N} {τ : Circle × ℂ → V.toOther.carrier}
  {c : ℝ}

/-- The coordinates along a tube with the ones across it scaled by `c`. -/
def narrowCoord (τ : Circle × ℂ → V.toOther.carrier) (c : ℝ) (p : ℝ × ℝ × ℝ) : V.carrier :=
  tubeCoord τ (p.1, c * p.2.1, c * p.2.2)

/-- The chart of the standing circle along the core. -/
def narrowCircle (τ : Circle × ℂ → V.toOther.carrier) (c : ℝ) (p : ℝ × ℝ × ℝ) : V.carrier :=
  narrowCoord τ c ((planeCoord p).arg, p.1 - 1 / 2, ‖planeCoord p‖ - 1 / 4)

/-- Scaling the two coordinates across keeps the orientation. -/
theorem preservesAt_scaleAcross (hc : c ≠ 0) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun q : ℝ × ℝ × ℝ => (q.1, c * q.2.1, c * q.2.2)) p := by
  refine preservesAt_space_of_det3_pos ?_
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  rw [show (fun q : ℝ × ℝ × ℝ => (q.1, c * q.2.1, c * q.2.2)) = X.prod ((c • Y).prod (c • Z))
    from rfl, ContinuousLinearMap.fderiv]
  simp [det3, X, Y, Z, hc]

variable (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ)
include hτ

/-- The scaled coordinates are smooth. -/
theorem contMDiff_narrowCoord :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (narrowCoord τ c) :=
  (contMDiff_tubeCoord hτ).comp
    (show ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, c * q.2.1, c * q.2.2)) by fun_prop).contMDiff

/-- The scaled coordinates preserve the orientations. -/
theorem preservesAt_narrowCoord (hc : c ≠ 0) (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (narrowCoord τ c) p :=
  (preservesAt_tubeCoord hτ _).comp (preservesAt_scaleAcross hc p)
    ((contMDiff_tubeCoord hτ).mdifferentiableAt (by simp))
    ((show ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, c * q.2.1, c * q.2.2)) by
      fun_prop).differentiable (by simp) p).mdifferentiableAt

/-- The scaled coordinates have period `2π` along the tube. -/
theorem narrowCoord_congr_angle {a b : ℝ} (h : (a : Real.Angle) = b) (v : ℝ × ℝ) :
    narrowCoord τ c (a, v) = narrowCoord τ c (b, v) :=
  (tubeCoord_eq_iff hτ).2 ⟨h, rfl⟩

/-- Near a point of its domain the chart of the circle is a turn, polar coordinates and the
coordinates along the tube. -/
theorem narrowCircle_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    0 < (turnMap (planeCoord p).arg p).2.1 ∧
      narrowCircle τ c =ᶠ[𝓝 p]
        narrowCoord τ c ∘ polarMap (planeCoord p).arg ∘ turnMap (planeCoord p).arg := by
  have hne : planeCoord p ≠ 0 := DGGPR.Spanning.planeCoord_ne_zero hp
  set θ := (planeCoord p).arg with hθ
  let u : ℝ × ℝ × ℝ → ℂ := fun q => ⟨(turnMap θ q).2.1, (turnMap θ q).2.2⟩
  have e : (Circle.exp (-θ) : ℂ) = ⟨Real.cos θ, -Real.sin θ⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hu : ∀ q, u q = (Circle.exp (-θ) : ℂ) * planeCoord q := fun q => by
    rw [e]
    refine Complex.ext ?_ ?_
    · simp [u, planeCoord, turnMap]
    · simp [u, planeCoord, turnMap]
      ring
  have hpos : 0 < (u p).re := by
    rw [hu, e]
    simp only [Complex.mul_re, neg_mul, sub_neg_eq_add]
    rw [hθ, Complex.cos_arg hne, Complex.sin_arg, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div]
    refine div_pos ?_ (norm_pos_iff.2 hne)
    simpa [Complex.normSq_apply] using Complex.normSq_pos.2 hne
  refine ⟨hpos, ?_⟩
  filter_upwards [(isOpen_lt continuous_const
    (DGGPR.Spanning.contDiff_turnMap θ).continuous.snd.fst).mem_nhds hpos] with q hq
  have hq0 : u q ≠ 0 := fun e => hq.ne' (congrArg Complex.re e)
  have hpq : planeCoord q = (Circle.exp θ : ℂ) * u q := by
    rw [hu, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
  have hangle : ((planeCoord q).arg : Real.Angle) =
      ((θ + Real.arctan ((turnMap θ q).2.2 / (turnMap θ q).2.1) : ℝ) : Real.Angle) := by
    have hlt := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hq) :
      |(u q).arg| < π / 2)
    rw [hpq, Complex.arg_mul_coe_angle (Circle.coe_ne_zero _) hq0, Real.Angle.coe_add,
      Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod,
      show (turnMap θ q).2.2 / (turnMap θ q).2.1 = (u q).im / (u q).re from rfl,
      ← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]
  have hn : ‖planeCoord q‖ = √((turnMap θ q).2.1 ^ 2 + (turnMap θ q).2.2 ^ 2) := by
    rw [hpq, norm_mul, Circle.norm_coe, one_mul, Complex.norm_eq_sqrt_sq_add_sq]
  show narrowCoord τ c ((planeCoord q).arg, _, _) = _
  rw [narrowCoord_congr_angle hτ hangle, hn]
  rfl

/-- The chart of the circle is smooth. -/
theorem contMDiffAt_narrowCircle {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (narrowCircle τ c) p := by
  obtain ⟨hpos, he⟩ := narrowCircle_eventuallyEq (c := c) hτ hp
  exact ((contMDiff_narrowCoord hτ).contMDiffAt.comp p
    ((DGGPR.Spanning.contDiffAt_polarMap _ hpos).comp p
      (DGGPR.Spanning.contDiff_turnMap _).contDiffAt).contMDiffAt).congr_of_eventuallyEq he

/-- The chart of the circle preserves the orientations. -/
theorem preservesAt_narrowCircle (hc : c ≠ 0) {p : ℝ × ℝ × ℝ} (hp : p ∈ circleNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      V.orientation (narrowCircle τ c) p := by
  obtain ⟨hpos, he⟩ := narrowCircle_eventuallyEq (c := c) hτ hp
  have hd : DifferentiableAt ℝ (polarMap (planeCoord p).arg) (turnMap (planeCoord p).arg p) :=
    (DGGPR.Spanning.contDiffAt_polarMap _ hpos).differentiableAt (by simp)
  have hdt : DifferentiableAt ℝ (turnMap (planeCoord p).arg) p :=
    (DGGPR.Spanning.contDiff_turnMap _).differentiable (by simp) p
  exact ((preservesAt_narrowCoord hτ hc _).comp
    ((DGGPR.Spanning.preservesAt_polarMap _ hpos).comp (DGGPR.Spanning.preservesAt_turnMap _ p)
      hd.mdifferentiableAt hdt.mdifferentiableAt)
    ((contMDiff_narrowCoord hτ).mdifferentiableAt (by simp))
    (hd.comp p hdt).mdifferentiableAt).congr_of_eventuallyEq he.symm

/-- The chart of the circle is injective. -/
theorem injOn_narrowCircle (hc : c ≠ 0) : InjOn (narrowCircle τ c) circleNhd := fun p _ q _ h => by
  obtain ⟨h1, h2⟩ := (tubeCoord_eq_iff hτ).1 h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  have e := Complex.ext_norm_arg (sub_left_inj.1 (mul_left_cancel₀ hc h3))
    (Complex.arg_coe_angle_eq_iff.1 h1)
  exact Prod.ext (sub_left_inj.1 (mul_left_cancel₀ hc h2))
    (Prod.ext (by simpa [planeCoord] using congrArg Complex.re e)
      (by simpa [planeCoord] using congrArg Complex.im e))

/-- The circle, moved along the first coordinate, follows the core at the angle of its point. -/
theorem narrowCircle_angleCurve (θ t : ℝ) :
    narrowCircle τ c (angleCurve θ + (t, 0, 0)) = narrowCoord τ c (θ, t, 0) := by
  have h : ((planeCoord (angleCurve θ + (t, 0, 0))).arg : Real.Angle) = θ := by
    rw [DGGPR.Spanning.planeCoord_angleCurve, Complex.arg_real_mul _ (by norm_num),
      Circle.coe_exp, Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]
  rw [narrowCircle, narrowCoord_congr_angle hτ h, DGGPR.Spanning.planeCoord_angleCurve, norm_mul,
    Complex.norm_real, Circle.norm_coe]
  norm_num [angleCurve]

/-- The derivatives of the chart on the velocity and on the framing of the circle are those of
the coordinates along the core. -/
theorem mfderiv_narrowCircle (θ : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCircle τ c) (angleCurve θ)
      (velocity 0 (angleCurve θ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (θ, 0, 0)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCircle τ c) (angleCurve θ)
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (θ, 0, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
  have e0 : ∀ p : ℝ × ℝ × ℝ, p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p := fun p => by
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCircle τ c) (angleCurve θ) :=
    (contMDiffAt_narrowCircle hτ (DGGPR.Spanning.circle_subset_circleNhd
      (CGP.StandingUnknot.angleCurve_mem_circle θ))).mdifferentiableAt (by simp)
  have hm := fun q => ((contMDiff_narrowCoord (c := c) hτ) q).mdifferentiableAt (by simp)
  constructor
  · have hl : HasDerivAt (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) θ :=
      (hasDerivAt_id θ).prodMk ((hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_const θ (0 : ℝ)))
    have he : narrowCircle τ c ∘ angleCurve =
        narrowCoord τ c ∘ fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ) := funext fun t => by
      simpa [e0] using narrowCircle_angleCurve (c := c) hτ t 0
    refine (mfderiv_velocity hd (CGP.StandingUnknot.hasDerivAt_angleCurve θ)).trans ?_
    rw [he]
    exact (mfderiv_velocity (hm _) hl).symm
  · have hz := hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have hl : HasDerivAt (fun t : ℝ => ((θ, t, 0) : ℝ × ℝ × ℝ)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id (0 : ℝ)).prodMk hz)
    have hcv : HasDerivAt (fun t : ℝ => angleCurve θ + (t, 0, 0))
        ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).prodMk (hz.prodMk hz)).const_add (angleCurve θ)
    have he : narrowCircle τ c ∘ (fun t : ℝ => angleCurve θ + (t, 0, 0)) =
        narrowCoord τ c ∘ fun t : ℝ => ((θ, t, 0) : ℝ × ℝ × ℝ) :=
      funext fun t => narrowCircle_angleCurve hτ θ t
    refine (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCircle τ c) y
      ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1)))) (e0 _).symm).trans ?_
    refine (mfderiv_velocity (by rw [e0]; exact hd) hcv).trans ?_
    rw [he]
    exact (mfderiv_velocity (hm _) hl).symm

/-- The derivatives of the cover of the tube at a point of the core, by the angle. -/
theorem mfderiv_tubeCover_core (hc : c ≠ 0) (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun q => V.toOtherPoint.symm (τ q)) ∘ Canon.Link.tubeCover) (s, 0)
      ((1 : ℝ), (0 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        (2 * π) • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (2 * π * s, 0, 0)
          ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1))
      ((fun q => V.toOtherPoint.symm (τ q)) ∘ Canon.Link.tubeCover) (s, 0)
      ((0 : ℝ), (1 : ℂ)) : EuclideanSpace ℝ (Fin (2 + 1))) =
        c⁻¹ • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (2 * π * s, 0, 0)
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin (2 + 1))) := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ := ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((c⁻¹ • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (c⁻¹ • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
  have hA : (fun q => V.toOtherPoint.symm (τ q)) ∘ Canon.Link.tubeCover = narrowCoord τ c ∘ A :=
    funext fun q => by
      simp [A, narrowCoord, tubeCoord, Canon.Link.tubeCover, mul_inv_cancel_left₀ hc]
  have hpt : A (s, 0) = (2 * π * s, 0, 0) := by simp [A]
  rw [hA, mfderiv_comp (s, (0 : ℂ)) ((contMDiff_narrowCoord hτ).mdifferentiableAt (by simp))
    A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, A.fderiv]
  set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (A (s, 0)) with hL
  have hL' : L = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCoord τ c) (2 * π * s, 0, 0) := by
    rw [hL, hpt]
  constructor
  · show L (A (1, 0)) = _
    rw [show A (1, 0) = (2 * π) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp [A], map_smul, hL']
    rfl
  · show L (A (0, 1)) = _
    rw [show A (0, 1) = c⁻¹ • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) by simp [A], map_smul, hL']
    rfl

end Coordinates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {τ : Circle × ℂ → V.toOther.carrier}
  (hτ : Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ) {c : ℝ}
include hτ

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The band of the circle is carried to the ribbon of the core. -/
theorem image_circleBand (hc : 0 < c) (G : C) :
    pushPoint (narrowCircle τ c) '' bandFigure CGP.StandingUnknot.circle (velocity 0) G =
      (DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G).1 := by
  have hs : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))),
      (r / (2 * π)) • (2 * π) • v = r • v := fun r v => by
    rw [smul_smul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  have hs' : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (2 + 1))), (r * c) • c⁻¹ • v = r • v :=
    fun r v => by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  set τ' := fun q => V.toOtherPoint.symm (τ q) with hτ'
  have key : ∀ (θ a b d : ℝ), pushPoint (narrowCircle τ c)
      (angleCurve θ, a • velocity 0 (angleCurve θ),
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + d • velocity 0 (angleCurve θ), G) =
      ⟨τ' (Canon.Link.tubeCover (θ / (2 * π), 0)),
        (a / (2 * π)) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ' ∘ Canon.Link.tubeCover)
          (θ / (2 * π), 0) ((1 : ℝ), (0 : ℂ)),
        (b * c) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ' ∘ Canon.Link.tubeCover)
          (θ / (2 * π), 0) ((0 : ℝ), (1 : ℂ)) +
          (d / (2 * π)) • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (τ' ∘ Canon.Link.tubeCover)
            (θ / (2 * π), 0) ((1 : ℝ), (0 : ℂ)), G⟩ := by
    intro θ a b d
    obtain ⟨h1, h2⟩ := mfderiv_narrowCircle (c := c) hτ θ
    obtain ⟨g1, g2⟩ := mfderiv_tubeCover_core hτ hc.ne' (θ / (2 * π))
    have hθ : 2 * π * (θ / (2 * π)) = θ := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    rw [hθ] at g1 g2
    set L : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (narrowCircle τ c) (angleCurve θ)
    have hp := narrowCircle_angleCurve (c := c) hτ θ 0
    rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero] at hp
    refine figurePoint_ext (hp.trans ?_) ?_ ?_ _
    · simp [narrowCoord, tubeCoord, hτ', Canon.Link.tubeCover, hθ]
      rfl
    · show L (a • velocity 0 (angleCurve θ)) = _
      rw [map_smul]
      exact ((congrArg (fun w => (a / (2 * π)) • w) g1).trans ((hs a _).trans
        (congrArg (fun w => a • w) h1.symm))).symm
    · show L (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + d • velocity 0 (angleCurve θ)) = _
      rw [map_add, map_smul, map_smul]
      exact ((congrArg₂ (fun u w => (b * c) • u + (d / (2 * π)) • w) g2 g1).trans
        ((congrArg₂ (fun u w => u + w) (hs' b _) (hs d _)).trans
          (congrArg₂ (fun u w => b • u + d • w) h2.symm h1.symm))).symm
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, a, ha, b, hb, d, rfl⟩, rfl⟩
    obtain ⟨θ, -, rfl⟩ := CGP.StandingUnknot.exists_angle hp
    exact ⟨θ / (2 * π), a / (2 * π), div_pos ha Real.two_pi_pos, b * c, mul_pos hb hc,
      d / (2 * π), key θ a b d⟩
  · rintro ⟨s, a, ha, b, hb, d, rfl⟩
    refine ⟨_, ⟨_, CGP.StandingUnknot.angleCurve_mem_circle (2 * π * s), a * (2 * π),
      mul_pos ha Real.two_pi_pos, b / c, div_pos hb hc, d * (2 * π), rfl⟩, ?_⟩
    rw [key, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne',
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne', div_mul_cancel₀ _ hc.ne']

/-- **The core as a graph without free ends**, drawn as near to the core as wanted. -/
theorem exists_coreGraph (G : C) {r : ℝ} (hr : 0 < r) :
    ∃ T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) V,
      T.figure = DGGPR.Spanning.coreFigure (fun q => V.toOtherPoint.symm (τ q)) G ∧
      ∀ h, ∀ p ∈ T.nhd, ∃ q : ℝ × ℝ × ℝ, T.chart h p = tubeCoord τ q ∧
        |q.2.1| < r ∧ |q.2.2| < r := by
  let T : CobordismGraph (S := S.unmarked) (S' := S'.unmarked) V :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := circleDiagram G
      nhd := circleNhd
      chart := fun _ => narrowCircle τ r
      isOpen_nhd := DGGPR.Spanning.isOpen_circleNhd
      support_subset_nhd := fun p hp => DGGPR.Spanning.circle_subset_circleNhd
        ((CGP.StandingUnknot.circleDiagram_support G).le hp.1)
      contMDiffOn_chart := fun _ p hp => (contMDiffAt_narrowCircle hτ hp).contMDiffWithinAt
      injOn_chart := fun _ => injOn_narrowCircle hτ hr.ne'
      preservesAt_chart := fun _ p hp => preservesAt_narrowCircle hτ hr.ne' hp
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => (notMem_empty p hp).elim }
  have hne : circleNhd.Nonempty :=
    ⟨_, DGGPR.Spanning.circle_subset_circleNhd (CGP.StandingUnknot.angleCurve_mem_circle 0)⟩
  refine ⟨T, Prod.ext (Set.ext fun z => ?_) (eq_empty_iff_forall_notMem.2 fun z hz => ?_),
    fun _ p hp => ⟨_, rfl, ?_, ?_⟩⟩
  · rw [CobordismGraph.mem_figure_fst_iff, ← image_circleBand hτ hr G]
    constructor
    · rintro ⟨-, w, hw, -, rfl⟩
      exact ⟨w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).le hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' : w.1 ∈ CGP.StandingUnknot.circle := by
        obtain ⟨p, hp, a, -, b, -, d, rfl⟩ := hw
        exact hp
      exact ⟨hne, w, (congrArg Prod.fst (CGP.StandingUnknot.circleDiagram_figure G)).ge hw,
        CGP.StandingUnknot.circle_subset_openCube hw', rfl⟩
  · obtain ⟨-, w, ⟨d, rfl⟩, -⟩ := (T.mem_figure_snd_iff z).1 hz
    exact d.elim0
  · show |r * (p.1 - 1 / 2)| < r
    rw [abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (hp.1.trans (by norm_num))
  · show |r * (‖planeCoord p‖ - 1 / 4)| < r
    rw [abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (hp.2.trans (by norm_num))

end SkeinStructure.GraphBasis

end
