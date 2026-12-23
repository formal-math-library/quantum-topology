/-
Tests for the twist wall, the twists inside it, bundles, unions and encircling pictures.
-/
import Canon.Export.CGP.TwistWall
import Canon.Lemmas.Export.CGP.EncirclingPictureWitness
import Canon.Lemmas.Export.CGP.EncirclingStrandWitness
import Canon.Lemmas.Export.CGP.EncirclingTangleWitness
import Canon.Lemmas.Export.CGP.EncirclingValue
import Canon.Lemmas.Export.CGP.LoneCoupon
import Canon.Lemmas.Export.CGP.TwistWallImage
import Canon.Lemmas.Export.CGP.TwistWallWitness
import Canon.Lemmas.Export.CGP.UprightLoop
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# A standing circle near the twist wall

The unit circle of the plane `x = 0`, framed by `e₁`, is a bundle of two straight opposite
strands at height zero, the union of the empty graph with a framed unknot, and no bundle of two
parallel ones.  A drawn encircling tangle without strands shows a circle in the model cube, also
of no loop in the box that the chart takes into the cube; of a larger loop every picture keeps
the charted points outside.  In a pointed category the circle has the value `1` without strands, so
no twist, and round one strand the value of a double braiding or of its inverse.  Every picture has
these values, so none is that of a counterclockwise and of a clockwise circle.  Images move
vectors by the differential and coupons with their points; a flattened circle is a bundle over an
interval of heights, a lone coupon is none.
-/

noncomputable section

namespace Export.TwistWallTest

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff

/-- Three-dimensional space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The wall and the twists -/

/-- Value: points of the wall, also on its rims; the axis and the heights beyond one are off. -/
theorem mem_wall : (!₂[1, 0, 0] : Space) ∈ twistWall ∧ (!₂[0, 1, 1] : Space) ∈ twistWall ∧
    (!₂[0, 0, 0] : Space) ∉ twistWall ∧ (!₂[1, 0, -2] : Space) ∉ twistWall ∧
    (!₂[0, -1, -1] : Space) ∈ twistWall :=
  ⟨mem_twistWall_unit, mem_twistWall_top, axis_not_mem_twistWall 0, by simp [twistWall],
    by simp [twistWall]⟩

/-- The twist moves nothing outside the cylinder, below it or above it. -/
theorem twist_fixed (k : ℤ) (p : Space) (h : 1 ≤ p 0 ^ 2 + p 1 ^ 2 ∨ p 2 ≤ -1 ∨ 1 ≤ p 2) :
    wallTwist k p = p := by
  rcases h with h | h | h
  exacts [wallTwist_of_one_le k h, wallTwist_of_le_neg_one k h, wallTwist_of_one_le_height k h]

/-- The twists are an action of the integers keeping height and distance from the axis. -/
theorem twist_action (k m : ℤ) (p : Space) :
    wallTwist 0 p = p ∧ wallTwist k (wallTwist m p) = wallTwist (k + m) p ∧
      wallTwist k p 2 = p 2 ∧ wallTwist k p 0 ^ 2 + wallTwist k p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 :=
  ⟨wallTwist_zero p, wallTwist_wallTwist k m p, wallTwist_height k p, wallTwist_radius k p⟩

/-- Value: one twist is a half turn in the middle and starts towards the second axis. -/
theorem twist_value :
    wallTwist 1 !₂[1 / 2, 0, 0] = (!₂[-(1 / 2), 0, 0] : Space) ∧
      0 < wallTwist 1 !₂[1 / 2, 0, -(1 / 2)] 1 :=
  ⟨wallTwist_one_middle, wallTwist_one_pos⟩

/-- Off the wall the twists are smooth bijections. -/
theorem twist_diffeomorphism (k : ℤ) :
    ContDiffOn ℝ ∞ (wallTwist k) twistWallᶜ ∧ BijOn (wallTwist k) twistWallᶜ twistWallᶜ :=
  ⟨contDiffOn_wallTwist k, bijOn_wallTwist k⟩

/-- One twist has no continuous value on the wall. -/
theorem twist_not_continued :
    ¬ ContinuousAt (wallTwist 1) (!₂[1, 0, 0] : Space) :=
  not_continuousAt_wallTwist

/-- A point of the wall on the negative first axis. -/
theorem neg_mem_wall : (!₂[-1, 0, 0] : Space) ∈ twistWall := by
  simp [twistWall]

/-- A point outside the cylinder on the negative first axis stays. -/
theorem twist_neg_fixed : wallTwist 1 !₂[-2, 0, 0] = (!₂[-2, 0, 0] : Space) :=
  wallTwist_of_one_le 1 (by norm_num)

/-- The right one of two lanes of scale six. -/
theorem lane_right : bundleLane 6 2 1 = 1 := by norm_num [bundleLane]

/-- Values of the chart and of the maps of the cube, and the middle of the open cube. -/
theorem chart_values :
    modelChart !₂[1, 1, 1] = (!₂[3 / 4, 3 / 4, 2 / 3] : Space) ∧
      cubeToModel (fun y => 2 * y - 1) (1, 1, 1) = (!₂[1, 1, 1] : Space) ∧
      (!₂[0, 0, 0] : Space) ∈ openModelCube := by
  refine ⟨by simp [modelChart], by norm_num [cubeToModel], fun i => ?_⟩
  fin_cases i <;> simp

/-- Where a bundle has a strand it has an end. -/
theorem strand_length {T : InManifold C (Manifold.Orientation.euclidean 3)} {s : List (C × Bool)}
    {D : Set (ℝ × ℝ)} {σ a b : ℝ} (h : IsStraightBundle T s D σ a b)
    {z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ T.strands)
    (hD : (z.1 0, z.1 1) ∈ D) (hh : z.1 2 ∈ Icc a b) : 0 < s.length := by
  obtain ⟨j, -⟩ := h.1 z hz hD hh
  exact j.pos

/-- The lanes of one strand and of two. -/
theorem lanes : bundleLane 1 1 0 = 0 ∧ bundleLane 6 2 0 = -1 ∧ bundleLane 6 2 1 = 1 :=
  ⟨bundleLane_single 1, by norm_num [bundleLane], by norm_num [bundleLane]⟩

/-! ### A standing circle -/

/-- The point of the standing unit circle of angle `θ`. -/
def circ (θ : ℝ) : Space := !₂[0, Real.cos θ, Real.sin θ]

/-- The velocity of the standing unit circle. -/
def circVel (θ : ℝ) : Space := !₂[0, -Real.sin θ, Real.cos θ]

/-- The first axis. -/
def axis : Space := !₂[1, 0, 0]

/-- The affine map that stands the round circle of the cube up. -/
def standUp (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (4 * (p.2.2 - 1 / 2), 4 * (p.1 - 1 / 2), 4 * (p.2.1 - 1 / 2))

/-- The linear part of `standUp`. -/
def standUpLin : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (4 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem hasFDerivAt_standUp (p : ℝ × ℝ × ℝ) : HasFDerivAt standUp standUpLin p := by
  have h : standUp = fun q => standUpLin q + (-2, -2, -2) := by
    funext q
    simp [standUp, standUpLin]
    norm_num [mul_sub]
    simp [sub_eq_add_neg]
  rw [h]
  exact standUpLin.hasFDerivAt.add_const _

/-- The chart of the standing circle. -/
def standing (p : ℝ × ℝ × ℝ) : Space := ofCoords3 (standUp p)

theorem hasFDerivAt_standing (p : ℝ × ℝ × ℝ) :
    HasFDerivAt standing ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).comp standUpLin) p :=
  (ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).hasFDerivAt.comp p (hasFDerivAt_standUp p)

theorem contMDiff_standing : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ standing :=
  contMDiff_iff_contDiff.2 ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).contDiff.comp
    (by unfold standUp; fun_prop))

theorem injective_standing : Function.Injective standing := fun p q h => by
  have h' := injective_ofCoords3 h
  simp [standUp] at h'
  exact Prod.ext h'.2.1 (Prod.ext h'.2.2 h'.1)

theorem preserves_standing (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) standing p := by
  refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
    (preservesAt_space_of_det3_pos (f := standUp) (q := p) ?_)
    (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
    ((hasFDerivAt_standUp p).differentiableAt.mdifferentiableAt)
  rw [(hasFDerivAt_standUp p).fderiv]
  norm_num [standUpLin, det3]

/-- The standing circle as a ribbon graph of space, framed by the first axis. -/
def standingLoop (X : C) : InManifold C (Manifold.Orientation.euclidean 3) :=
  (InManifold.Drawing.mk (Diagram.roundAnnulus X true) univ standing isOpen_univ (subset_univ _)
    contMDiff_standing.contMDiffOn injective_standing.injOn fun p _ => preserves_standing p).graph

theorem standing_roundStrand (s : ℝ) :
    standing (roundStrand s) = circ (2 * Real.pi * s) := by
  rw [standing, ofCoords3_apply]
  ext i
  fin_cases i <;> simp [standUp, roundStrand, circ] <;> ring

theorem mfderiv_standing (p v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) standing p v = ofCoords3 (standUpLin v) := by
  rw [mfderiv_eq_fderiv, (hasFDerivAt_standing p).fderiv]
  rfl

theorem ofCoords3_deriv (s : ℝ) :
    ofCoords3 (standUpLin (deriv roundStrand s)) = (2 * Real.pi) • circVel (2 * Real.pi * s) := by
  rw [deriv_roundStrand, ofCoords3_apply]
  ext i
  fin_cases i <;> simp [standUpLin, circVel] <;> ring

theorem ofCoords3_frame : ofCoords3 (standUpLin (0, 0, 1)) = (4 : ℝ) • axis := by
  rw [ofCoords3_apply]
  ext i
  fin_cases i <;> simp [standUpLin, axis]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Coloured points of space with equal parts are equal. -/
theorem sigma_eq {p p' u u' v v' : Space} {X : C} (hp : p = p') (hu : u = u') (hv : v = v') :
    (⟨p, u, v, X⟩ : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨p', u', v', X⟩ := by
  subst hp hu hv
  rfl

/-- The strands of the standing circle. -/
theorem mem_strands_standingLoop {X : C}
    {z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} :
    z ∈ (standingLoop X).strands ↔ ∃ θ : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨circ θ, a • circVel θ, b • axis + c • circVel θ, X⟩ := by
  constructor
  · rintro ⟨_, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨2 * Real.pi * s, a * (2 * Real.pi), by positivity, 4 * b, by positivity,
      c * (2 * Real.pi), ?_⟩
    refine sigma_eq (standing_roundStrand s) ((mfderiv_standing (roundStrand s)
        ((a * outward true) • deriv roundStrand s)).trans ?_)
      ((mfderiv_standing (roundStrand s) (b • (0, 0, 1) + c • deriv roundStrand s)).trans ?_)
    · rw [map_smul, map_smul, ofCoords3_deriv]
      simp [outward, smul_smul]
      rfl
    · rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, ofCoords3_deriv,
        ofCoords3_frame]
      simp [smul_smul, mul_comm b 4]
      rfl
  · rintro ⟨θ, a, ha, b, hb, c, rfl⟩
    let s := Int.fract (θ / (2 * Real.pi))
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hθ : θ = 2 * Real.pi * s + (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
      simp only [s, Int.fract]
      field_simp
      ring
    have h1 : circ θ = circ (2 * Real.pi * s) := by
      rw [hθ]
      simp only [circ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have h2 : circVel θ = circVel (2 * Real.pi * s) := by
      rw [hθ]
      simp only [circVel, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    refine ⟨_, ⟨(⟨0, Nat.one_pos⟩ : Fin 1), s, hs, a / (2 * Real.pi), by positivity, b / 4,
      by positivity, c / (2 * Real.pi), rfl⟩, sigma_eq ((standing_roundStrand s).trans h1.symm)
      ((mfderiv_standing (roundStrand s)
        ((a / (2 * Real.pi) * outward true) • deriv roundStrand s)).trans ?_)
      ((mfderiv_standing (roundStrand s)
        ((b / 4) • (0, 0, 1) + (c / (2 * Real.pi)) • deriv roundStrand s)).trans ?_)⟩
    · rw [map_smul, map_smul, ofCoords3_deriv, h2]
      simp [outward, smul_smul, Real.pi_ne_zero]
      rfl
    · rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, ofCoords3_deriv,
        ofCoords3_frame, h2]
      simp [smul_smul, Real.pi_ne_zero]
      rfl

theorem coupons_standingLoop (X : C) : (standingLoop X).coupons = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro w ⟨_, ⟨c, -⟩, -⟩
  exact c.elim0

/-- The standing circle is a bundle of two opposite strands at height zero. -/
theorem isStraightBundle_standingLoop (X : C) :
    IsStraightBundle (standingLoop X) [(X, false), (X, true)] univ 6 0 0 := by
  refine ⟨fun z hz _ h0 => ?_, fun j h hh => ?_, fun w hw => ?_⟩
  · obtain ⟨θ, a, ha, b, hb, c, rfl⟩ := mem_strands_standingLoop.1 hz
    have hsin : Real.sin θ = 0 := le_antisymm (by simpa [circ] using h0.2)
      (by simpa [circ] using h0.1)
    rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with hcos | hcos
    · refine ⟨⟨1, by simp⟩, by simp [circ], ?_, rfl, ⟨a, ha, ?_⟩, b, hb, c, ?_⟩
      · show circ θ 1 = bundleLane 6 2 1
        simp [circ, hcos, lanes.2.2]
      · show (a • circVel θ : Space) = _
        ext i
        fin_cases i <;> simp [circVel, hsin, hcos, outward]
      · show (b • axis + c • circVel θ : Space) =
          b • EuclideanSpace.single 0 (1 : ℝ) + c • EuclideanSpace.single 2 (1 : ℝ)
        ext i
        fin_cases i <;> simp [circVel, axis, hsin, hcos]
    · refine ⟨⟨0, by simp⟩, by simp [circ], ?_, rfl, ⟨a, ha, ?_⟩, b, hb, -c, ?_⟩
      · show circ θ 1 = bundleLane 6 2 0
        simp [circ, hcos, lanes.2.1]
      · show (a • circVel θ : Space) = _
        ext i
        fin_cases i <;> simp [circVel, hsin, hcos, outward]
      · show (b • axis + c • circVel θ : Space) =
          b • EuclideanSpace.single 0 (1 : ℝ) + (-c) • EuclideanSpace.single 2 (1 : ℝ)
        ext i
        fin_cases i <;> simp [circVel, axis, hsin, hcos]
  · obtain rfl : h = 0 := le_antisymm hh.2 hh.1
    refine ⟨⟨circ (if (j : ℕ) = 0 then Real.pi else 0),
      circVel (if (j : ℕ) = 0 then Real.pi else 0), axis, X⟩, mem_strands_standingLoop.2
        ⟨if (j : ℕ) = 0 then Real.pi else 0, 1, one_pos, 1, one_pos, 0, ?_⟩, ?_⟩
    · simp
    · obtain ⟨j, hj⟩ := j
      have hj' : j < 2 := hj
      interval_cases j <;> ext i <;> fin_cases i <;> norm_num [circ, bundleLane]
  · rw [coupons_standingLoop] at hw
    exact hw.elim

/-- It is no bundle of two parallel strands. -/
theorem not_isStraightBundle_parallel (X : C) :
    ¬ IsStraightBundle (standingLoop X) [(X, true), (X, true)] univ 6 0 0 := by
  intro h
  obtain ⟨j, -, -, -, ⟨x, hx, he⟩, -⟩ := h.1 ⟨circ Real.pi, circVel Real.pi, axis, X⟩
    (mem_strands_standingLoop.2 ⟨Real.pi, 1, one_pos, 1, one_pos, 0, by simp⟩)
    (mem_univ _) (by simp [circ])
  have h2 := congrArg (fun v : Space => v 2) he
  obtain ⟨j, hj⟩ := j
  have hj' : j < 2 := hj
  interval_cases j <;> simp [circVel, outward] at h2 <;> linarith

/-- It is no bundle at heights where it is not straight. -/
theorem not_isStraightBundle_high (X : C) :
    ¬ IsStraightBundle (standingLoop X) [(X, false), (X, true)] univ 6 0 (1 / 2) := by
  intro h
  obtain ⟨z, hz, he⟩ := h.2.1 ⟨1, by simp⟩ (1 / 2) ⟨by norm_num, le_rfl⟩
  obtain ⟨θ, _, -, _, -, _, hθ⟩ := mem_strands_standingLoop.1 hz
  rw [hθ] at he
  have h1 := congrArg (fun v : Space => v 1) he
  have h2 := congrArg (fun v : Space => v 2) he
  simp [circ, bundleLane] at h1 h2
  norm_num at h1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The empty graph is a bundle only without strands. -/
theorem isStraightBundle_void (s : List (C × Bool)) :
    IsStraightBundle (InManifold.void (C := C) (Manifold.Orientation.euclidean 3)) s univ 1 0 1 ↔
      s = [] :=
  isStraightBundle_void_iff s univ 1 zero_le_one

/-! ### Unions with framed links -/

theorem hasDerivAt_circ (t : ℝ) : HasDerivAt circ (circVel t) t := by
  have h : circ = fun t => ofCoords3 (0, Real.cos t, Real.sin t) := funext fun t => by
    rw [ofCoords3_apply]; rfl
  rw [h]
  refine ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)))).congr_deriv ?_
  rw [ofCoords3_apply]
  rfl

/-- The standing unknot, framed by the first axis. -/
def standingKnot : Knot.FramedLink Space 1 where
  toFun _ := circ
  contMDiff' _ := contMDiff_iff_contDiff.2 <| contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [circ] <;> fun_prop
  periodic' _ t := by simp [circ]
  mfderiv_ne_zero' _ t h := by
    have h1 := congrArg (fun D : ℝ →L[ℝ] Space => D 1) h
    have h1' : circVel t = 0 := by
      have h3 : fderiv ℝ circ t 1 = 0 := by rw [← mfderiv_eq_fderiv]; exact h1
      rwa [(hasDerivAt_circ t).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] at h3
    have h2 := congrArg (fun v : Space => v 1 ^ 2 + v 2 ^ 2) h1'
    simp [circVel, Real.sin_sq_add_cos_sq] at h2
  injective' i j s t h := by
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp [circ] at h1 h2
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h1 h2)
    exact ⟨Subsingleton.elim i j, k, by rw [hk]; ring⟩
  framing _ _ := axis
  contDiff_framing' _ := contDiff_const
  periodic_framing' _ _ := rfl
  not_tangent' _ t c h := by
    have h0 := congrArg (fun v : Space => v 0) h
    rw [(hasDerivAt_circ t).deriv] at h0
    simp [axis, circVel] at h0

/-- The union of the empty graph with the standing unknot is the standing circle. -/
theorem isUnionWithLink_standing (X : C) :
    IsUnionWithLink (InManifold.void (C := C) (Manifold.Orientation.euclidean 3)) standingKnot
      (fun _ => X) (standingLoop X) := by
  refine ⟨fun i t => by simp [InManifold.void_support], coupons_standingLoop X, ?_⟩
  ext z
  rw [mem_strands_standingLoop]
  simp only [InManifold.void, empty_union, mem_ofPred_eq, standingKnot]
  constructor
  · rintro ⟨θ, a, ha, b, hb, c, rfl⟩
    exact ⟨0, θ, a, ha, b, hb, c, by rw [(hasDerivAt_circ θ).deriv]⟩
  · rintro ⟨i, t, a, ha, b, hb, c, rfl⟩
    exact ⟨t, a, ha, b, hb, c, by rw [(hasDerivAt_circ t).deriv]⟩

/-- The empty graph is no union with the unknot, and the link must miss the graph. -/
theorem not_isUnionWithLink (X : C) :
    ¬ IsUnionWithLink (InManifold.void (C := C) (Manifold.Orientation.euclidean 3)) standingKnot
        (fun _ => X) (InManifold.void _) ∧
      ¬ IsUnionWithLink (standingLoop X) standingKnot (fun _ => X) (standingLoop X) := by
  refine ⟨fun h => ?_, fun h => h.1 0 0 ?_⟩
  · exact ((Set.ext_iff.1 h.2.2) ⟨circ 0, _, _, X⟩).2
      (.inr ⟨0, 0, 1, one_pos, 1, one_pos, 0, rfl⟩)
  · rw [InManifold.support_eq_figure]
    exact .inl ⟨⟨circ 0, circVel 0, axis, X⟩,
      mem_strands_standingLoop.2 ⟨0, 1, one_pos, 1, one_pos, 0, by simp⟩, rfl⟩

/-- The union with a link without components is the graph itself. -/
theorem isUnionWithLink_none (T U : InManifold C (Manifold.Orientation.euclidean 3))
    (L : Knot.FramedLink Space 0) (c : Fin 0 → C) :
    IsUnionWithLink T L c U ↔ U.strands = T.strands ∧ U.coupons = T.coupons :=
  isUnionWithLink_zero_iff T U L c

/-! ### Images -/

/-- Every graph is its image under the identity, and the empty graph under every map. -/
theorem isImageUnder_id_void (T : InManifold C (Manifold.Orientation.euclidean 3))
    (f : Space → Space) :
    IsImageUnder id T T ∧ IsImageUnder f (InManifold.void (C := C) _) (InManifold.void _) := by
  refine ⟨⟨?_, ?_⟩, isImageUnder_void f⟩
  · simp [mfderiv_id]
  · simp

/-- An image has a strand over the image of every point of a strand. -/
theorem image_point {f : Space → Space} {T T' : InManifold C (Manifold.Orientation.euclidean 3)}
    (h : IsImageUnder f T T') {z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ T.strands) : ∃ z' ∈ T'.strands, z'.1 = f z.1 := by
  exact ⟨_, h.1.ge ⟨z, hz, rfl⟩, rfl⟩

/-- A translation of the standing circle out of its plane is not the circle. -/
theorem not_isImageUnder_translate (X : C) :
    ¬ IsImageUnder (fun p => p + axis) (standingLoop X) (standingLoop X) := by
  intro h
  obtain ⟨z, hz, he⟩ := h.1.le (mem_strands_standingLoop.2
    ⟨0, 1, one_pos, 1, one_pos, 0, rfl⟩)
  obtain ⟨θ, _, -, _, -, _, hθ⟩ := mem_strands_standingLoop.1 hz
  rw [hθ] at he
  have h0 := congrArg (fun w : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
    w.1 0) he
  simp [circ, axis] at h0

/-- An image is unique. -/
theorem image_unique {f : Space → Space}
    {T T' T'' : InManifold C (Manifold.Orientation.euclidean 3)} (h' : IsImageUnder f T T')
    (h'' : IsImageUnder f T T'') : T' = T'' :=
  InManifold.ext_figure (Prod.ext (h'.1.trans h''.1.symm) (h'.2.trans h''.2.symm))

/-- The chart shrinks the standing circle: its image passes through `(0, 3/4, 0)` upwards with
the velocity `(0, 0, 2/3)`, faced by `(3/4, 0, 0)`. -/
theorem exists_chart_image (X : C) :
    ∃ T', IsImageUnder modelChart (standingLoop X) T' ∧
      (⟨!₂[0, 3 / 4, 0], (!₂[0, 0, 2 / 3] : Space), (!₂[3 / 4, 0, 0] : Space), X⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T'.strands := by
  obtain ⟨T', hT, -⟩ := exists_isImageUnder_modelChart (standingLoop X)
  refine ⟨T', hT, hT.1.ge ⟨⟨circ 0, circVel 0, axis, X⟩,
    mem_strands_standingLoop.2 ⟨0, 1, one_pos, 1, one_pos, 0, by simp⟩, ?_⟩⟩
  have hd : ∀ p v : Space, mfderiv (𝓡 3) (𝓡 3) modelChart p v = modelChart v := fun p v => by
    rw [mfderiv_eq_fderiv, show modelChart = ⇑modelChartEquiv from rfl,
      ContinuousLinearEquiv.fderiv]
    rfl
  refine sigma_eq ?_ ((hd _ _).trans ?_) ((hd _ _).trans ?_) <;>
    refine PiLp.ext fun i => ?_ <;> fin_cases i <;>
    norm_num [modelChart, circ, circVel, axis, Matrix.cons_val_two]

/-- The reflection in the plane of the standing circle fixes its points and turns its framing
over, so the circle is not its own image. -/
theorem not_isImageUnder_reflect (X : C) :
    ¬ IsImageUnder (fun p => !₂[-p 0, p 1, p 2]) (uprightLoop 1 one_pos X)
      (uprightLoop 1 one_pos X) :=
  not_isImageUnder_reflection X

/-- A coupon is not lost: the empty graph is no image of a graph with a coupon. -/
theorem not_isImageUnder_coupon (f : Space → Space) :
    ¬ IsImageUnder f (couponGraph C) (InManifold.void _) := by
  intro h
  obtain ⟨w, hw, -⟩ := exists_coupon_couponGraph C
  exact (h.2.ge ⟨w, hw, rfl⟩ : _ ∈ (∅ : Set _))

/-- A coupon moves with the map: translated out of the cube it is not the same coupon. -/
theorem not_isImageUnder_coupon_moved :
    ¬ IsImageUnder (fun p => p + !₂[3, 0, 0]) (couponGraph C) (couponGraph C) := by
  intro h
  obtain ⟨w, hw, q, hq⟩ := exists_coupon_couponGraph C
  have := abs_lt_one_of_mem_coupon_couponGraph C (h.2.ge ⟨w, hw, rfl⟩) q 0
  norm_num [hq] at this

/-- The flattened standing circle is the image of the circle, and is a bundle of two opposite
strands at all the heights between `-1/4` and `1/4`. -/
theorem isStraightBundle_flattened (X : C) :
    ∃ T : InManifold C (Manifold.Orientation.euclidean 3),
      IsImageUnder flatten (uprightLoop 1 one_pos X) T ∧
        IsStraightBundle T [(X, false), (X, true)] univ 6 (-(1 / 4)) (1 / 4) :=
  exists_bundle_flatten X

/-- A coupon at height zero is no bundle, not even without strands. -/
theorem not_isStraightBundle_coupon :
    ¬ IsStraightBundle (couponGraph C) [] univ 1 0 0 := by
  intro h
  obtain ⟨w, hw, q, hq⟩ := exists_coupon_couponGraph C
  exact h.2.2 w hw q ⟨mem_univ _, by simp [hq]⟩

/-! ### Encircling pictures -/

/-- The affine map of the cube onto the model cube, in coordinates. -/
def onto (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (2 * p.1 - 1, 2 * p.2.1 - 1, 2 * p.2.2 - 1)

theorem preserves_onto (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (fun q => ofCoords3 (onto q)) p := by
  have hd : HasFDerivAt onto ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
    have h : onto = fun q => ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q + (-1, -1, -1) := by
      funext q
      simp [onto, sub_eq_add_neg, Prod.ext_iff]
    rw [h]
    exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.add_const _
  refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
    (preservesAt_space_of_det3_pos (f := onto) (q := p) ?_)
    (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
    (hd.differentiableAt.mdifferentiableAt)
  rw [hd.fderiv]
  norm_num [det3]

/-- A circle without strands through it is pictured, for either orientation. -/
theorem exists_isEncirclingPicture (o : Bool) (U : C) :
    ∃ S, IsEncirclingPicture o U []
      (InManifold.void (C := C) (Manifold.Orientation.euclidean 3)) S := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (encirclingTangle o U FreeMonoidalCategory.unit)
  have hinj : Function.Injective fun q => ofCoords3 (onto q) := fun p q h => by
    have h' := injective_ofCoords3 h
    simp [onto] at h'
    exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun q => ofCoords3 (onto q) :=
    contMDiff_iff_contDiff.2 ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] Space).contDiff.comp
      (by unfold onto; fun_prop))
  let S : InManifold C (Manifold.Orientation.euclidean 3) :=
    (InManifold.Drawing.mk E univ (fun q => ofCoords3 (onto q)) isOpen_univ (subset_univ _)
      hsmooth.contMDiffOn hinj.injOn fun p _ => preserves_onto p).graph
  have hmap : (fun q => ofCoords3 (onto q)) =
      cubeToModel fun y => 2 * y - 1 :=
    funext fun p => by rw [ofCoords3_apply]; rfl
  have hopen : ∀ q ∈ openCube, ∀ i, |ofCoords3 (onto q) i| < 1 := by
    rintro q ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ i
    rw [ofCoords3_apply, abs_lt]
    fin_cases i <;> simp [onto] <;> constructor <;> linarith
  have hsub : S.support ⊆ openModelCube := by
    rw [show S.support = _ from InManifold.Drawing.support_graph _]
    rintro _ ⟨q, hq, rfl⟩
    exact hopen q (support_subset_openCube_of_pts_eq_empty E rfl rfl hq)
  have hfst : ∀ z ∈ S.strands, z.1 ∈ S.support := fun z hz => by
    rw [InManifold.support_eq_figure]
    exact .inl ⟨z, hz, rfl⟩
  have hsnd : ∀ w ∈ S.coupons, range w.1 ⊆ S.support := fun w hw => by
    rw [InManifold.support_eq_figure]
    exact fun x hx => .inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)
  refine ⟨S, (isStraightBundle_void_iff [] _ 1 (by norm_num)).2 rfl,
    ⟨InManifold.void _, isImageUnder_void _, ?_⟩,
    fun y => 2 * y - 1, _, E, E, rfl, by fun_prop, fun y => ?_, by norm_num, by norm_num,
    .refl _, hE, ?_⟩
  · refine Prod.ext (Set.ext fun z => ⟨fun h => absurd (hsub (hfst z h.1)) h.2, fun h => h.1.elim⟩)
      (Set.ext fun w => ⟨fun h => ?_, fun h => h.1.elim⟩)
    obtain ⟨x, hx, hx'⟩ := h.2
    exact absurd (hsub (hsnd w h.1 hx)) hx'
  · have : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul 2).sub_const 1
    rw [this.deriv]
    norm_num
  · rw [← hmap]
    refine Prod.ext (Set.ext fun z => ⟨And.left, fun h => ⟨h, fun i => ?_⟩⟩)
      (Set.ext fun w => ⟨And.left, fun h => ⟨h, w.1 ⟨(0, 0), by simp [unitSquare]⟩,
        mem_range_self _, fun i => ?_⟩⟩)
    · exact (hsub (hfst z h) i).le
    · exact (hsub (hsnd w h (mem_range_self _)) i).le

/-- A bundle of one strand with a circle round it is pictured, for either orientation. -/
theorem exists_isEncirclingPicture_one (o : Bool) (U X : C) :
    ∃ R S : InManifold C (Manifold.Orientation.euclidean 3),
      IsEncirclingPicture o U [(X, true)] R S :=
  exists_isEncirclingPicture_strand o U X

/-- Strands through the circle must enter the model cube. -/
theorem not_isEncirclingPicture_void (o : Bool) (U : C) (e : C × Bool) :
    ¬ IsEncirclingPicture o U [e] (InManifold.void (C := C) (Manifold.Orientation.euclidean 3))
      (InManifold.void _) := by
  rintro ⟨-, -, g, A, E, E', rfl, -, -, -, -, -, -, h⟩
  obtain ⟨b, -, hb⟩ := E.boundary_covered false
    (Boundary.movePt Block.lHalf ((1 / 2, 1 / 2), (1, 0), e.1, e.2))
    (Or.inl ⟨_, rfl, rfl⟩)
  have hmem : (E.strand b.1 (level b.2), (1 * outward (E.graph.dir b.1)) •
      deriv (E.strand b.1) (level b.2),
      (1 : ℝ) • E.framing b.1 (level b.2) + (0 : ℝ) • deriv (E.strand b.1) (level b.2),
      E.colouring.ribbon b.1) ∈ E.figure.1 :=
    ⟨b.1, level b.2, by rcases b.2 with _ | _ <;> simp [level], 1, one_pos, 1, one_pos, 0, rfl⟩
  exact ((Set.ext_iff.1 (congrArg Prod.fst h)) _).2 ⟨_, hmem, rfl⟩ |>.1

open TensorCat TensorCat.Pointed in
/-- Value: a circle round no strand has the dimension as its value, so it carries no full
twist. -/
theorem circle_untwisted (o : Bool) :
    scalar (RibbonDiagramB.eval octalTwist
      (encirclingTangle o (octalObject 1) FreeMonoidalCategory.unit)) = 1 :=
  scalar_eval_encirclingTangle_unit o

open TensorCat TensorCat.Pointed in
/-- Value: round one strand the counterclockwise circle links it as the double braiding does for
an upward strand and as its inverse does for a downward one, and the clockwise circle oppositely. -/
theorem circle_linking (o up : Bool) :
    scalar (RibbonDiagramB.eval octalTwist
      (encirclingTangle o (octalObject 1) (FreeMonoidalCategory.of (octalObject 1, up)))) =
      if o = up then 4 else 13 :=
  scalar_eval_encirclingTangle_strand o up

/-- Non-example: a loop in the box is not a bundle without strands, so it has no picture as one,
although the chart takes it into the cube. -/
theorem not_isEncirclingPicture_loop (o : Bool) (U X : C)
    {S : InManifold C (Manifold.Orientation.euclidean 3)} :
    ¬ IsEncirclingPicture o U [] (uprightLoop (5 / 4) (by norm_num) X) S := fun h => by
  obtain ⟨z, hz, hz1, -⟩ := exists_strand_uprightLoop (by norm_num : (0 : ℝ) < 5 / 4) X (θ := 0)
    ⟨le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨j, -⟩ := h.1.1 z hz (by rw [hz1]; norm_num) (by rw [hz1]; norm_num [Matrix.cons_val_two])
  exact j.elim0

/-- Without strands through the circle the graph has no strand in the whole box that the chart
takes onto the cube. -/
theorem picture_box (o : Bool) (U : C) {R S : InManifold C (Manifold.Orientation.euclidean 3)}
    (h : IsEncirclingPicture o U [] R S)
    {z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ R.strands)
    (hx : |z.1 0| ≤ 4 / 3) (hy : |z.1 1| ≤ 4 / 3) (hh : |z.1 2| ≤ 3 / 2) : False := by
  obtain ⟨j, -⟩ := h.1.1 z hz ⟨abs_le.1 hx, abs_le.1 hy⟩ (abs_le.1 hh)
  exact j.elim0

/-- A picture keeps what the chart takes outside the cube: of the loop of radius `3`, which misses
the box, it passes through `(0, 9/4, 0)` with the colour of the loop. -/
theorem picture_point (o : Bool) (U X : C) {s : List (C × Bool)}
    {S : InManifold C (Manifold.Orientation.euclidean 3)}
    (h : IsEncirclingPicture o U s (uprightLoop 3 three_pos X) S) :
    ∃ z ∈ S.strands, z.1 = !₂[0, 9 / 4, 0] ∧ z.2.2.2 = X := by
  obtain ⟨z, hz, hz1, hzX⟩ := exists_strand_uprightLoop three_pos X (θ := 0)
    ⟨le_rfl, Real.two_pi_pos.le⟩
  have hp : modelChart z.1 = (!₂[0, 9 / 4, 0] : Space) := by
    rw [hz1]
    ext i
    fin_cases i <;> norm_num [modelChart, Matrix.cons_val_two]
  obtain ⟨z', hz', h1, h2⟩ := h.exists_strand hz fun hin => by
    have := hin 1
    rw [hp] at this
    norm_num at this
  exact ⟨z', hz', h1.trans hp, h2.trans hzX⟩

/-- Non-example: a picture of the loop of radius `3` does not lie in the open cube. -/
theorem not_isEncirclingPicture_inside (o : Bool) (U X : C)
    {S : InManifold C (Manifold.Orientation.euclidean 3)} (hS : S.support ⊆ openModelCube) :
    ¬ IsEncirclingPicture o U [] (uprightLoop 3 three_pos X) S := fun h => by
  obtain ⟨z, hz, hz1, -⟩ := picture_point o U X h
  have := hS (show z.1 ∈ S.support by
    rw [InManifold.support_eq_figure]
    exact .inl ⟨z, hz, rfl⟩) 1
  rw [hz1] at this
  norm_num at this

open TensorCat TensorCat.Pointed in
/-- Value: however the part of a picture in the cube is drawn, a counterclockwise circle links an
upward strand as the double braiding does and a downward one as its inverse, and a clockwise circle
oppositely. -/
theorem picture_linking (o up : Bool)
    {R S : InManifold (Pointed octalBicharacter) (Manifold.Orientation.euclidean 3)}
    (h : IsEncirclingPicture o (octalObject 1) [(octalObject 1, up)] R S) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (h0 : g 0 = -1) (h1 : g 1 = 1)
    {X : FreeMonoidalCategory (Pointed octalBicharacter × Bool)}
    (hX : X = (FreeMonoidalCategory.of (octalObject 1, up)).tensor FreeMonoidalCategory.unit)
    (T : RibbonDiagramB (Pointed octalBicharacter) X X)
    {E E' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary X)}
    (hE : E.IsDeformableTo E') (hE' : E'.figure = T.figure)
    (hS : ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
      Figure.image (𝓡 3) (cubeToModel g) E.figure) :
    scalar (RibbonDiagramB.eval octalTwist T) = if o = up then 4 else 13 := by
  subst hX
  exact (congrArg scalar (h.eval_eq_of_isDeformableTo isRibbon_octalTwist hg hg' h0 h1 rfl T hE hE'
    hS)).trans (scalar_eval_encirclingTangle_row o up)

open TensorCat TensorCat.Pointed in
/-- Value: without strands the part of a picture in the cube has the dimension of the circle as its
value, however it is drawn, so the circle carries no full twist. -/
theorem picture_untwisted (o : Bool)
    {R S : InManifold (Pointed octalBicharacter) (Manifold.Orientation.euclidean 3)}
    (h : IsEncirclingPicture o (octalObject 1) [] R S) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (h0 : g 0 = -1) (h1 : g 1 = 1)
    (T : RibbonDiagramB (Pointed octalBicharacter) FreeMonoidalCategory.unit
      FreeMonoidalCategory.unit)
    {E E' : Diagram (Boundary.empty : Boundary (Pointed octalBicharacter)) Boundary.empty}
    (hE : E.IsDeformableTo E') (hE' : E'.figure = T.figure)
    (hS : ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
      Figure.image (𝓡 3) (cubeToModel g) E.figure) :
    scalar (RibbonDiagramB.eval octalTwist T) = 1 :=
  (congrArg scalar (h.eval_eq_of_isDeformableTo isRibbon_octalTwist hg hg' h0 h1 rfl T hE hE'
    hS)).trans (circle_untwisted o)

open TensorCat TensorCat.Pointed in
/-- The direction of the circle is seen in a picture: none is that of a strand in a counterclockwise
circle and also that of a strand in a clockwise one. -/
theorem not_isEncirclingPicture_both (up : Bool)
    {R R' S : InManifold (Pointed octalBicharacter) (Manifold.Orientation.euclidean 3)}
    (h : IsEncirclingPicture true (octalObject 1) [(octalObject 1, up)] R S) :
    ¬ IsEncirclingPicture false (octalObject 1) [(octalObject 1, up)] R' S := by
  rintro ⟨-, -, g, X, E, E', rfl, hg, hg', h0, h1, hE, hE', hS⟩
  have e := (picture_linking true up h hg hg' h0 h1 rfl _ hE hE' hS).symm.trans
    (scalar_eval_encirclingTangle_row false up)
  revert e
  cases up <;> decide

open TensorCat TensorCat.Pointed in
/-- Value: an upward strand has a picture with a circle round it whose part in the cube has the
value of the double braiding for a counterclockwise circle and of its inverse for a clockwise
one. -/
theorem exists_picture_linking (o : Bool) :
    ∃ R S : InManifold (Pointed octalBicharacter) (Manifold.Orientation.euclidean 3),
      IsEncirclingPicture o (octalObject 1) [(octalObject 1, true)] R S ∧
      ∃ (g : ℝ → ℝ) (X : FreeMonoidalCategory (Pointed octalBicharacter × Bool))
        (T : RibbonDiagramB (Pointed octalBicharacter) X X)
        (E E' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary X)),
        X = (FreeMonoidalCategory.of (octalObject 1, true)).tensor FreeMonoidalCategory.unit ∧
        ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = -1 ∧ g 1 = 1 ∧
        E.IsDeformableTo E' ∧ E'.figure = T.figure ∧
        ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
          Figure.image (𝓡 3) (cubeToModel g) E.figure ∧
        scalar (RibbonDiagramB.eval octalTwist T) = if o then 4 else 13 := by
  obtain ⟨R, S, h⟩ := exists_isEncirclingPicture_one o (octalObject 1) (octalObject 1)
  obtain ⟨-, -, g, X, E, E', rfl, hg, hd, h0, h1, hE, hE', hS⟩ := id h
  refine ⟨R, S, h, g, _, _, E, E', rfl, hg, hd, h0, h1, hE, hE', hS, ?_⟩
  exact (scalar_eval_encirclingTangle_row o true).trans (by cases o <;> rfl)

open TensorCat TensorCat.Pointed in
/-- Value: a circle round no strand has a picture whose part in the cube has the dimension of the
circle as its value, so the circle has framing zero. -/
theorem exists_picture_untwisted (o : Bool) :
    ∃ S : InManifold (Pointed octalBicharacter) (Manifold.Orientation.euclidean 3),
      IsEncirclingPicture o (octalObject 1) [] (InManifold.void _) S ∧
      ∃ (g : ℝ → ℝ) (X : FreeMonoidalCategory (Pointed octalBicharacter × Bool))
        (T : RibbonDiagramB (Pointed octalBicharacter) X X)
        (E E' : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary X)),
        X = FreeMonoidalCategory.unit ∧ ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = -1 ∧
        g 1 = 1 ∧ E.IsDeformableTo E' ∧ E'.figure = T.figure ∧
        ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
          Figure.image (𝓡 3) (cubeToModel g) E.figure ∧
        scalar (RibbonDiagramB.eval octalTwist T) = 1 := by
  obtain ⟨S, h⟩ := exists_isEncirclingPicture o (octalObject 1)
  obtain ⟨-, -, g, X, E, E', rfl, hg, hd, h0, h1, hE, hE', hS⟩ := id h
  exact ⟨S, h, g, _, _, E, E', rfl, hg, hd, h0, h1, hE, hE', hS, circle_untwisted o⟩

end Export.TwistWallTest

end
