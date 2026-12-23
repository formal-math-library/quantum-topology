/-
A cobordism of the construction on the disc with one boundary field.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Witnesses.DiscDouble
import Canon.DefectTQFT.FRS.Witnesses.OneFieldFilling.Drawing
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The filling of the disc with one boundary field

The unit ball is the connecting manifold of the disc with one boundary field, read through the
twist, which fixes the sphere.  It carries the drawing of `DefectTQFT.FRS.SpiralDisc.network`.

## Main definitions

* `DefectTQFT.FRS.SpiralFilling.double M U ψ`: the double, a sphere with one mark.
* `DefectTQFT.FRS.SpiralFilling.filling B M U ψ`: the ball with the ribbon graph.

## Main results

* `DefectTQFT.FRS.SpiralFilling.isFRSCobordism_filling`: it is a cobordism of the construction.
-/

open CategoryTheory MonoidalCategory MonObj Module Manifold BordismB DGGPR Set Filter
open DefectTQFT.RoundSphere AlgebraicTopology
open RibbonGraphB hiding arc
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SpiralFilling

open DiscWitness
open SpiralDisc (Plane arc square toDisc)

/-! ### The ball seen over the disc -/

theorem toSpace_injective : Function.Injective toSpace := fun p q h => by
  simp only [toSpace, Prod.mk.injEq] at h
  refine Prod.ext (ClosedBall.ext (PiLp.ext fun i => ?_)) h.2.2
  fin_cases i
  · exact h.1
  · exact h.2.1

theorem norm_untwist_le (B : CGP.UnitBall.Model) (w : B.W.carrier) :
    ‖(!₂[(untwist (B.ι w)).1, (untwist (B.ι w)).2.1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by
  have h : sqLength (untwist (B.ι w)) ≤ 1 := by
    rw [sqLength_untwist]
    have := mem_range_self (f := B.ι) w
    rwa [B.isSpaceModel.2.2.1] at this
  simp only [sqLength] at h
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (untwist (B.ι w)).2.2]

/-- The twisted model of the ball in the solid cylinder over the disc. -/
def connect (B : CGP.UnitBall.Model) (w : B.W.carrier) : Disc × ℝ :=
  (ClosedBall.mk !₂[(untwist (B.ι w)).1, (untwist (B.ι w)).2.1] (norm_untwist_le B w),
    (untwist (B.ι w)).2.2)

theorem toSpace_connect (B : CGP.UnitBall.Model) (w : B.W.carrier) :
    toSpace (connect B w) = untwist (B.ι w) := by
  simp [toSpace, connect]

theorem contMDiff_connect (B : CGP.UnitBall.Model) :
    ContMDiff (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (connect B) := by
  have h := contDiff_untwist.contMDiff.comp B.isSpaceModel.1
  refine (ClosedBall.contMDiff_mk ?_ (norm_untwist_le B)).prodMk ?_
  · exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])).contDiff
        |>.contMDiff.comp h |>.congr fun w => by ext i; fin_cases i <;> simp
  · exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff.comp h :)

theorem connect_injective (B : CGP.UnitBall.Model) : Function.Injective (connect B) :=
  fun v w h => B.isSpaceModel.2.1 (by
    rw [← twist_untwist (B.ι v), ← twist_untwist (B.ι w), ← toSpace_connect, ← toSpace_connect, h])

theorem preservesAt_of_det3 {f : Space → Space} {p : Space}
    (h : 0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0)) (fderiv ℝ f p (0, 0, 1))) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, Space) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Space) spaceOrientation) f p := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun i => mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) f p
      ((Module.Basis.ofEquivFun spaceCoord) i)) =
      fun i => fderiv ℝ f p ((Module.Basis.ofEquivFun spaceCoord) i) := by
    funext i
    rw [mfderiv_eq_fderiv]
    rfl
  have hd := CGP.UnitBall.det_spaceCoord_eq_det3 fun i =>
    fderiv ℝ f p ((Module.Basis.ofEquivFun spaceCoord) i)
  rw [CGP.UnitBall.ofEquivFun_spaceCoord_apply.1, CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.1,
    CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.2] at hd
  refine lt_of_lt_of_eq h ?_
  exact hd.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

theorem preserves_connect (B : CGP.UnitBall.Model) :
    B.W.orientation.Preserves ((ClosedBall.orientation 2).prod realLine) (connect B) := by
  intro w
  refine Manifold.Orientation.PreservesAt.of_comp_left (preserves_toSpace (connect B w)) ?_
    ?_ ((contMDiff_connect B w).mdifferentiableAt (by simp))
  · have e : toSpace ∘ connect B = untwist ∘ B.ι := funext (toSpace_connect B)
    rw [e]
    exact Manifold.Orientation.PreservesAt.comp
      (preservesAt_of_det3 (lt_of_lt_of_eq one_pos (det3_fderiv_untwist (B.ι w)).symm))
      (B.isSpaceModel.2.2.2 w)
      ((contDiff_untwist.differentiable (by simp) (B.ι w)).mdifferentiableAt)
      (B.isSpaceModel.1.mdifferentiable (by simp) w)
  · exact (contMDiff_toSpace _).mdifferentiableAt (by simp)

theorem range_connect (B : CGP.UnitBall.Model) :
    range (connect B) = {p : Disc × ℝ | p.2 ^ 2 ≤ discHeight p.1} := by
  ext p
  have hp : ‖p.1.val‖ ^ 2 = p.1.val 0 ^ 2 + p.1.val 1 ^ 2 := SpiralDisc.norm_sq_eq _
  change p ∈ range _ ↔ p.2 ^ 2 ≤ 1 - ‖p.1.val‖ ^ 2
  constructor
  · rintro ⟨w, rfl⟩
    have h : B.ι w ∈ range B.ι := mem_range_self w
    rw [B.isSpaceModel.2.2.1] at h
    have h' : sqLength (toSpace (connect B w)) ≤ 1 := by
      rw [toSpace_connect, sqLength_untwist]
      exact h
    simp only [toSpace, sqLength] at h'
    linarith
  · intro h
    obtain ⟨w, hw⟩ : twist (toSpace p) ∈ range B.ι := by
      rw [B.isSpaceModel.2.2.1]
      show sqLength _ ≤ 1
      rw [sqLength_twist]
      simp only [toSpace, sqLength]
      linarith
    exact ⟨w, toSpace_injective (by rw [toSpace_connect, hw, untwist_twist])⟩

theorem connect_outEnd (B : CGP.UnitBall.Model) (s : S2) :
    connect B (B.W.outEnd s) = discIncl s := by
  refine toSpace_injective ?_
  have hs : sqLength ((s.1 0, s.1 1, s.1 2) : Space) = 1 := by
    have := mem_sphere_zero_iff_norm.1 s.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at this
    simpa [sqLength] using this
  rw [toSpace_connect, B.ι_outEnd, untwist_of_sqLength_eq_one hs]
  simp only [toSpace, discIncl, ContinuousMap.coe_mk, sphereProj, sphereHeight,
    ClosedBall.val_mk, planeProj_apply]
  rfl

/-! ### The chart of the drawing -/

/-- The chart of the drawing. -/
def chart (B : CGP.UnitBall.Model) (q : Space) : B.W.carrier := B.σ (unstraight q)

theorem ι_chart (B : CGP.UnitBall.Model) {q : Space} (hq : q ∈ chartNhd) :
    B.ι (chart B q) = unstraight q :=
  B.ι_σ (le_of_lt (unstraight_mem hq).1)

theorem contMDiffOn_chart (B : CGP.UnitBall.Model) :
    ContMDiffOn 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) ∞ (chart B) chartNhd :=
  B.contMDiffOn_σ.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_unstraight)
    fun _ hq => (unstraight_mem hq).1

theorem injOn_chart (B : CGP.UnitBall.Model) : InjOn (chart B) chartNhd := fun p hp q hq h => by
  rw [← (unstraight_mem hp).2, ← (unstraight_mem hq).2, ← ι_chart B hp, ← ι_chart B hq, h]

theorem preservesAt_chart (B : CGP.UnitBall.Model) {q : Space} (hq : q ∈ chartNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, Space) spaceOrientation).PreservesAt
      B.W.orientation (chart B) q := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hmem : unstraight (straight p) ∈ openBall := by rwa [unstraight_straight hp]
  have hd : DifferentiableAt ℝ unstraight (straight p) :=
    (contDiffOn_unstraight.contDiffAt
      (isOpen_chartNhd.mem_nhds (mem_image_of_mem _ hp))).differentiableAt (by simp)
  have hdet : 0 < det3 (fderiv ℝ unstraight (straight p) (1, 0, 0))
      (fderiv ℝ unstraight (straight p) (0, 1, 0))
      (fderiv ℝ unstraight (straight p) (0, 0, 1)) := by
    have hcomp : ∀ v, fderiv ℝ unstraight (straight p) (fderiv ℝ straight p v) = v := fun v => by
      have he : unstraight ∘ straight =ᶠ[𝓝 p] id := by
        filter_upwards [isOpen_openBall.mem_nhds hp] with x hx
        exact unstraight_straight hx
      have h := fderiv_comp p hd (contDiff_straight.differentiable (by simp) p)
      rw [he.fderiv_eq, fderiv_id] at h
      exact (DFunLike.congr_fun h v).symm
    have h := det3_map (fderiv ℝ unstraight (straight p)) (fderiv ℝ straight p (1, 0, 0))
      (fderiv ℝ straight p (0, 1, 0)) (fderiv ℝ straight p (0, 0, 1))
    rw [hcomp, hcomp, hcomp] at h
    refine (mul_pos_iff_of_pos_right (det3_fderiv_straight_pos p)).1 (lt_of_lt_of_eq ?_ h)
    norm_num [det3]
  exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ hmem) (preservesAt_of_det3 hdet)
    ((B.contMDiffOn_σ.contMDiffAt
      (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hmem)).mdifferentiableAt (by simp))
    hd.mdifferentiableAt

/-- The drawing seen over the disc. -/
def seen (B : CGP.UnitBall.Model) (q : Space) : Disc × ℝ := connect B (chart B q)

theorem seen_cubeMap (B : CGP.UnitBall.Model) {x : Disc} {t : ℝ}
    (h : toSpace (x, t) ∈ openBall) : seen B (cubeMap (toSpace (x, t))) = (x, t) :=
  toSpace_injective (by
    rw [seen, toSpace_connect, ι_chart B (cubeMap_mem h), untwist_unstraight_cubeMap h])

theorem toSpace_toDisc {v : Plane} (hv : ‖v‖ ≤ 1) : toSpace (toDisc v, 0) = planar v := by
  simp [toSpace, planar_apply, SpiralDisc.val_toDisc hv]

theorem planar_mem_openBall {v : Plane} (hv : ‖v‖ < 1) : planar v ∈ openBall := by
  show sqLength _ < 1
  rw [sqLength_planar]
  nlinarith [norm_nonneg v]

theorem draw_mem_chartNhd {v : Plane} (hv : ‖v‖ < 1) : draw v ∈ chartNhd :=
  cubeMap_mem (planar_mem_openBall hv)

theorem seen_draw (B : CGP.UnitBall.Model) {v : Plane} (hv : ‖v‖ < 1) :
    seen B (draw v) = (toDisc v, 0) := by
  rw [draw, ← toSpace_toDisc hv.le]
  exact seen_cubeMap B (by rw [toSpace_toDisc hv.le]; exact planar_mem_openBall hv)

theorem mdifferentiableAt_seen (B : CGP.UnitBall.Model) {q : Space} (hq : q ∈ chartNhd) :
    MDifferentiableAt 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) q :=
  ((contMDiff_connect B).mdifferentiable (by simp) _).comp q
    (((contMDiffOn_chart B).contMDiffAt (isOpen_chartNhd.mem_nhds hq)).mdifferentiableAt (by simp))

theorem mfderiv_seen (B : CGP.UnitBall.Model) {q : Space} (hq : q ∈ chartNhd) (v : Space) :
    mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) (chart B q)
        (mfderiv 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) (chart B) q v) =
      mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) q v :=
  (mfderiv_comp_apply q ((contMDiff_connect B).mdifferentiable (by simp) _)
    (((contMDiffOn_chart B).contMDiffAt (isOpen_chartNhd.mem_nhds hq)).mdifferentiableAt
      (by simp)) v).symm

/-- The velocity of a ribbon, seen from its drawing. -/
theorem mfderiv_seen_velocity (B : CGP.UnitBall.Model) (r : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hlt : ‖arc r s‖ < 1) :
    (mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) (draw (arc r s))
        (deriv (fun t => draw (arc r t)) s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      curveVelocity (fun t => ((toDisc (arc r t), 0) : Disc × ℝ)) s := by
  have hΓ := ((contDiff_curve r).differentiable (by simp) s)
  have hd := HasMFDerivAt.comp s (mdifferentiableAt_seen B (draw_mem_chartNhd hlt)).hasMFDerivAt
    hΓ.hasFDerivAt.hasMFDerivAt
  have hnear : ∀ᶠ t in 𝓝[Icc 0 1] s,
      (fun t => ((toDisc (arc r t), 0) : Disc × ℝ)) t = (seen B ∘ fun t => draw (arc r t)) t :=
    nhdsWithin_le_nhds <| ((SpiralDisc.contDiff_arc r).continuous.norm.tendsto s).eventually
      (Iio_mem_nhds hlt) |>.mono fun t ht => (seen_draw B ht).symm
  have hw := hd.hasMFDerivWithinAt.congr_of_eventuallyEq hnear (seen_draw B hlt).symm
  unfold curveVelocity
  rw [hw.mfderivWithin ((uniqueDiffOn_Icc (zero_lt_one' ℝ) s hs).uniqueMDiffWithinAt)]
  show _ = mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) (draw (arc r s))
    (fderiv ℝ (fun t => draw (arc r t)) s 1)
  rw [fderiv_apply_one_eq_deriv]
  rfl

/-- The derivative of the straightening across the middle plane. -/
theorem hasDerivAt_straight_up (x y : ℝ) :
    HasDerivAt (fun t : ℝ => straight ((x, y, 0) + t • ((0, 0, 1) : Space)))
      (0, 1 / 4 / width x, 0) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t / width x) (1 / width x) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const (width x)
  have h2 : HasDerivAt (fun t : ℝ => secant (y / width x) (t / width x)) 0 0 := by
    have h := ((h1.pow 2).const_add (1 + (y / width x) ^ 2)).sqrt
      (by simp only [Pi.pow_apply]; positivity)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
    · simp [secant]
  refine (((hasDerivAt_const (0 : ℝ) (1 / 2 + y / width x / 4)).prodMk
    (((h1.div_const 4).const_add (1 / 2)).prodMk
      ((((((h2.sub_const 1).const_mul (cap x)).const_add 1).const_mul x).const_add 1).div_const
        2))).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show 1 / width x / 4 = 1 / 4 / width x
      ring
    · simp
  · simp [straight, lift3, shear, level3]

/-- The framing of the drawing is vertical over the disc. -/
theorem mfderiv_seen_framing (B : CGP.UnitBall.Model) {v : Plane} (hv : ‖v‖ < 1) :
    (mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) (draw v)
        ((0, 1 / 4, 0) : Space) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      width (twist (planar v)).1 • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  set e3 : Space := (0, 0, 1)
  set lam := width (twist (planar v)).1
  have htwist : fderiv ℝ twist (planar v) e3 = e3 := by
    refine (hasDerivAt_line (contDiff_twist.differentiable (by simp) _) e3).unique
      ((hasDerivAt_turn_sqLength angleAt (planar v) e3
        (differentiableAt_angleAt (by unfold sqLength; positivity)).hasDerivAt).congr_deriv ?_)
    simp [e3, planar_apply, turn]
  have hcube : fderiv ℝ cubeMap (planar v) e3 = (0, 1 / 4 / lam, 0) := by
    have h1 := (contDiff_twist.differentiable (by simp) (planar v)).hasFDerivAt
    have h2 := (contDiff_straight.differentiable (by simp) (twist (planar v))).hasFDerivAt
    rw [show cubeMap = straight ∘ twist from rfl, (h2.comp (planar v) h1).fderiv]
    show fderiv ℝ straight (twist (planar v)) (fderiv ℝ twist (planar v) e3) = _
    rw [htwist]
    refine (hasDerivAt_line (contDiff_straight.differentiable (by simp) _) e3).unique ?_
    have ht : twist (planar v) = ((twist (planar v)).1, (twist (planar v)).2.1, 0) := by
      simp [twist, turn, planar_apply]
    rw [ht]
    exact hasDerivAt_straight_up _ _
  have hline : HasDerivAt (fun t : ℝ => cubeMap (planar v + t • e3)) (0, 1 / 4 / lam, 0) 0 :=
    hcube ▸ hasDerivAt_line (contDiff_cubeMap.differentiable (by simp) _) e3
  have hd := HasMFDerivAt.comp (0 : ℝ)
    (show MDifferentiableAt 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B)
      (cubeMap (planar v + (0 : ℝ) • e3)) by
        rw [zero_smul, add_zero]
        exact mdifferentiableAt_seen B (draw_mem_chartNhd hv)).hasMFDerivAt
    hline.hasFDerivAt.hasMFDerivAt
  have hev : (seen B ∘ fun t : ℝ => cubeMap (planar v + t • e3)) =ᶠ[𝓝 0]
      fun t => ((toDisc v, t) : Disc × ℝ) := by
    have hc : ContinuousAt (fun t : ℝ => sqLength (planar v + t • e3)) 0 := by
      unfold sqLength
      fun_prop
    have h0 : sqLength (planar v + (0 : ℝ) • e3) < 1 := by
      rw [zero_smul, add_zero]
      exact planar_mem_openBall hv
    filter_upwards [hc.eventually_mem (Iio_mem_nhds h0)] with t ht
    have e : toSpace (toDisc v, t) = planar v + t • e3 := by
      simp [toSpace, planar_apply, e3, SpiralDisc.val_toDisc hv.le]
    show seen B (cubeMap (planar v + t • e3)) = _
    rw [← e]
    exact seen_cubeMap B (by rw [e]; exact ht)
  have hprod : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => ((toDisc v, t) : Disc × ℝ))
      (0 : ℝ) ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
  have key := DFunLike.congr_fun (hasMFDerivAt_unique (hd.congr_of_eventuallyEq hev.symm) hprod)
    (1 : ℝ)
  have key' : (mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) (draw v)
      ((0, 1 / 4 / lam, 0) : Space) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    refine (congrArg₂ (fun (q : Space) (w : Space) =>
      (mfderiv 𝓘(ℝ, Space) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (seen B) q w : EuclideanSpace ℝ (Fin 2) × ℝ))
      (?_ : draw v = cubeMap (planar v + (0 : ℝ) • e3))
      (one_smul ℝ ((0, 1 / 4 / lam, 0) : Space)).symm).trans key
    rw [zero_smul, add_zero]
    rfl
  have hl : lam ≠ 0 := (width_pos _).ne'
  rw [show ((0, 1 / 4, 0) : Space) = lam • ((0, 1 / 4 / lam, 0) : Space) by
    simp [mul_div_cancel₀ _ hl]]
  exact (map_smul _ _ _).trans (congrArg (lam • ·) key')

/-! ### The double and the filling -/

variable {C : Type u}

/-- The round sphere with the one mark, coloured `U`. -/
def surface (U : C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := {discMark (fun _ => U) (.inr true)}
  finite_marks := finite_singleton _
  injOn_pt := injOn_singleton _ _

theorem isProductEnd_mark (B : CGP.UnitBall.Model) (U : C) :
    IsProductEnd B.W.outCollar chartNhd (chart B) true (topPoint U)
      (discMark (fun _ : Bool ⊕ Bool => U) (.inr true)) := by
  set dir : ℝ × ℝ → Space := fun q => (1, 4 * (q.1 - 1 / 2), 4 * (q.2 - 1 / 2)) with hdir
  have hpos : ∀ q, 0 < sqLength (dir q) := fun q => by
    simp only [hdir, sqLength]
    positivity
  have hsec : ∀ q, Real.sqrt (sqLength (dir q)) = secant (dir q).2.1 (dir q).2.2 := fun q => by
    simp [hdir, sqLength, secant]
  have hdir0 : dir (1 / 2, 1 / 2) = markPlace (.inr true) := by simp [hdir, markPlace]
  have hcont : Continuous fun q => Real.sqrt (sqLength (dir q)) := by
    unfold sqLength
    fun_prop
  refine ⟨rfl, rfl, fun q => ofSpace (dir q), fun u => (2 - u) / 2,
    {q | Real.sqrt (sqLength (dir q)) < 100 / 99}, 1 / 100,
    isOpen_lt hcont continuous_const, ?_, by norm_num,
    Continuous.continuousOn (by fun_prop), ?_, ?_, congrArg ofSpace hdir0, ?_, ?_⟩
  · show Real.sqrt (sqLength (dir (topPoint U).1)) < 100 / 99
    norm_num [topPoint, hdir, sqLength]
  · rintro u ⟨h0, h1⟩
    constructor <;> linarith
  · have hk : ContinuousAt (fun u : ℝ => (2 - u) / 2) 0 := by fun_prop
    have hk' := hk.tendsto
    rw [show ((2 : ℝ) - 0) / 2 = level true by norm_num [level]] at hk'
    exact tendsto_nhdsWithin_of_tendsto_nhds hk'
  · have hd : HasFDerivAt dir
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (1 / 2, 1 / 2) :=
      (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.sub_const _).const_smul (4 : ℝ)).prodMk
        ((hasFDerivAt_snd.sub_const _).const_smul (4 : ℝ)))
    show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ofSpace ∘ dir) (1 / 2, 1 / 2) (0, 1 / 4) = _
    refine (mfderiv_comp_apply _ ((contMDiffAt_ofSpace (hpos _)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt _).trans ?_
    rw [mfderiv_eq_fderiv, hd.fderiv]
    show mfderiv 𝓘(ℝ, Space) (𝓡 2) ofSpace (dir (1 / 2, 1 / 2))
      ((0, 4 * 0, 4 * (1 / 4)) : Space) = sphereVec (markPlace (.inr true)) (markFrame (.inr true))
    rw [hdir0]
    norm_num [sphereVec, markFrame]
  · rintro q hq u ⟨hu0, hu1⟩
    have hq' : Real.sqrt (sqLength (dir q)) < 100 / 99 := hq
    set a := 4 * (q.1 - 1 / 2)
    set b := 4 * (q.2 - 1 / 2)
    have hs : Real.sqrt (sqLength (dir q)) = secant a b := hsec q
    have h1 := one_le_secant a b
    set x := (1 - u) / secant a b with hxdef
    have hx : 19 / 20 ≤ x := by
      rw [hxdef, le_div_iff₀ (by linarith)]
      nlinarith
    have hxs : x * secant a b = 1 - u := div_mul_cancel₀ _ (by linarith)
    have hball : ((x, x * a, x * b) : Space) ∈ openBall := by
      show sqLength _ < 1
      have e : sqLength ((x, x * a, x * b) : Space) = (x * secant a b) ^ 2 := by
        rw [mul_pow, secant, Real.sq_sqrt (by positivity)]
        simp only [sqLength]
        ring
      rw [e, hxs]
      nlinarith
    have hst : straight (x, x * a, x * b) = (q.1, q.2, (2 - u) / 2) := by
      rw [straight_ray hx, hxs]
      simp only [a, b, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring⟩
    refine ⟨hst ▸ mem_image_of_mem straight hball, ?_⟩
    show B.σ (unstraight (q.1, q.2, (2 - u) / 2)) = _
    rw [← hst, unstraight_straight hball, ← B.σ_ι (B.W.outCollar (halfLineMk u, ofSpace (dir q)))]
    congr 1
    have hcoord : (Manifold.halfLineMk u).1 0 = u :=
      Manifold.halfLineCoord_mk_of_nonneg hu0.le
    rw [B.ι_outCollar _ (by rw [hcoord]; linarith), hcoord, val_ofSpace (hpos q), hs]
    simp only [hdir, toE3_apply, hxdef, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph in the ball. -/
def graphInBall (B : CGP.UnitBall.Model) (V U : C) (f : V ⊗ U ⟶ V) :
    CobordismGraph (S := DecoratedSurface.empty) (S' := surface U) B.W where
  bottom := Boundary.empty
  top := topEnd U
  diagram := drawing V U f
  nhd := chartNhd
  chart _ := chart B
  isOpen_nhd := isOpen_chartNhd
  support_subset_nhd := support_drawing_subset
  contMDiffOn_chart _ := contMDiffOn_chart B
  injOn_chart _ := injOn_chart B
  preservesAt_chart _ _ hp := preservesAt_chart B hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ rfl
    exact ⟨_, rfl, ⟨_, draw_mem_chartNhd (v := 0) (by simp)⟩, isProductEnd_mark B U⟩
  marks_top := by
    rintro _ rfl
    exact ⟨_, rfl, ⟨_, draw_mem_chartNhd (v := 0) (by simp)⟩, isProductEnd_mark B U⟩

section Sheet

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] {A : C} [FrobeniusObj A] (M : Mod C A) (U : C)
  (ψ : boundaryFields k M M U)

/-- The sphere with one mark is the double of the disc with one boundary field. -/
def double : Double (SpiralDisc.sheet M U ψ) where
  height := discHeight
  isBoundaryDefining := isBoundaryDefining_discHeight
  surface := surface U
  incl := discIncl
  contMDiff_incl := contMDiff_discIncl
  injective_incl := injective_discIncl
  injective_mfderiv_incl := injective_mfderiv_discIncl
  range_incl := range_discIncl
  upper_orientation := upper_orientation_disc
  lower_orientation := lower_orientation_disc
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ S2 ℝ 1) :=
      subsingleton_singularCohomology_one_sphere ℝ ℝ (le_refl 2)
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry _ := by
    obtain ⟨m, ⟨a, rfl⟩, hpt, hrest⟩ :=
      marks_bdry_disc (fun _ : Bool ⊕ Bool => U) U U true rfl rfl
    obtain rfl : a = .inr true := discMark_pt_injective (fun _ => U) <|
      injective_discIncl <| hpt.trans <| ((discIncl_markPlace (.inr true)).trans
        (Prod.ext rfl (by simp [markPlace]))).symm
    exact ⟨_, rfl, hpt, hrest⟩
  marks_over := by
    rintro _ rfl
    exact Or.inr ⟨(), (congrArg Prod.fst (discIncl_markPlace (.inr true))).symm⟩

/-- The ball with the ribbon graph of the network. -/
def filling (B : CGP.UnitBall.Model) :
    DecoratedCobordism DecoratedSurface.empty (double M U ψ).surface :=
  ⟨B.W, graphInBall B M.X U ψ.1, 0⟩

omit [RightRigidCategory C] in
theorem isConnectingManifold_connect (B : CGP.UnitBall.Model) :
    (double M U ψ).IsConnectingManifold B.W (connect B) where
  contMDiff := contMDiff_connect B
  injective := connect_injective B
  preserves := preserves_connect B
  range_eq := range_connect B
  outEnd := connect_outEnd B

theorem arc_lt_of_mem_openCube {r : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : draw (arc r s) ∈ openCube) : ‖arc r s‖ < 1 := by
  refine norm_arc_lt hs fun hr h0 => ?_
  subst hr h0
  have h1 : (draw (SpiralDisc.fieldArc 0)).2.2 < 1 := h.2.2
  rw [draw_fieldArc_zero] at h1
  exact lt_irrefl _ h1

/-- **The ball with the drawing is a cobordism of the construction.** -/
theorem isFRSCobordism_filling (B : CGP.UnitBall.Model) :
    IsFRSCobordism (double M U ψ) (filling M U ψ B) := by
  refine ⟨rfl, connect B, SpiralDisc.network M U ψ ψ.1, isConnectingManifold_connect M U ψ B,
    (SpiralDisc.isFRS_network_iff M U ψ ψ.1 _).2 rfl, ?_, ?_⟩
  · have hne : (graphInBall B M.X U ψ.1).nhd.Nonempty := ⟨_, draw_mem_chartNhd (v := 0) (by simp)⟩
    rw [show (filling M U ψ B).graph.figure.1 =
        (fun z : Space × Space × Space × C =>
          (⟨chart B z.1, mfderiv 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) (chart B) z.1 z.2.1,
            mfderiv 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) (chart B) z.1 z.2.2.1, z.2.2.2⟩ :
            Σ w : B.W.carrier, TangentSpace (𝓡∂ (2 + 1)) w × TangentSpace (𝓡∂ (2 + 1)) w × C)) ''
          {z ∈ (drawing M.X U ψ.1).figure.1 | z.1 ∈ openCube} from
      congrArg Prod.fst (iSup_pos hne)]
    have himage : ∀ (r : Fin 2) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ‖arc r s‖ < 1 → ∀ a b c : ℝ,
        (⟨connect B (chart B (draw (arc r s))),
          mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) (chart B (draw (arc r s)))
            (mfderiv 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) (chart B) (draw (arc r s))
              ((a * outward true) • deriv (fun t => draw (arc r t)) s)),
          mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (connect B) (chart B (draw (arc r s)))
            (mfderiv 𝓘(ℝ, Space) (𝓡∂ (2 + 1)) (chart B) (draw (arc r s))
              (b • ((0, 1 / 4, 0) : Space) + c • deriv (fun t => draw (arc r t)) s)),
          ![M.X, U] r⟩ :
          Σ x : Disc × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) =
        ⟨(toDisc (arc r s), 0),
          a • curveVelocity (fun t => ((toDisc (arc r t), 0) : Disc × ℝ)) s,
          (b * width (twist (planar (arc r s))).1) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
            c • curveVelocity (fun t => ((toDisc (arc r t), 0) : Disc × ℝ)) s,
          ![M.X, U] r⟩ := by
      intro r s hs hlt a b c
      have hv := mfderiv_seen_velocity B r hs hlt
      have hf := mfderiv_seen_framing B hlt
      have hlin : ∀ (L : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ)
          (x y : Space) (u w : EuclideanSpace ℝ (Fin 2) × ℝ) (l : ℝ), L x = u → L y = l • w →
          L ((a * outward true) • x) = a • u ∧ L (b • y + c • x) = (b * l) • w + c • u := by
        intro L x y u w l hx hy
        rw [map_smul, map_add, map_smul, map_smul, hx, hy, smul_smul,
          show outward true = 1 from rfl, _root_.mul_one]
        exact ⟨rfl, rfl⟩
      have h2 := hlin _ _ _ _ _ _ hv hf
      rw [mfderiv_seen B (draw_mem_chartNhd hlt), mfderiv_seen B (draw_mem_chartNhd hlt)]
      exact Sigma.ext (seen_draw B hlt) (heq_of_eq (Prod.ext h2.1 (Prod.ext h2.2 rfl)))
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hin⟩, rfl⟩, rfl⟩
      change Fin 2 at r
      have hlt := arc_lt_of_mem_openCube hs hin
      refine ⟨r, s, hs, ?_, a, ha, b * width (twist (planar (arc r s))).1,
        mul_pos hb (width_pos _), c, himage r s hs hlt a b c⟩
      show (0 : ℝ) ^ 2 < 1 - ‖(toDisc (arc r s)).val‖ ^ 2
      rw [SpiralDisc.val_toDisc hlt.le]
      nlinarith [norm_nonneg (arc r s)]
    · rintro ⟨r, s, hs, hh, a, ha, b, hb, c, rfl⟩
      change Fin 2 at r
      have hlt : ‖arc r s‖ < 1 := by
        have h : (0 : ℝ) ^ 2 < 1 - ‖(toDisc (arc r s)).val‖ ^ 2 := hh
        rw [SpiralDisc.val_toDisc (SpiralDisc.norm_arc_le hs)] at h
        nlinarith [norm_nonneg (arc r s)]
      have hl : 0 < width (twist (planar (arc r s))).1 := width_pos _
      refine ⟨_, ⟨_, ⟨⟨r, s, hs, a, ha, b / width (twist (planar (arc r s))).1, div_pos hb hl, c,
        rfl⟩, draw_mem_openCube hlt⟩, rfl⟩, (himage r s hs hlt a _ c).trans ?_⟩
      rw [div_mul_cancel₀ _ hl.ne']
  · have hne : (graphInBall B M.X U ψ.1).nhd.Nonempty := ⟨_, draw_mem_chartNhd (v := 0) (by simp)⟩
    rw [show (filling M U ψ B).graph.figure.2 =
        {w | ∃ w₀ ∈ (drawing M.X U ψ.1).figure.2, w.2 = w₀.2 ∧
          IsSameCoupon (chart B ∘ w₀.1) w.1} from congrArg Prod.snd (iSup_pos hne)]
    have hsq : connect B ∘ (chart B ∘ unitSquare.domRestrict fun q => draw (square q)) =
        fun q : unitSquare => ((toDisc (square (q : ℝ × ℝ)), 0) : Disc × ℝ) :=
      funext fun q => seen_draw B (by
        rw [SpiralDisc.norm_square q.2]
        linarith [q.2.1.2])
    ext w
    constructor
    · rintro ⟨w', ⟨_, ⟨c, rfl⟩, hw, hs⟩, rfl⟩
      exact ⟨(0 : Fin 1), hw, hsq ▸ IsSameCoupon.comp_left hs _⟩
    · obtain ⟨w₁, w₂⟩ := w
      rintro ⟨c, hw, ρ, hρ, h1, h2⟩
      refine ⟨(fun q => chart B (draw (square (ρ q : ℝ × ℝ))), w₂),
        ⟨_, ⟨(0 : Fin 1), rfl⟩, hw, ρ, fun q => rfl, h1, h2⟩, Prod.ext (funext fun q => ?_) rfl⟩
      exact (congrFun hsq (ρ q)).trans (hρ q).symm

end Sheet

end DefectTQFT.FRS.SpiralFilling

end
