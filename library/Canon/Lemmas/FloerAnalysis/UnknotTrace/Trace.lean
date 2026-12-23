/-
The trace of the zero-framed unknot as a bordism from the 3-sphere to `S² × S¹`.
-/
import Canon.Bordism.Bend
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.FloerAnalysis.UnknotTrace.Frame
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Manifold.SurgeryTrace

/-!
# The trace of the zero-framed unknot

The manifold `FloerAnalysis.UnknotTrace.Trace`, with its cylinder, its handle and its collars, is a
bordism from the 3-sphere to `S² × S¹` and the trace of the surgery along the framed great circle.
The tube of the dual knot is explicit: the point `(t, z)` goes to the point of `S² × S¹` with
coordinate `exp (-it) z` about the south pole and `exp (-it)` on the circle.

## Main definitions

* `FloerAnalysis.UnknotTrace.sphereBased`, `FloerAnalysis.UnknotTrace.sideBased`: the two ends.
* `FloerAnalysis.UnknotTrace.traceBordism`: the bordism.
* `FloerAnalysis.UnknotTrace.dualTube`: the tube of the dual knot.

## Main results

* `FloerAnalysis.UnknotTrace.isTraceWith_frame`: the trace of the surgery.
* `FloerAnalysis.UnknotTrace.outEnd_dualTube`: the dual tube in the coordinates of the tube.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Module Set Filter
open Manifold (halfLineCoord halfLineMk)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.UnknotTrace

/-- The point over which the arc runs. -/
def basePoint : S3 := ⟨pair 0 1, by
  have h := norm_sq_eq (pair 0 1)
  rw [zCoord_pair, wCoord_pair, norm_zero, norm_one] at h
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (pair 0 1)]⟩

/-- The 3-sphere, based off the great circle. -/
def sphereBased : BasedThreeManifold where
  carrier := S3
  connectedSpace := Subtype.connectedSpace (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := basePoint

/-- The manifold `S² × S¹`, based over the north pole. -/
def sideBased : BasedThreeManifold where
  carrier := N3
  connectedSpace := connectedSpace_N3
  orientation := endOrientation
  basepoint := ofCoords (0, 1)

/-- The trace as a bordism. -/
def traceBordism : BordismB (m := 3)
    { carrier := sphereBased.carrier, orientation := sphereBased.orientation }
    { carrier := sideBased.carrier, orientation := sideBased.orientation } where
  carrier := Trace
  orientation := traceOrientation
  inCollar := inCollar
  outCollar := outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_inCollar
  injective_inCollar := injective_inCollar
  preserves_inCollar := preserves_inCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_outCollar
  injective_outCollar := injective_outCollar
  reverses_outCollar := reverses_outCollar
  disjoint_range := disjoint_range_collars
  boundary_eq := boundary_eq_collars

/-- The bottom of the incoming collar is the bottom of the cylinder. -/
theorem inEnd_eq_cyl (x : S3) : (traceBordism.inEnd x : Trace) = cyl (x, 0) := by
  refine Subtype.ext ((val_inCollar (halfLineMk 0, x)).trans ((val_cyl _).trans ?_).symm)
  congr 1
  have hr : radiusInv x.1 1 = 4 := by
    rw [radiusInv, radicand, sub_self, zero_mul, zero_add, mul_one,
      show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  show (√(radiusInv x.1 (1 - ((0 : unitInterval) : ℝ))))⁻¹ • x.1 = _
  rw [show (1 : ℝ) - ((0 : unitInterval) : ℝ) = 1 by simp, hr,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [inVec, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  norm_num [inRadius]

/-- The bottom of the outgoing collar is `S² × S¹` itself. -/
theorem val_outEnd (y : N3) : ((show Trace from traceBordism.outEnd y) : Ambient) = sidePoint y := by
  refine (val_outCollar (halfLineMk 0, y)).trans ?_
  simp only [outPoint, sidePoint, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  rw [show outRadius 0 = 1 by norm_num [outRadius], one_smul]

/-- The normalised vector of a positive multiple of a unit vector is that vector. -/
theorem surgeryMap_eq_of_topVec {y : N3} {x : S3} {c : ℝ} (hc : 0 < c)
    (h : topVec y = c • x.1) : surgeryMap y = x := by
  refine Subtype.ext ?_
  rw [coe_surgeryMap, h, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hc.le,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- Near the circle factor the top of the cylinder lies on the boundary. -/
theorem cylVec_surgeryMap {y : N3} (hy : ‖zCoord (topVec y)‖ ≤ 1) :
    cylVec (surgeryMap y, 1) = topVec y := by
  set a := ‖zCoord (topVec y)‖ with ha
  have hn : ‖topVec y‖ ^ 2 = 1 + a ^ 2 := by
    rw [norm_sq_eq, wCoord_topVec, Circle.norm_coe]
    ring
  have hp : 0 < ‖topVec y‖ := norm_pos_iff.2 (topVec_ne_zero y)
  have hb : balance (surgeryMap y).1 = (a ^ 2 - 1) / (1 + a ^ 2) := by
    rw [balance, coe_surgeryMap, zCoord_smul, wCoord_smul, norm_smul, norm_smul, norm_inv,
      norm_norm, mul_pow, mul_pow, wCoord_topVec, Circle.norm_coe, ← ha, inv_pow, hn]
    ring
  have hneg : balance (surgeryMap y).1 ≤ 0 := by
    rw [hb]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (zCoord (topVec y))])
      (by positivity)
  have hM : radiusInv (surgeryMap y).1 0 = (‖topVec y‖ ^ 2)⁻¹ := by
    rw [radiusInv, radicand, sub_zero, one_mul, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hneg, hb, hn]
    field_simp
    ring
  show (√(radiusInv (surgeryMap y).1 (1 - ((1 : unitInterval) : ℝ))))⁻¹ • (surgeryMap y).1 = _
  rw [show (1 : ℝ) - ((1 : unitInterval) : ℝ) = 0 by simp, hM, Real.sqrt_inv,
    Real.sqrt_sq hp.le, inv_inv, coe_surgeryMap, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

/-- The points of `S² × S¹` near the circle over the north pole are at the top of the cylinder. -/
theorem outEnd_eq_cyl {y : N3} (hy : y ∉ belt) (ha : ‖zCoord (topVec y)‖ ≤ 1) :
    (traceBordism.outEnd y : Trace) = cyl (surgeryMap y, 1) := by
  refine Subtype.ext ?_
  rw [val_outEnd, val_cyl, cylVec_surgeryMap ha, chart_topVec hy]

theorem topVec_basepoint : topVec (ofCoords (0, 1)) = pair 0 1 := by simp [topVec_ofCoords]

theorem surgeryMap_basepoint : surgeryMap (ofCoords (0, 1)) = basePoint :=
  surgeryMap_eq_of_topVec one_pos (by rw [topVec_basepoint, one_smul]; rfl)

theorem connectedSpace_trace : ConnectedSpace Trace := by
  have hS : ConnectedSpace S3 := sphereBased.connectedSpace
  have hI : ConnectedSpace unitInterval := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have h1 : IsConnected (range cyl) :=
    isConnected_range isClosedEmbedding_cyl.continuous
  have h2 : IsConnected (handle '' handleBox) :=
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).isConnected
        ⟨(0, 0), by simp⟩ |>.image _ fun q hq => (contMDiffWithinAt_handle hq).continuousWithinAt
  have hu : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  have hne : (range cyl ∩ handle '' handleBox).Nonempty :=
    ⟨handle (EuclideanSpace.single 0 1, 0), ⟨_, (handle_eq_cyl hu (v := 0) (by simp)).symm⟩,
      ⟨(EuclideanSpace.single 0 1, 0), ⟨by simp [hu], by simp⟩, rfl⟩⟩
  have h := IsConnected.union hne h1 h2
  rw [range_cyl_union_image_handle] at h
  exact connectedSpace_iff_univ.2 h

/-- The point of `S² × S¹` with the given coordinates about the south pole. -/
def ofSouth (q : ℂ × Circle) : N3 :=
  factors.symm (⟨sphereVec (-1) q.1, sphereVec_mem (by norm_num) _⟩, q.2)

theorem sidePoint_ofSouth (q : ℂ × Circle) :
    sidePoint (ofSouth q) = chart neg (pair q.1 q.2) := by
  simp [sidePoint, ofSouth, chart, neg]

theorem contMDiff_ofSouth :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ ofSouth := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  exact factors.symm.contMDiff.comp ((ContMDiff.codRestrict_sphere (n := 2)
    ((contDiff_sphereVec (-1)).contMDiff.comp contMDiff_fst) _).prodMk contMDiff_snd)

/-- The coordinates about the south pole. -/
def southVec (y : N3) : EuclideanSpace ℝ (Fin 4) := chartInv neg (sidePoint y)

theorem southVec_ofSouth (q : ℂ × Circle) : southVec (ofSouth q) = pair q.1 q.2 := by
  rw [southVec, sidePoint_ofSouth, chartInv_chart]

theorem contMDiffAt_southVec (q : ℂ × Circle) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ southVec (ofSouth q) :=
  (contMDiffAt_chartInv neg (by
    rw [sidePoint_ofSouth, one_add_mul_height]
    positivity)).comp (ofSouth q) (contMDiff_sidePoint _)

/-- Off the core of the south chart the two charts agree after inversion. -/
theorem topVec_ofSouth {q : ℂ × Circle} (hq : q.1 ≠ 0) :
    topVec (ofSouth q) = pair ((‖q.1‖ ^ 2)⁻¹ • q.1) q.2 := by
  have hn : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have ha : (‖q.1‖ ^ 2)⁻¹ • q.1 ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 hn)) hq
  have h : (‖(‖q.1‖ ^ 2)⁻¹ • q.1‖ ^ 2)⁻¹ • (‖q.1‖ ^ 2)⁻¹ • q.1 = q.1 := by
    rw [smul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    simp
  have hc := chart_neg_pair ha (q.2 : ℂ)
  rw [h, ← sidePoint_ofSouth] at hc
  rw [topVec, hc, chartInv_chart]

theorem ofSouth_notMem_belt {q : ℂ × Circle} (hq : q.1 ≠ 0) : ofSouth q ∉ belt := fun h => by
  have h1 := one_add_mul_height neg (pair q.1 q.2)
  rw [← sidePoint_ofSouth, h, zCoord_pair] at h1
  simp only [neg] at h1
  have : 0 < ‖q.1‖ ^ 2 := by positivity
  rw [eq_div_iff (by positivity)] at h1
  linarith

/-- The conjugate of a point of the unit circle, in `Circle`. -/
def conjCircle (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : Circle :=
  ⟨conj (cx v.1), mem_sphere_zero_iff_norm.2 (by
    rw [RCLike.norm_conj, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere])⟩

theorem contMDiff_conjCircle : ContMDiff (𝓡 1) (𝓡 1) ∞ conjCircle := by
  have := finrank_real_complex_fact'
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  exact ContMDiff.codRestrict_sphere (E := ℂ) (n := 1)
    ((Complex.conjCLE.contDiff.comp cx.toContinuousLinearEquiv.contDiff).contMDiff.comp
      contMDiff_coe_sphere) _

/-- The handle of `S² × S¹` around the belt. -/
def beltMap (q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : N3 :=
  ofSouth (cx q.1, conjCircle q.2)

theorem southVec_beltMap (q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    southVec (beltMap q) = handleVec (q.1, q.2.1) := by
  rw [beltMap, southVec_ofSouth]
  rfl

theorem contMDiff_beltMap : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ beltMap :=
  contMDiff_ofSouth.comp ((cx.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_conjCircle.comp contMDiff_snd))

theorem injective_beltMap : Function.Injective beltMap := fun q q' h => by
  have e := injective_handleVec ((southVec_beltMap q).symm.trans
    ((congrArg southVec h).trans (southVec_beltMap q')))
  exact Prod.ext (Prod.ext_iff.1 e).1 (Subtype.ext (Prod.ext_iff.1 e).2)

theorem bijective_mfderiv_beltMap (q) :
    Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) beltMap q) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (1 + 1))
  let ι := fun p : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    (p.1, p.2.1)
  have hιd : MDifferentiableAt ((𝓡 2).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ι q :=
    (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓡 1)).prodMk_space
      ((Manifold.mdifferentiableAt_coe_sphere (n := 1) q.2).comp q mdifferentiableAt_snd)
  have hi := injective_mfderiv_of_leftInverse ((contMDiff_beltMap q).mdifferentiableAt (by simp))
    ((contMDiffAt_southVec _).mdifferentiableAt (by simp)) (ι := handleVec ∘ ι)
    (Eventually.of_forall southVec_beltMap) (by
      rw [mfderiv_comp q handleVec.differentiableAt.mdifferentiableAt hιd, mfderiv_eq_fderiv,
        handleVec.fderiv]
      exact injective_handleVec.comp (injective_mfderiv_prodVec
        (f := fun w : EuclideanSpace ℝ (Fin 2) => w) mdifferentiableAt_id
        (by
          show Function.Injective (mfderiv (𝓡 2) (𝓡 2) id q.1)
          rw [mfderiv_id]
          exact fun v w h => h)
        (Manifold.mdifferentiableAt_coe_sphere (n := 1) q.2)
        (Manifold.injective_mfderiv_coe_sphere (m := 1) q.2)))
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) beltMap q).toLinearMap
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hi⟩

theorem belt_eq_image_beltMap : belt = beltMap '' ({0} ×ˢ univ) := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · have hb : height (sidePoint y) = -1 := hy
    have hp : plane (sidePoint y) = 0 := by
      have h := sq_norm_plane_add (sidePoint y)
      rw [hb] at h
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg (plane (sidePoint y))])
    let v : EuclideanSpace ℝ (Fin 2) := cx.symm (conj ((factors y).2 : ℂ))
    have hv : ‖v‖ = 1 := by
      simp only [v, LinearIsometryEquiv.norm_map, RCLike.norm_conj]
      exact Circle.norm_coe _
    refine ⟨(0, ⟨v, mem_sphere_zero_iff_norm.2 hv⟩), ⟨rfl, mem_univ _⟩, ?_⟩
    suffices e : sidePoint (beltMap (0, ⟨v, mem_sphere_zero_iff_norm.2 hv⟩)) = sidePoint y by
      have e' := Prod.ext_iff.1 (ambientDiffeo.injective e)
      exact factors.injective (Prod.ext e'.1 (Circle.coe_injective e'.2))
    rw [beltMap, sidePoint_ofSouth]
    refine ambient_ext ?_ ?_ ?_
    · rw [height_chart, zCoord_pair, map_zero, norm_zero]
      show (neg.1 : ℝ) * (1 - 0 ^ 2) / (1 + 0 ^ 2) = height (sidePoint y)
      rw [hb]
      norm_num [neg]
    · rw [plane_chart, zCoord_pair, map_zero, mul_zero]
      exact hp.symm
    · rw [fib_chart, wCoord_pair]
      show _ = fib (sidePoint y)
      rw [fib_sidePoint]
      simp [conjCircle, v]
  · rintro _ ⟨⟨a, v⟩, ⟨rfl : a = 0, -⟩, rfl⟩
    show height (sidePoint (beltMap (0, v))) = -1
    rw [beltMap, sidePoint_ofSouth, height_chart, zCoord_pair, map_zero, norm_zero]
    norm_num [neg]

/-- The surgery map glues the handle by the framed circle. -/
theorem surgeryMap_beltMap (u v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {θ : ℝ} (hθ : 0 < θ) :
    surgeryMap (beltMap (θ • u.1, v)) = frameFun (u, θ • v.1) := by
  have hu : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  have hnu : ‖cx (θ • u.1)‖ = θ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, hu, mul_one, Real.norm_of_nonneg hθ.le]
  have hne : cx (θ • u.1) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnu]; exact hθ.ne')
  have hθv : ‖θ • v.1‖ = θ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hθ.le]
  refine surgeryMap_eq_of_topVec (c := θ⁻¹ * √(1 + θ ^ 2)) (by positivity) ?_
  rw [beltMap, topVec_ofSouth hne, hnu]
  show pair ((θ ^ 2)⁻¹ • cx (θ • u.1)) (conj (cx v.1)) = _ • tubeVec u.1 (θ • v.1)
  rw [tubeVec, hθv, smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  show _ = θ⁻¹ • pair (cx u.1) (conj (cx (θ • v.1)))
  rw [← pair_smul, map_smul, map_smul]
  congr 1
  · rw [smul_smul]
    congr 1
    field_simp
  · rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hθ.ne', Complex.ofReal_one, one_mul]

theorem isBeltSphere_belt : frame.IsBeltSphere surgeryMap belt := by
  refine ⟨beltMap, injective_beltMap.injOn, contMDiff_beltMap.contMDiffOn,
    fun q _ => bijective_mfderiv_beltMap q, belt_eq_image_beltMap, fun u v w θ hθ hw => ?_⟩
  rw [surgeryMap_beltMap u v hθ.1]
  show _ = frameFun (u, w.1)
  rw [hw]

/-- A point of the cylinder that is not a corner is a smooth point. -/
theorem not_corner {z : S3 × unitInterval}
    (hz : ¬(z.2 = 1 ∧ ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ frame.toFun p = z.1)) :
    ¬((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0) := by
  rintro ⟨h1, hb⟩
  have he : ‖wCoord z.1.1‖ = ‖zCoord z.1.1‖ := by
    unfold balance at hb
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  obtain ⟨p, hp, hv⟩ := exists_frame_eq he.le
  refine hz ⟨Subtype.ext h1, p, ?_, hp⟩
  rw [hv, he, div_self]
  intro h0
  have hs := norm_sq_eq z.1.1
  rw [norm_eq_of_mem_sphere, h0, he, h0] at hs
  norm_num at hs

/-- The outgoing end over the framed circle is the free side of the handle. -/
theorem outEnd_eq_handle {y : N3} (hy : y ∉ belt)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hp : frame.toFun p = surgeryMap y) :
    (traceBordism.outEnd y : Trace) = handle (‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ • p.1.1,
      ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖⁻¹ • p.2.1) := by
  set u := p.1.1
  set v := p.2.1
  have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere p.1
  have hvle : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  have he : tubeVec u v = ‖topVec y‖⁻¹ • topVec y :=
    (congrArg Subtype.val hp).trans (coe_surgeryMap y)
  have hk : 0 < ‖topVec y‖ * (√(1 + ‖v‖ ^ 2))⁻¹ :=
    mul_pos (norm_pos_iff.2 (topVec_ne_zero y)) (by positivity)
  have htop : topVec y = (‖topVec y‖ * (√(1 + ‖v‖ ^ 2))⁻¹) • handleVec (u, v) := by
    rw [← smul_smul, ← tubeVec, he, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (topVec_ne_zero y)), one_smul]
  have h1 := congrArg (fun x => ‖wCoord x‖) htop
  simp only [wCoord_topVec, Circle.norm_coe, wCoord_smul, wCoord_handleVec, norm_smul,
    RCLike.norm_conj, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hk.le] at h1
  have hv : 0 < ‖v‖ := pos_of_mul_pos_right (h1 ▸ one_pos) hk.le
  rw [eq_inv_of_mul_eq_one_left h1.symm] at htop
  have hbox : (‖v‖ • u, ‖v‖⁻¹ • v) ∈ handleBox :=
    ⟨mem_closedBall_zero_iff.2 (by rw [norm_smul, norm_norm, hu, mul_one]; exact hvle),
      mem_closedBall_zero_iff.2 (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv.ne'])⟩
  refine Subtype.ext ?_
  rw [val_outEnd, val_handle hbox, ← chart_topVec hy, htop]
  have hne : ‖v‖⁻¹ • cx u ≠ 0 :=
    smul_ne_zero (inv_ne_zero hv.ne') (norm_ne_zero_iff.1 (by simp [hu]))
  have h2 := chart_neg_pair hne (conj (‖v‖⁻¹ • cx v))
  rw [norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map, hu, mul_one, inv_pow, inv_inv,
    smul_smul, show ‖v‖ ^ 2 * ‖v‖⁻¹ = ‖v‖ by field_simp] at h2
  have e1 : ‖v‖⁻¹ • handleVec (u, v) = pair (‖v‖⁻¹ • cx u) (conj (‖v‖⁻¹ • cx v)) := by
    rw [show handleVec (u, v) = pair (cx u) (conj (cx v)) from rfl, ← pair_smul]
    simp [Complex.real_smul]
  have e2 : handleVec (‖v‖ • u, ‖v‖⁻¹ • v) = pair (‖v‖ • cx u) (conj (‖v‖⁻¹ • cx v)) := by
    rw [show handleVec (‖v‖ • u, ‖v‖⁻¹ • v) = pair (cx (‖v‖ • u)) (conj (cx (‖v‖⁻¹ • v))) from rfl,
      map_smul, map_smul]
  rw [e1, e2]
  exact h2.symm

/-- The trace is that of the framed great circle. -/
theorem isTraceWith_frame : frame.IsTraceWith endOrientation traceOrientation
    (Sum.elim traceBordism.inEnd traceBordism.outEnd) cyl handle := by
  have hb := (BordismB.isBoundary_outEnd traceBordism.bendIn).comp_sumSwap
  refine ⟨isClosedEmbedding_cyl, fun q hq => (contMDiffWithinAt_handle hq).continuousWithinAt,
    injOn_handle, range_cyl_union_image_handle,
    fun p => handle_eq_cyl (norm_eq_of_mem_sphere p.1) (mem_closedBall_zero_iff.1 p.2.2),
    fun z q hq h => norm_eq_one_of_cyl_eq hq h,
    fun z hz => ⟨contMDiffAt_cyl (not_corner hz), injective_mfderiv_cyl (not_corner hz)⟩,
    fun q hq _ => ⟨contMDiffWithinAt_handle hq, injective_mfderivWithin_handle hq⟩,
    fun x => inEnd_eq_cyl x,
    traceBordism.contMDiff_inEnd.sumElim traceBordism.contMDiff_outEnd, ?_, by simp,
    surgeryMap, belt, isBeltSphere_belt,
    fun y hy => (contMDiffAt_surgeryMap hy).contMDiffWithinAt, injOn_surgeryMap,
    fun y hy => preservesAt_surgeryMap hy, ?_, fun y hy hS => ?_, fun y hy p hp =>
      outEnd_eq_handle hy p hp⟩
  · have e : (traceBordism.bendIn.outEnd ∘ Sum.swap : sphereBased.carrier ⊕ sideBased.carrier →
        Trace) = Sum.elim traceBordism.inEnd traceBordism.outEnd := funext fun x => by
      cases x <;> rfl
    exact Eq.mp (congrArg (fun f : sphereBased.carrier ⊕ sideBased.carrier → Trace =>
      Manifold.Orientation.IsBoundary (I := 𝓡 3) (J := 𝓡∂ 4)
        ((-sphereBased.orientation).sum sideBased.orientation) f traceOrientation) e) hb
  · rw [image_surgeryMap, core_frame]
  · refine outEnd_eq_cyl hy (not_lt.1 fun h => hS ?_)
    have hw : ‖wCoord (surgeryMap y).1‖ ≤ ‖zCoord (surgeryMap y).1‖ := by
      rw [coe_surgeryMap, zCoord_smul, wCoord_smul, norm_smul, norm_smul, wCoord_topVec,
        Circle.norm_coe]
      exact mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
    obtain ⟨p, hp, -⟩ := exists_frame_eq hw
    exact ⟨p, hp⟩

/-- The base point is off the closed tube of the great circle. -/
theorem basePoint_notMem_closedTube : basePoint ∉ (Knot.SphereTube.tube 0).closedTube := by
  intro h
  obtain ⟨i, ⟨s, z⟩, ⟨-, hz⟩, he⟩ := mem_iUnion.1 h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have e := congrArg (fun x : S3 => zCoord x.1) he
  simp only [coe_tube_zero, zCoord_smul, zCoord_pair, basePoint] at e
  rw [smul_eq_zero] at e
  rcases e with e | e
  · exact absurd e (by positivity)
  · exact Complex.exp_ne_zero _ e

/-- The framed great circle in the coordinates of its tube. -/
theorem frame_eq_tube (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {t : ℝ} (h0 : u.1 0 = Real.cos t)
    (h1 : u.1 1 = Real.sin t) :
    frame.toFun (u, v) = Knot.SphereTube.tube 0 0 (t, ⟨v.1 0, -(v.1 1)⟩) := by
  refine Subtype.ext ?_
  have hv : ‖(⟨v.1 0, -(v.1 1)⟩ : ℂ)‖ = ‖v.1‖ := by
    rw [show (⟨v.1 0, -(v.1 1)⟩ : ℂ) = conj (cx v.1) by rw [cx_eq]; rfl, RCLike.norm_conj,
      LinearIsometryEquiv.norm_map]
  show tubeVec u.1 v.1 = _
  rw [coe_tube_zero, hv, tubeVec]
  congr 1
  ext i
  fin_cases i <;> simp [handleVec, pair, cx_eq, h0, h1, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The tube of the dual knot. -/
def dualMap (p : ℝ × ℂ) : N3 :=
  ofSouth ((Circle.exp (-p.1) : ℂ) * p.2, Circle.exp (-p.1))

theorem contMDiff_dualMap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ dualMap := by
  have he : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 1) ∞ fun p : ℝ × ℂ => Circle.exp (-p.1) :=
    contMDiff_circleExp.comp (contDiff_neg.contMDiff.comp contMDiff_fst)
  exact contMDiff_ofSouth.comp ((((contDiff_fst.mul contDiff_snd).contMDiff).comp
    ((contMDiff_circleVal.comp he).prodMk_space contMDiff_snd)).prodMk he)

/-- The coordinates of a point of the dual tube. -/
def dualInv (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ := (wCoord x, conj (wCoord x) * zCoord x)

theorem dualInv_dualMap (p : ℝ × ℂ) :
    dualInv (southVec (dualMap p)) = ((Circle.exp (-p.1) : ℂ), p.2) := by
  rw [dualMap, southVec_ofSouth, dualInv, wCoord_pair, zCoord_pair, ← mul_assoc,
    Complex.conj_mul', Circle.norm_coe]
  simp

theorem injective_mfderiv_dualMap (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) dualMap p) := by
  have hd : HasDerivAt (fun s : ℝ => (Circle.exp (-s) : ℂ))
      (-(Complex.I * (Circle.exp (-p.1) : ℂ))) p.1 := by
    have h := ((hasDerivAt_id p.1).neg.ofReal_comp.mul_const Complex.I).cexp
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [Circle.coe_exp, Complex.exp_neg]; ring
    · simp [Circle.coe_exp, Complex.exp_neg]
  refine injective_mfderiv_of_leftInverse (ι := fun q : ℝ × ℂ => ((Circle.exp (-q.1) : ℂ), q.2))
    ((contMDiff_dualMap p).mdifferentiableAt (by simp))
    (L := dualInv ∘ southVec) ((DifferentiableAt.mdifferentiableAt ?_).comp _
      ((contMDiffAt_southVec _).mdifferentiableAt (by simp)))
    (Eventually.of_forall dualInv_dualMap)
    (injective_mfderiv_prodVec (g := fun w : ℂ => w) hd.differentiableAt.mdifferentiableAt ?_
      mdifferentiableAt_id ?_)
  · exact (contDiff_wCoord.differentiable (by simp) _).prodMk
      ((Complex.conjCLE.differentiableAt.comp _ (contDiff_wCoord.differentiable (by simp) _)).mul
        (contDiff_zCoord.differentiable (by simp) _))
  · rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    intro v w h
    have h' : (show ℝ from v) • (-(Complex.I * (Circle.exp (-p.1) : ℂ))) =
        (show ℝ from w) • (-(Complex.I * (Circle.exp (-p.1) : ℂ))) := h
    exact smul_left_injective ℝ
      (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _))) h'
  · show Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id p.2)
    rw [mfderiv_id]
    exact fun v w h => h

theorem dualMap_add_two_pi (t : ℝ) (z : ℂ) : dualMap (t + 2 * Real.pi, z) = dualMap (t, z) := by
  have h : Circle.exp (-(t + 2 * Real.pi)) = Circle.exp (-t) :=
    Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  simp only [dualMap, h]

theorem dualMap_injective {s t : ℝ} {w w' : ℂ} (h : dualMap (s, w) = dualMap (t, w')) :
    w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have e := (dualInv_dualMap (s, w)).symm.trans
    ((congrArg (fun y => dualInv (southVec y)) h).trans (dualInv_dualMap (t, w')))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (Prod.ext_iff.1 e).1)
  exact ⟨(Prod.ext_iff.1 e).2, -m, by push_cast; linarith⟩

/-- The dual knot. -/
def dualKnot : Knot.Link (𝓡 3) sideBased.carrier 1 where
  toFun _ t := dualMap (t, 0)
  contMDiff' _ := contMDiff_dualMap.comp (contMDiff_id.prodMk contMDiff_const)
  periodic' _ t := dualMap_add_two_pi t 0
  mfderiv_ne_zero' _ t := by
    intro h
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun s : ℝ => (s, (0 : ℂ))) t :=
      mdifferentiableAt_id.prodMk mdifferentiableAt_const
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (dualMap ∘ fun s : ℝ => (s, (0 : ℂ))) t (show ℝ from 1) = 0 :=
      congrArg (fun L => L (show ℝ from 1)) h
    rw [mfderiv_comp t ((contMDiff_dualMap _).mdifferentiableAt (by simp)) hc,
      mfderiv_prod_left] at h1
    have h2 := injective_mfderiv_dualMap (t, 0) (h1.trans (map_zero _).symm)
    exact one_ne_zero (Prod.ext_iff.1 h2).1
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (dualMap_injective h).2⟩

/-- The tube of the dual knot. -/
def dualTube : Knot.Tube dualKnot where
  toFun _ := dualMap
  contMDiff' _ := contMDiff_dualMap
  periodic' _ t w := dualMap_add_two_pi t w
  mfderiv_injective' _ p := injective_mfderiv_dualMap p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, dualMap_injective h⟩
  core' _ _ := rfl

/-- Outside the solid tori the dual tube is the tube of the great circle with the framing of the
surgery triangle. -/
theorem outEnd_dualTube (t u θ : ℝ) :
    (traceBordism.outEnd (dualTube 0 (t, Complex.exp (Complex.exp u + (θ : ℂ) * Complex.I))) :
      Trace) = cyl (Knot.SphereTube.tube 0 0
        (θ - t, Complex.exp (Complex.exp u + ((-t : ℝ) : ℂ) * Complex.I)), 1) := by
  set R := Real.exp (Real.exp u) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hR1 : 1 < R := Real.one_lt_exp_iff.2 (Real.exp_pos _)
  have hexp : ∀ φ : ℝ, Complex.exp (Complex.exp u + (φ : ℂ) * Complex.I) =
      (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := fun φ => by
    rw [Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  have hnorm : ∀ φ : ℝ, ‖Complex.exp (Complex.exp u + (φ : ℂ) * Complex.I)‖ = R := fun φ => by
    rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hR0.le]
  let q : ℂ × Circle :=
    ((Circle.exp (-t) : ℂ) * Complex.exp (Complex.exp u + (θ : ℂ) * Complex.I), Circle.exp (-t))
  have hq : q.1 ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)
  have hn : ‖q.1‖ = R := by rw [norm_mul, Circle.norm_coe, one_mul, hnorm]
  have htop := topVec_ofSouth hq
  rw [hn] at htop
  have ha : ‖zCoord (topVec (ofSouth q))‖ ≤ 1 := by
    rw [htop, zCoord_pair, norm_smul, hn, norm_inv, norm_pow, Real.norm_of_nonneg hR0.le]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    nlinarith
  refine ((outEnd_eq_cyl (ofSouth_notMem_belt hq) ha).trans ?_)
  refine congrArg (fun x => cyl (x, 1)) (surgeryMap_eq_of_topVec
    (c := R⁻¹ * √(1 + R ^ 2)) (by positivity) ?_)
  rw [htop, coe_tube_zero, hnorm, smul_smul, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one,
    ← pair_smul, hexp]
  have e1 : (Circle.exp (-t) : ℂ) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := Circle.coe_exp _
  congr 1
  · show (R ^ 2)⁻¹ • q.1 = _
    simp only [q, e1, hexp, Complex.real_smul]
    rw [show ((θ - t : ℝ) : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    have : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    push_cast
    field_simp
  · show (Circle.exp (-t) : ℂ) = _
    rw [e1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hR0.ne',
      Complex.ofReal_one, one_mul]

end FloerAnalysis.UnknotTrace
