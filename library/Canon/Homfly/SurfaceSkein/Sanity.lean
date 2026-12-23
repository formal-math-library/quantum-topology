/-
Tests for the framed Homfly skein of a planar surface.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Homfly.AnnulusClosureMap
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Homfly.Annulus.TurnedLoop
import Canon.Lemmas.Homfly.Annulus.CoreNotTrivial
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.SplitCircleSkein
import Canon.Lemmas.Homfly.WritheForm
import Canon.Models.Homfly.FramedRing
import Canon.Lemmas.Knot.FramedTangleExamples
import Canon.Lemmas.Knot.FramedTangleRing
import Canon.Lemmas.Knot.PlaneCurves

/-!
# Tests for the framed Homfly skein of a planar surface

The completed standard pictures are tangles over the disc of radius `6`, so both relations hold
there; every framed tangle without ends in a ball is a tangle over the whole plane; linear forms
show that the skeins of the disc and of the plane are not zero; a circle beside a circle has the
value `(v⁻¹ - v) / z` by the two local relations alone, a circle beside nothing has it too, so
for invertible `z` the skein of the plane is free on the empty diagram; the closure wiring carries
the Hecke algebra into the skein of the annulus; the framing number tells isotopy
classes of circles apart, the core circle of an annulus is no trivial loop, and the writhe tells the classes of two framings of one circle apart; the classes of tangles span.
-/

noncomputable section

namespace Homfly.SurfaceSkeinSanity

open Set Metric Knot Knot.BallCurve AxisStrands
open scoped ContDiff

/-- The closed disc of radius `6`. -/
def disc : Set ℂ := closedBall 0 6

lemma disc_planar : Knot.IsPlanarSurface disc ∨ disc = univ :=
  Or.inl (PlaneCurve.closedBall_planar 0 (by norm_num))

lemma thickening_disc {p : EuclideanSpace ℝ (Fin 3)} (h : ‖p‖ < 6) : p ∈ thickening disc := by
  rw [thickening, mem_preimage, disc, interior_closedBall _ (by norm_num), mem_ball_zero_iff]
  refine lt_of_le_of_lt ?_ h
  rw [Complex.norm_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Complex.normSq_apply, shadow, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p 2)]

lemma onPlane_shadow {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 = 0) : onPlane (shadow p) = p := by
  ext k; fin_cases k <;> simp [onPlane, shadow, h]

lemma axis_height {n : ℕ} {d : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ i, d i = axisOne ∨ d i = axisTwo) (c : ℝ) :
    onPlane '' (shadow '' range fun i => c • d i) = range fun i => c • d i := by
  rw [image_image]
  refine (image_congr fun p hp => ?_).trans (image_id' _)
  obtain ⟨i, rfl⟩ := hp
  apply onPlane_shadow
  rcases hd i with h | h <;> simp [h, axisOne, axisTwo]

lemma strands_isTangle {n : ℕ} (S : Strands n) {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    (hI : (range fun i => (-6 : ℝ) • S.dirIn i) = PI)
    (hO : (range fun i => (6 : ℝ) • S.dirOut i) = PO) :
    IsSurfaceTangle disc (shadow '' PI) (shadow '' PO) (FramedCurves.ofBallTangle S.tangle) := by
  subst hI hO
  refine ⟨fun i => ⟨S.tangle.arc_contDiff i, S.tangle.arcFrame_contDiff i, fun t ht =>
      ⟨S.tangle.arc_deriv_ne_zero i t ht, S.tangle.arcFrame_ne_smul i t ht⟩⟩,
    fun j => j.elim0, S.tangle.arc_injective, fun j => j.elim0, fun _ j => j.elim0, ?_,
    fun j => j.elim0, ?_, ?_, S.tangle_ends⟩
  · exact fun i t ht => thickening_disc (mem_ball_zero_iff.1 (S.tangle.arc_mem_ball i t ht))
  · exact S.tangle.range_arc_zero.trans (axis_height (fun i => (S.isAxis i).1) _).symm
  · exact S.tangle.range_arc_one.trans (axis_height (fun i => (S.isAxis i).2) _).symm

/-- The inputs of the crossing: `-6` and `-6i`. -/
def ins : Set ℂ := shadow '' range fun i : Fin 2 => (-6 : ℝ) • ![axisOne, axisTwo] i

/-- The outputs of the crossing: `6` and `6i`. -/
def outs : Set ℂ := shadow '' range fun i : Fin 2 => (6 : ℝ) • ![axisOne, axisTwo] i

/-- The input of a single strand: `-6`. -/
def oneIn : Set ℂ := shadow '' range fun _ : Fin 1 => (-6 : ℝ) • axisOne

/-- The output of a single strand: `6`. -/
def oneOut : Set ℂ := shadow '' range fun _ : Fin 1 => (6 : ℝ) • axisOne

lemma ins_eq : ins = {⟨-6, 0⟩, ⟨0, -6⟩} := by
  ext w; simp [ins, shadow, axisOne, axisTwo, Fin.exists_fin_two, eq_comm]

lemma outs_eq : outs = {⟨6, 0⟩, ⟨0, 6⟩} := by
  ext w; simp [outs, shadow, axisOne, axisTwo, Fin.exists_fin_two, eq_comm]

lemma oneIn_eq : oneIn = {⟨-6, 0⟩} := by
  ext w; simp [oneIn, shadow, axisOne, eq_comm]

lemma oneOut_eq : oneOut = {⟨6, 0⟩} := by
  ext w; simp [oneOut, shadow, axisOne, eq_comm]

lemma mem_frontier_disc {w : ℂ} (h : Complex.normSq w = 36) : w ∈ frontier disc := by
  rw [disc, frontier_closedBall _ (by norm_num), mem_sphere_zero_iff_norm, Complex.norm_def, h]
  rw [show (36 : ℝ) = 6 * 6 by norm_num, Real.sqrt_mul_self (by norm_num)]

lemma cross_subset : ins ∪ outs ⊆ frontier disc := by
  rw [ins_eq, outs_eq]
  rintro w ((rfl | rfl) | (rfl | rfl)) <;> exact mem_frontier_disc (by norm_num [Complex.normSq_apply])

lemma cross_disjoint : Disjoint ins outs := by
  rw [ins_eq, outs_eq]
  simp [Complex.ext_iff]
  norm_num

lemma one_subset : oneIn ∪ oneOut ⊆ frontier disc := by
  rw [oneIn_eq, oneOut_eq]
  rintro w (rfl | rfl) <;> exact mem_frontier_disc (by norm_num [Complex.normSq_apply])

lemma one_disjoint : Disjoint oneIn oneOut := by
  rw [oneIn_eq, oneOut_eq]
  simp [Complex.ext_iff]
  norm_num

/-- The positive crossing over the disc. -/
def posTangle : {L // IsSurfaceTangle disc ins outs L} :=
  ⟨_, strands_isTangle (crossStrands 1 (Or.inl rfl)) rfl rfl⟩

/-- The negative crossing over the disc. -/
def negTangle : {L // IsSurfaceTangle disc ins outs L} :=
  ⟨_, strands_isTangle (crossStrands (-1) (Or.inr rfl)) rfl rfl⟩

/-- The oriented smoothing over the disc. -/
def smoothTangle : {L // IsSurfaceTangle disc ins outs L} :=
  ⟨_, strands_isTangle smoothStrands rfl (by
    ext p
    simp only [mem_range, Fin.exists_fin_two, smoothStrands, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact or_comm)⟩

/-- The straight strand with `k` turns of its parallel over the disc. -/
def twistTangle (k : ℤ) : {L // IsSurfaceTangle disc oneIn oneOut L} :=
  ⟨_, strands_isTangle (twistStrands k) rfl rfl⟩

lemma isChartIn_id : IsChartIn (thickening disc) id := by
  refine ⟨Skein.isOrientedBall_id, ?_⟩
  rw [image_id]
  intro p hp
  have b : ∀ k, p k ^ 2 ≤ 9 := fun k => by
    have := sq_le_sq' (abs_le.1 (hp k)).1 (abs_le.1 (hp k)).2
    linarith
  have hsq : ‖p‖ ^ 2 ≤ 27 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [b 0, b 1, b 2]
  exact thickening_disc (by nlinarith [norm_nonneg p])

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The crossing relation holds in the skein of the disc. -/
theorem crossing_relation :
    ((x⁻¹ : Rˣ) : R) • SurfaceSkein.mk disc_planar cross_subset cross_disjoint x v z posTangle -
        (x : R) • SurfaceSkein.mk disc_planar cross_subset cross_disjoint x v z negTangle =
      z • SurfaceSkein.mk disc_planar cross_subset cross_disjoint x v z smoothTangle := by
  have hmem : Finsupp.single (Quot.mk _ posTangle) ((x⁻¹ : Rˣ) : R) -
        Finsupp.single (Quot.mk _ negTangle) (x : R) -
          Finsupp.single (Quot.mk _ smoothTangle) z ∈
      skeinRelators (thickening disc) (IsSurfaceTangle disc ins outs) x v z := by
    refine Or.inl ⟨id, posTangle, negTangle, smoothTangle, isChartIn_id, ?_, ?_, ?_,
      Strands.agreeOff _ _ rfl rfl, Strands.agreeOff _ _ rfl ?_, rfl⟩
    · refine Strands.showsPicture _ ?_
      ext q
      simp [crossStrands, positiveCrossing, overCurve_one, underCurve_one, Fin.exists_fin_two]
    · refine Strands.showsPicture _ ?_
      ext q
      simp [crossStrands, negativeCrossing, overCurve_neg_one, underCurve_neg_one,
        Fin.exists_fin_two]
    · refine Strands.showsPicture _ ?_
      ext q
      simp [smoothStrands, orientedSmoothing, Fin.exists_fin_two]
    · ext p
      simp only [crossStrands, smoothStrands, mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact or_comm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl ?_))
  simpa [Finsupp.smul_single] using hmem

/-- A positive curl is `x v⁻¹` times the straight strand in the skein of the disc; pulled straight it
turns the parallel as a right-handed screw: on the way along the first axis the parallel leaves
the vertical towards the negative second axis. -/
theorem framing_relation :
    twistFrame 1 (-1 / 2) 1 < 0 ∧
    SurfaceSkein.mk disc_planar one_subset one_disjoint x v z (twistTangle 1) =
      ((x : R) * (v⁻¹ : Rˣ)) •
        SurfaceSkein.mk disc_planar one_subset one_disjoint x v z (twistTangle 0) := by
  refine ⟨?_, ?_⟩
  · have hlt : Real.smoothTransition (1 / 4) < 1 / 2 := by
      have h2 : expNegInvGlue (1 / 4) < expNegInvGlue (1 - 1 / 4) := by norm_num [expNegInvGlue]
      have h1 : 0 < expNegInvGlue (1 / 4) := expNegInvGlue.pos_of_pos (by norm_num)
      rw [Real.smoothTransition, div_lt_iff₀ (by linarith)]
      linarith
    have h0 := Real.smoothTransition.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have hsin : 0 < Real.sin (2 * Real.pi * Real.smoothTransition (1 / 4)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have h4 : ((-1 / 2 : ℝ) + 1) / 2 = 1 / 4 := by norm_num
    simpa [twistFrame, h4] using hsin
  have hmem : Finsupp.single (Quot.mk _ (twistTangle 1)) (1 : R) -
        Finsupp.single (Quot.mk _ (twistTangle 0)) ((x : R) * (v⁻¹ : Rˣ)) ∈
      skeinRelators (thickening disc) (IsSurfaceTangle disc oneIn oneOut) x v z :=
    Or.inr ⟨id, twistTangle 1, twistTangle 0, isChartIn_id,
      Strands.showsPicture _ (iUnion_const (twistedStrand 1)),
      Strands.showsPicture _ (iUnion_const (twistedStrand 0)), Strands.agreeOff _ _ rfl rfl, rfl⟩
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl ?_))
  simpa [Finsupp.smul_single] using hmem

/-- For `v = x` and `z = x⁻¹ - x` the straight strand is not zero in the skein of the disc. -/
theorem strand_ne_zero [Nontrivial R] (hv : v = x) (hz : z = ((x⁻¹ : Rˣ) : R) - x) :
    SurfaceSkein.mk disc_planar one_subset one_disjoint x v z (twistTangle 0) ≠ 0 := fun h => by
  have hle : Submodule.span R (skeinRelators (thickening disc)
      (IsSurfaceTangle disc oneIn oneOut) x v z ∪
        loopRelators (thickening disc) (IsSurfaceTangle disc oneIn oneOut) v z) ≤
      LinearMap.ker (Finsupp.linearCombination R fun _ => (1 : R)) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩) |
      ⟨φ, T, T', -, -, -, -, rfl⟩) <;>
      simp [hz, hv]
  have h1 := hle ((Submodule.Quotient.mk_eq_zero _).1 h)
  simp at h1

/-- The strand pushed upwards over the disc. -/
def bentTangle (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : {L // IsSurfaceTangle disc oneIn oneOut L} :=
  ⟨_, strands_isTangle (bentStrands u hu) rfl rfl⟩

/-- Tangles count up to isotopy: the strand pushed upwards is another tangle, with a point at
height `1` over the centre, and has the class of the straight one in the skein. -/
theorem isotopic_bent :
    (∃ q ∈ (bentTangle 1 (by simp)).1.points, q.1 = vec 0 0 1) ∧
      (∀ q ∈ (bentTangle 0 (by simp)).1.points, q.1 ≠ vec 0 0 1) ∧
        SurfaceSkein.mk disc_planar one_subset one_disjoint x v z (bentTangle 0 (by simp)) =
          SurfaceSkein.mk disc_planar one_subset one_disjoint x v z (bentTangle 1 (by simp)) := by
  have hiso : FramedCurves.Isotopic _ (bentTangle 0 (by simp)) (bentTangle 1 (by simp)) := by
    refine ⟨1, 0, fun u _ t => overCurve u (12 * t - 6), fun _ _ _ => vertical,
      fun _ j => j.elim0, fun _ j => j.elim0, fun _ => ⟨?_, contDiff_const⟩, fun j => j.elim0,
      fun u hu => (bentTangle u hu).2, rfl, rfl⟩
    exact contDiff_vec (by fun_prop) contDiff_const
      (contDiff_fst.mul (Skein.contDiff_hill.comp (by fun_prop)))
  refine ⟨?_, ?_, congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
    (Quot.sound hiso)⟩
  · refine ⟨(overCurve 1 0, (1 : ℝ) • deriv (overCurve 1) 0,
      (1 : ℝ) • vertical + (0 : ℝ) • deriv (overCurve 1) 0), ?_, by
        simp [overCurve, Skein.hill_zero]⟩
    show _ ∈ (FramedCurves.ofBallTangle (bentStrands 1 _).tangle).points
    rw [Strands.points_eq]
    exact mem_iUnion.2 ⟨0, 0, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩
  · intro q hq
    change q ∈ (FramedCurves.ofBallTangle (bentStrands 0 _).tangle).points at hq
    rw [Strands.points_eq, mem_iUnion] at hq
    obtain ⟨-, t, -, a, e, b, -, -, rfl⟩ := hq
    simp [bentStrands, overCurve, vec_eq_iff]

/-- Linking the notion to tangles in balls: a framed tangle without ends in a ball is a tangle
over the whole plane. -/
theorem ballTangle_isSurfaceTangle {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    (T : FramedBallTangle c r ∅ ∅) :
    IsSurfaceTangle univ ∅ ∅ (FramedCurves.ofBallTangle T) := by
  have h0 := T.range_arc_zero
  refine ⟨fun i => ⟨T.arc_contDiff i, T.arcFrame_contDiff i, fun t ht =>
      ⟨T.arc_deriv_ne_zero i t ht, T.arcFrame_ne_smul i t ht⟩⟩,
    fun j => ⟨T.circle_contDiff j, T.circleFrame_contDiff j, T.circle_periodic j,
      T.circleFrame_periodic j, fun t => ⟨T.circle_deriv_ne_zero j t, T.circleFrame_ne_smul j t⟩⟩,
    T.arc_injective, T.circle_injective, T.arc_ne_circle,
    fun i t _ => by simp [thickening], fun j t => by simp [thickening],
    h0.trans (image_empty _).symm, T.range_arc_one.trans (image_empty _).symm,
    fun i => absurd (h0.subset (mem_range_self i)) (notMem_empty _)⟩

/-- The empty diagram of the plane. -/
def emptyDiagram : {L // IsSurfaceTangle univ ∅ ∅ L} :=
  ⟨_, ballTangle_isSurfaceTangle Knot.FramedExample.void⟩

/-- An unknot of the plane. -/
def unknotDiagram : {L // IsSurfaceTangle univ ∅ ∅ L} :=
  ⟨_, ballTangle_isSurfaceTangle
    (Knot.FramedExample.ringTangle (1 / 2) (by norm_num) (by norm_num))⟩

/-- The unknot with a parallel that makes one full turn about it. -/
def turnedRing : FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 ∅ ∅ :=
  { Knot.FramedExample.ringTangle (1 / 2) (by norm_num) (by norm_num) with
    circleFrame := fun _ t => vec (Real.cos (2 * Real.pi * t))
      (Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))
      (Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t))
    circleFrame_contDiff := fun _ => contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)
    circleFrame_periodic := fun _ t => by
      simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    circleFrame_ne_smul := fun _ t a => by
      show _ ≠ a • deriv (ring (1 / 2)) t
      rw [deriv_ring, smul_vec, Ne, vec_eq_iff]
      rintro ⟨h0, -, h2⟩
      have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [mul_zero] at h0
      rw [h0] at hs h2
      nlinarith }

/-- The unknot of the plane with one turn of its parallel. -/
def turnedDiagram : {L // IsSurfaceTangle univ ∅ ∅ L} :=
  ⟨_, ballTangle_isSurfaceTangle turnedRing⟩

/-- The velocity of the unknot, run with period `2π`. -/
lemma deriv_unknot (t : ℝ) : deriv (circleCurve unknotDiagram.2 (0 : Fin 1)).f t =
    vec 0 (-(1 / 2 * Real.sin t)) (1 / 2 * Real.cos t) := by
  show deriv (fun t => ring (1 / 2) (t / (2 * Real.pi))) t = _
  have hπ : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  rw [(hasDerivAt_rescale (contDiff_ring _) t).deriv, deriv_ring, smul_vec, vec_eq_iff, hπ]
  refine ⟨by simp, ?_, ?_⟩ <;> field_simp

/-- The parallel of the turned unknot, run with period `2π`. -/
lemma field_turned (t : ℝ) : (circleCurve turnedDiagram.2 (0 : Fin 1)).ν t =
    Real.cos t • (circleCurve unknotDiagram.2 (0 : Fin 1)).ν t +
      Real.sin t • vec 0 (Real.cos t) (Real.sin t) := by
  have hπ : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  show vec _ _ _ = Real.cos t • vec 1 0 0 + Real.sin t • vec 0 (Real.cos t) (Real.sin t)
  ext k; fin_cases k <;> simp [vec, hπ]

/-- The frame of the unknot made of velocity, parallel and radius is positive. -/
lemma unknot_frame_pos (t : ℝ) :
    0 < Linking.Framing.D3 (deriv (circleCurve unknotDiagram.2 (0 : Fin 1)).f t)
      ((circleCurve unknotDiagram.2 (0 : Fin 1)).ν t) (vec 0 (Real.cos t) (Real.sin t)) := by
  have hν : (circleCurve unknotDiagram.2 (0 : Fin 1)).ν t = vec 1 0 0 := rfl
  rw [deriv_unknot, hν, Linking.Framing.D3_eq]
  have := Real.sin_sq_add_cos_sq t
  simp [vec]
  nlinarith

/-- Isotopic diagrams have one class in the skein of the plane, and isotopy keeps the framing: the
unknot with a full turn of its parallel is not isotopic to the unknot without turns. -/
theorem isotopy_keeps_framing :
    (∀ L L' : {L // IsSurfaceTangle univ ∅ ∅ L}, FramedCurves.Isotopic _ L L' →
        SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z L =
          SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z L') ∧
      ¬ FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅) turnedDiagram unknotDiagram := by
  refine ⟨fun L L' h => congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
    (Quot.sound h), fun h => ?_⟩
  have i1 : Subsingleton (Fin turnedDiagram.1.2.1) := (inferInstance : Subsingleton (Fin 1))
  have i2 : Subsingleton (Fin unknotDiagram.1.2.1) := (inferInstance : Subsingleton (Fin 1))
  exact Linking.Framing.FramedCurve.framing_ne_of_fullTurn
    (circleCurve unknotDiagram.2 (0 : Fin 1)) (circleCurve turnedDiagram.2 (0 : Fin 1)) _ rfl
    unknot_frame_pos field_turned
    (framing_eq_of_isotopic (L := turnedDiagram) (L' := unknotDiagram) (0 : Fin 1) (0 : Fin 1) h)

/-- For `z = v⁻¹ - v` a linear form takes every diagram without marked points to `(x v⁻¹)` to the
power of its writhe: the handedness of the crossings and the direction of the curl fit together. -/
theorem exists_writhe_form (F : Set ℂ) (hF : Knot.IsPlanarSurface F ∨ F = univ)
    (hz : z = (↑v⁻¹ : R) - v) :
    ∃ f : SurfaceSkein F ∅ ∅ hF (by simp) (by simp) x v z →ₗ[R] R,
      ∀ L, f (SurfaceSkein.mk hF (by simp) (by simp) x v z L) =
        (((x * v⁻¹) ^ L.1.writhe : Rˣ) : R) := by
  obtain ⟨g, hg⟩ := exists_writheForm (F := F) x v hz
  exact ⟨g, fun L => hg L⟩

/-- The framing is kept: two diagrams of the plane with one underlying oriented circle and different
parallels differ in the skein. -/
theorem exists_framings_ne :
    ∃ T T' : {L // IsSurfaceTangle (univ : Set ℂ) ∅ ∅ L},
      (fun q => (q.1, q.2.1)) '' T.1.points = (fun q => (q.1, q.2.1)) '' T'.1.points ∧
      SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 T ≠
        SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 T' := by
  have hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior (univ : Set ℂ) := fun _ _ _ => by simp
  have h : Braid.IsConfLoop (1 : Equiv.Perm (Fin 1)) (fun _ _ => 1) (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const, fun _ => contDiff_const, fun _ _ => one_pos,
      fun _ a b _ _ => Subsingleton.elim a b, fun _ _ => rfl, fun _ _ => rfl⟩
  have hα := AnnulusLoop.isTurning_stdTurning (1 : Equiv.Perm (Fin 1)) fun _ => 1
  have hf : ∀ k : Fin 1, ∃! c : Fin 1, (1 : Equiv.Perm (Fin 1)).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩,
    ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩, ?_, ?_⟩
  · ext q
    constructor
    all_goals
      rintro ⟨p, hp, rfl⟩
      rcases hp with hp | hp <;> obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      · exact i.elim0
      · obtain ⟨t, -, a, e, b, ha, he, rfl⟩ := hp
        exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, t, mem_univ _, a, e, b, ha, he, rfl⟩), rfl⟩
  · intro hc
    have e := AnnulusLoop.proj_turnedClass (hF := hF) (Units.mk0 (2 : ℚ) two_ne_zero) 1 0 h hα
    rw [← AnnulusLoop.mk_eq_turnedClass (hF := hF) h hα
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩)
        (AnnulusLoop.points_turnedCurves h hα hf),
      ← AnnulusLoop.mk_eq_loopClass (hF := hF) h
        (L := ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩)
        (AnnulusLoop.points_curves h hf)] at e
    simp [ClosedSkein.proj] at e
    obtain ⟨f, hf'⟩ := exists_writheForm (F := (univ : Set ℂ)) (Units.mk0 (2 : ℚ) two_ne_zero) 1
      (z := (0 : ℚ)) (by simp)
    have h2 : ClosedSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
        ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩ =
      ClosedSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
        ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩ := hc
    have e2 : ClosedSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
        ⟨_, AnnulusLoop.isSurfaceTangle_turnedCurves hF h hα hf⟩ =
      (2 : ℚ) • ClosedSkein.mk (Units.mk0 (2 : ℚ) two_ne_zero) 1 0
        ⟨_, AnnulusLoop.isSurfaceTangle_curves hF h hf⟩ := e
    have h3 := congrArg f (h2.symm.trans e2)
    rw [map_smul, hf', smul_eq_mul] at h3
    simp at h3
    linarith [zpow_pos (two_pos (α := ℚ))
      (AnnulusLoop.curves (1 : Equiv.Perm (Fin 1)) (fun _ _ => (1 : ℝ)) (fun _ _ => 0) id).writhe]

/-- A circle beside a non-empty diagram has the value `(v⁻¹ - v) / z` by the crossing and curl
relations alone, so there the third relation of the skein adds nothing: the closure in the plane
of two straight strands is that multiple of the closure of one. -/
theorem circle_beside_circle :
    ∃ T T' : {L // IsSurfaceTangle (univ : Set ℂ) ∅ ∅ L},
      Quot.mk _ T = AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1) ∧
      Quot.mk _ T' = AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 2) ∧
      Finsupp.single (Quot.mk _ T') z - Finsupp.single (Quot.mk _ T) ((↑v⁻¹ : R) - v) ∈
        Submodule.span R (skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z) ∧
      z • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z T' =
        ((↑v⁻¹ : R) - v) • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z T := by
  obtain ⟨T, hT⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1))
  obtain ⟨T', hT'⟩ := Quot.exists_rep
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 2))
  have h := single_two_sub_single_one_mem x v z
  rw [← hT, ← hT'] at h
  refine ⟨T, T', hT, hT', h, sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero _).2 ?_)⟩
  simpa [Finsupp.smul_single] using Submodule.span_mono subset_union_left h

/-- In the plane the flat circle and the empty diagram are related by a relator of trivial
loops. -/
lemma circle_eq_smul_empty (E O : {L // IsSurfaceTangle (univ : Set ℂ) ∅ ∅ L})
    (hE : E.1.points = ∅)
    (hO : O.1.points = framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ) :
    z • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z O =
      ((↑v⁻¹ : R) - v) • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z E := by
  have hball : ∀ q ∈ O.1.points, q.1 ∈ Skein.standardBall := by
    rw [hO]
    rintro q ⟨t, -, a, e, b, -, -, rfl⟩ k
    show |Knot.unknotCurve t k| ≤ 3
    fin_cases k <;> simp [Knot.unknotCurve] <;>
      linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t]
  have hmem : Finsupp.single (Quot.mk _ E) ((↑v⁻¹ : R) - v) - Finsupp.single (Quot.mk _ O) z ∈
        loopRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) v z := by
    refine ⟨id, _, _, ⟨Skein.isOrientedBall_id, fun p _ => by simp [thickening]⟩, ?_, ?_, ?_, rfl⟩
    · show _ ∩ _ = _
      rw [hE]
      simp
    · show _ ∩ _ = _
      rw [hO]
      simp
    · show _ \ _ = _ \ _
      rw [hE]
      ext q
      simpa using hball q
  symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
  simpa [Finsupp.smul_single] using hmem

/-- A circle beside the empty diagram has the same value, `z O = (v⁻¹ - v) ∅` in the plane, for
every drawing of the empty diagram and of the flat circle without crossings. -/
theorem unknot_value : ∀ {R : Type} [CommRing R] (x v : Rˣ) (z : R)
    (E O : {L // IsSurfaceTangle (univ : Set ℂ) ∅ ∅ L}), E.1.points = ∅ →
    O.1.points = framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ →
    z • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z O =
      ((↑v⁻¹ : R) - v) • SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z E := by
  intro R _ x v z E O hE hO
  exact circle_eq_smul_empty x v z E O hE hO

open PlaneCircle in
/-- The source's plane.  For invertible `z` the skein of the plane is free on the empty diagram:
some isomorphism with the scalars is `1` on it, every diagram is a multiple of it, and an unknot
without crossings goes to `(v⁻¹ - v) / z`. -/
theorem plane_example (hz : IsUnit z) :
    ∃ f : SurfaceSkein (univ : Set ℂ) ∅ ∅ (Or.inr rfl) (by simp) (by simp) x v z ≃ₗ[R] R,
      f (SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z (ClosedLink.empty univ)) = 1 ∧
      z * f (SurfaceSkein.mk (Or.inr rfl) (by simp) (by simp) x v z
          ⟨circle, isSurfaceTangle_circle⟩) = (↑v⁻¹ : R) - v := by
  have key : ∀ a : ClosedSkein (univ : Set ℂ) x v z,
      planeValue x v hz a • ClosedSkein.mk x v z (ClosedLink.empty univ) = a := by
    intro a
    induction a using ClosedSkein.induction_mk with
    | zero => simp
    | add a b ha hb => rw [map_add, add_smul, ha, hb]
    | smul r D =>
      obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty x v z hz.val_inv_mul D
      rw [hc, map_smul, map_smul, planeValue_empty]
      simp [smul_smul]
  let e : ClosedSkein (univ : Set ℂ) x v z ≃ₗ[R] R :=
    LinearEquiv.ofLinearMap (planeValue x v hz)
      (LinearMap.toSpanSingleton R _ (ClosedSkein.mk x v z (ClosedLink.empty univ)))
      (LinearMap.ext_ring (by simp [planeValue_empty])) (LinearMap.ext key)
  refine ⟨e, planeValue_empty x v hz, ?_⟩
  show z * planeValue x v hz (ClosedSkein.mk x v z ⟨circle, isSurfaceTangle_circle⟩) = _
  have h : z • ClosedSkein.mk x v z (⟨circle, isSurfaceTangle_circle⟩ : ClosedLink univ) =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) :=
    circle_eq_smul_empty x v z _ _ ((points_eq_empty_iff _).2 ⟨rfl, rfl⟩) points_circle
  simpa [planeValue_empty] using congrArg (planeValue x v hz) h

/-- The wiring of the rectangle into the annulus: a linear map takes a braid in the Hecke
algebra, the skein of the rectangle, to the class in `S(A)` of its closed braid. -/
theorem closure_wiring (n : ℕ) :
    ∃ W : SkeinAlgebra R (↑x⁻¹ : R) z n →ₗ[R]
        SurfaceSkein Annulus.region ∅ ∅ Annulus.planar_or_univ_region (by simp) (by simp) x v z,
      ∀ (β : Braid.BraidGroup n) (D : ClosedLink Annulus.region),
        Quot.mk _ D = Annulus.closureClass β →
          W (SkeinAlgebra.ofBraid (↑x⁻¹ : R) z β) =
            SurfaceSkein.mk Annulus.planar_or_univ_region (by simp) (by simp) x v z D :=
  ⟨(LinearEquiv.refl R (ClosedSkein Annulus.region x v z)).toLinearMap.comp
      (Annulus.closure x v z n), fun β D hD => by
    refine (Annulus.closure_ofBraid x v z n β).trans ?_
    rw [Annulus.braidClosure, ← hD]
    rfl⟩

/-- Arcs run from the inputs to the outputs: the tangles over the unit disc from `-1` to `1`
include the diameter, and those from `1` to `-1` do not. -/
theorem axis_direction :
    IsSurfaceTangle (closedBall 0 1) {-1} {1} (FramedCurves.ofBallTangle
        (Knot.FramedExample.framedAxis (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
          fun _ => Or.inr one_ne_zero)) ∧
      ¬ IsSurfaceTangle (closedBall 0 1) {1} {-1} (FramedCurves.ofBallTangle
        (Knot.FramedExample.framedAxis (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
          fun _ => Or.inr one_ne_zero)) := by
  set T := Knot.FramedExample.framedAxis (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
    fun _ => Or.inr one_ne_zero
  refine ⟨⟨fun i => ⟨T.arc_contDiff i, T.arcFrame_contDiff i, fun t ht =>
      ⟨T.arc_deriv_ne_zero i t ht, T.arcFrame_ne_smul i t ht⟩⟩, fun j => j.elim0,
    T.arc_injective, fun j => j.elim0, fun _ j => j.elim0, fun i t ht => ?_, fun j => j.elim0,
    ?_, ?_, fun i => ⟨?_, ?_⟩⟩, ?_⟩
  · show chord 0 1 (vec 1 0 0) t ∈ thickening (closedBall 0 1)
    rw [thickening, mem_preimage, interior_closedBall _ one_ne_zero, mem_ball_zero_iff,
      chord_zero_one_vec, Complex.norm_def, Real.sqrt_lt' one_pos]
    simp [shadow, Complex.normSq_apply]
    nlinarith [ht.1, ht.2]
  · show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 0) = _
    rw [range_const, image_singleton, Knot.FramedExample.chord_axis_zero]
    congr 1
    ext k; fin_cases k <;> simp [onPlane]
  · show range (fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 1) = _
    rw [range_const, image_singleton, Knot.FramedExample.chord_axis_one]
    congr 1
    ext k; fin_cases k <;> simp [onPlane]
  · show vec 0 0 1 = vertical
    ext k; fin_cases k <;> simp [vertical]
  · show vec 0 0 1 = vertical
    ext k; fin_cases k <;> simp [vertical]
  · rintro ⟨-, -, -, -, -, -, -, h, -, -⟩
    have h' : chord 0 1 (vec 1 0 0) 0 ∈ onPlane '' {(1 : ℂ)} :=
      h ▸ mem_range_self (f := fun _ : Fin 1 => chord 0 1 (vec 1 0 0) 0) 0
    rw [image_singleton, mem_singleton_iff, Knot.FramedExample.chord_axis_zero] at h'
    have h2 := congrArg (fun q => q 0) h'
    simp [onPlane] at h2
    linarith

/-- Over a surface without interior there are no closed curves. -/
theorem no_circle_of_empty {Qin Qout : Set ℂ} (L : {L // IsSurfaceTangle ∅ Qin Qout L}) :
    L.1.2.1 = 0 := by
  obtain ⟨⟨m, n, C⟩, -, -, -, -, -, -, hc, -⟩ := L
  by_contra hn
  have := hc ⟨0, Nat.pos_of_ne_zero hn⟩ 0
  simp [thickening] at this

/-- The parallel is vertical at the ends: the diameter with a horizontal parallel is no tangle. -/
theorem horizontal_not_mem :
    ¬ IsSurfaceTangle (closedBall 0 1) {-1} {1} (FramedCurves.ofBallTangle
        (Knot.FramedExample.framedAxis (fun _ => 1) (fun _ => 0) contDiff_const contDiff_const
          fun _ => Or.inl one_ne_zero)) := by
  rintro ⟨-, -, -, -, -, -, -, -, -, h⟩
  have h2 := congrArg (fun q => q 2) (h (0 : Fin 1)).1
  simp [FramedCurves.ofBallTangle, Knot.FramedExample.framedAxis, vertical] at h2

/-- The same circle taken twice is no tangle: components do not meet. -/
theorem doubled_not_mem :
    ¬ IsSurfaceTangle univ ∅ ∅ ⟨0, 2, Fin.elim0, fun _ => (ring (1 / 2), fun _ => vec 1 0 0)⟩ := by
  rintro ⟨-, -, -, h, -⟩
  have := (h (0 : Fin 2) 1 0 (left_mem_Ico.2 one_pos) 0 (left_mem_Ico.2 one_pos) rfl).1
  simp at this

/-- Arcs stay over the interior of the surface: over a surface without interior there are no
arcs. -/
theorem no_arc_of_empty {Qin Qout : Set ℂ} (L : {L // IsSurfaceTangle ∅ Qin Qout L}) :
    L.1.1 = 0 := by
  obtain ⟨⟨m, n, C⟩, -, -, -, -, -, hc, -⟩ := L
  by_contra hm
  have := hc ⟨0, Nat.pos_of_ne_zero hm⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  simp [thickening] at this

/-- Two copies of one arc are no tangle: different arcs do not meet. -/
theorem doubled_arc_not_mem :
    ¬ IsSurfaceTangle univ {-1} {1}
      ⟨2, 0, fun _ => (chord 0 1 (vec 1 0 0), fun _ => vertical), Fin.elim0⟩ := by
  rintro ⟨-, -, h, -⟩
  have := (h (0 : Fin 2) 1 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) rfl).1
  simp at this

/-- An arc that meets a closed curve is no tangle: the diameter and a circle through its
midpoint. -/
theorem arc_meets_circle_not_mem :
    ¬ IsSurfaceTangle univ {-1} {1}
      ⟨1, 1, fun _ => (chord 0 1 (vec 1 0 0), fun _ => vertical),
        fun _ => (fun t => ring (1 / 2) t + vec 0 (-1 / 2) 0, fun _ => vec 1 0 0)⟩ := by
  rintro ⟨-, -, -, -, h, -⟩
  refine h (0 : Fin 1) (0 : Fin 1) (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ?_
  show chord 0 1 (vec 1 0 0) (1 / 2) = ring (1 / 2) 0 + vec 0 (-1 / 2) 0
  rw [chord_zero_one_vec]
  ext k; fin_cases k <;> simp [ring, vec]; norm_num

/-- The parallel is nowhere tangent: a circle framed by its velocity is no tangle. -/
theorem tangent_field_not_mem :
    ¬ IsSurfaceTangle univ ∅ ∅
      ⟨0, 1, Fin.elim0, fun _ => (ring (1 / 2), deriv (ring (1 / 2)))⟩ := by
  rintro ⟨-, h, -⟩
  exact ((h (0 : Fin 1)).2.2.2.2 0).2 1 (one_smul ℝ _).symm

/-- A closed curve closes up, and so does its parallel: the circle with the field
`(0, 0, 1 + t ^ 2)` is no tangle, nor is the straight line run as a closed curve. -/
theorem not_periodic_not_mem :
    ¬ IsSurfaceTangle univ ∅ ∅
        ⟨0, 1, Fin.elim0, fun _ => (ring (1 / 2), fun t => vec 0 0 (1 + t ^ 2))⟩ ∧
      ¬ IsSurfaceTangle univ ∅ ∅
        ⟨0, 1, Fin.elim0, fun _ => (fun t => vec t 0 0, fun _ => vertical)⟩ := by
  constructor <;> rintro ⟨-, h, -⟩
  · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) ((h (0 : Fin 1)).2.2.2.1 0)
    simp [vec] at h1
  · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) ((h (0 : Fin 1)).2.2.1 0)
    simp [vec] at h1

/-- Every distinguished point is an end of an arc: with two marked points the empty curves are no
tangle. -/
theorem empty_not_mem :
    ¬ IsSurfaceTangle (closedBall 0 1) {-1} {1} ⟨0, 0, Fin.elim0, Fin.elim0⟩ := by
  rintro ⟨-, -, -, -, -, -, -, h, -, -⟩
  have h1 : onPlane (-1) ∈ onPlane '' ({-1} : Set ℂ) := mem_image_of_mem _ rfl
  obtain ⟨i, -⟩ := h.symm.subset h1
  exact i.elim0

/-- A closed curve does not return to a point within a period: a circle run twice is no tangle. -/
theorem double_turn_not_mem :
    ¬ IsSurfaceTangle univ ∅ ∅
      ⟨0, 1, Fin.elim0, fun _ => (fun t => ring (1 / 2) (2 * t), fun _ => vec 1 0 0)⟩ := by
  rintro ⟨-, -, -, h, -⟩
  have := (h (0 : Fin 1) (0 : Fin 1) 0 (left_mem_Ico.2 one_pos) (1 / 2)
    ⟨by norm_num, by norm_num⟩ (by
      show ring (1 / 2) (2 * 0) = ring (1 / 2) (2 * (1 / 2))
      norm_num [← ring_periodic (1 / 2) 0])).2
  norm_num at this

/-- Only the ends of arcs lie over the boundary: a circle that touches the boundary of a disc is no
tangle over the disc. -/
theorem boundary_circle_not_mem :
    ¬ IsSurfaceTangle (closedBall 0 (1 / 2)) ∅ ∅
      ⟨0, 1, Fin.elim0, fun _ => (ring (1 / 2), fun _ => vec 1 0 0)⟩ := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  have h1 := h (0 : Fin 1) 0
  rw [thickening, mem_preimage, interior_closedBall _ (by norm_num), mem_ball_zero_iff,
    Complex.norm_def] at h1
  simp [shadow, ring, Complex.normSq_apply] at h1

/-- The parallel of an arc is nowhere tangent: a diameter whose parallel turns into its direction
half-way is no tangle. -/
theorem tangent_arc_not_mem :
    ¬ IsSurfaceTangle univ {-1} {1}
      ⟨1, 0, fun _ => (fun t => vec (2 * t - 1) 0 0,
        fun t => vec (4 * t * (1 - t)) 0 ((2 * t - 1) ^ 2)), Fin.elim0⟩ := by
  rintro ⟨h, -⟩
  have hd : deriv (fun t : ℝ => vec (2 * t - 1) 0 0) (1 / 2) = vec 2 0 0 :=
    (hasDerivAt_vec (by simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1)
      (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)).deriv
  refine ((h (0 : Fin 1)).2.2 (1 / 2) ⟨by norm_num, by norm_num⟩).2 (1 / 2) ?_
  show vec _ _ _ = (1 / 2 : ℝ) • deriv (fun t : ℝ => vec (2 * t - 1) 0 0) (1 / 2)
  rw [hd, smul_vec, vec_eq_iff]
  norm_num

/-- Closed curves are immersed: a curve with cusps, the astroid, is no tangle. -/
theorem astroid_not_mem :
    ¬ IsSurfaceTangle univ ∅ ∅ ⟨0, 1, Fin.elim0, fun _ => (fun t =>
      vec 0 (Real.cos (2 * Real.pi * t) ^ 3) (Real.sin (2 * Real.pi * t) ^ 3),
      fun _ => vec 1 0 0)⟩ := by
  rintro ⟨-, h, -⟩
  refine ((h (0 : Fin 1)).2.2.2.2 0).1 ?_
  have ha : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  refine ((hasDerivAt_vec (hasDerivAt_const _ 0) (ha.cos.pow 3) (ha.sin.pow 3)).deriv).trans ?_
  simp [vec_zero]

/-- The skein consists of the linear combinations of tangles: their classes span it, and `r` times
the class of a tangle is the class of the combination with the one coefficient `r`. -/
theorem linear_combinations {F Qin Qout : Set ℂ} (hF : Knot.IsPlanarSurface F ∨ F = univ)
    (hQ : Qin ∪ Qout ⊆ frontier F) (hd : Disjoint Qin Qout) :
    Submodule.span R (range (SurfaceSkein.mk hF hQ hd x v z)) = ⊤ ∧
      ∀ (r : R) (L : {L // IsSurfaceTangle F Qin Qout L}),
        Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) r) =
          r • SurfaceSkein.mk hF hQ hd x v z L := by
  have h : ∀ (r : R) (L : {L // IsSurfaceTangle F Qin Qout L}),
      Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) r) =
        r • SurfaceSkein.mk hF hQ hd x v z L := fun r L => by
    unfold SurfaceSkein.mk
    rw [← Finsupp.smul_single_one]
    rfl
  refine ⟨eq_top_iff.2 fun a _ => ?_, h⟩
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  induction c using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single q r =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep q
    exact (h r L).symm ▸ Submodule.smul_mem _ r (Submodule.subset_span (mem_range_self L))

/-- A loop is trivial only inside the surface: in the skein of the annulus `1 ≤ ‖w‖ ≤ 2` the circle
of radius `3 / 2` around the hole is no multiple of the empty diagram. -/
theorem core_ne_smul_empty :
    ∀ (E O : {L // IsSurfaceTangle (closedBall (0 : ℂ) 2 \ ball 0 1) ∅ ∅ L}), E.1.points = ∅ →
      O.1.points = framedPointsOn (fun t => Braid.ClosedBraid.cyl (3 / 2, 0) (2 * Real.pi * t))
        (fun _ => vertical) univ →
      ∀ c : ℚ,
        SurfaceSkein.mk (Or.inl (PlaneCurve.annulus_planar one_pos one_lt_two)) (by simp) (by simp)
            (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2) O ≠
          c • SurfaceSkein.mk (Or.inl (PlaneCurve.annulus_planar one_pos one_lt_two)) (by simp)
            (by simp) (1 : ℚˣ) (Units.mk0 2 two_ne_zero) (3 / 2) E := by
  intro E O hE hO c
  have h1 : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle (closedBall (0 : ℂ) 2 \ ball 0 1) ∅ ∅))
      E = Quot.mk _ (ClosedLink.empty _) :=
    AnnulusLoop.mk_eq_of_points_eq (hE.trans ((points_eq_empty_iff _).2 ⟨rfl, rfl⟩).symm)
  have h2 : Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle (closedBall (0 : ℂ) 2 \ ball 0 1) ∅ ∅))
      O = Quot.mk _ Annulus.coreCircle :=
    AnnulusLoop.mk_eq_of_points_eq (hO.trans (by ext q; simp [FramedCurves.points, Annulus.coreCircle]))
  unfold SurfaceSkein.mk
  rw [h1, h2]
  exact Annulus.mk_coreCircle_ne_smul_empty c

/-- The circle around the hole is a diagram of the annulus, so the last test is not vacuous. -/
theorem core_isSurfaceTangle :
    IsSurfaceTangle (closedBall (0 : ℂ) 2 \ ball 0 1) ∅ ∅
      ⟨0, 1, Fin.elim0,
        fun _ => (fun t => Braid.ClosedBraid.cyl (3 / 2, 0) (2 * Real.pi * t), fun _ => vertical)⟩ :=
  isSurfaceTangle_core

end Homfly.SurfaceSkeinSanity

end
