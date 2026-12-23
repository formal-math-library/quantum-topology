/-
Tests for the framed Homfly skein of a ball.
-/
import Canon.Homfly.BallSkein
import Canon.Lemmas.Knot.BallTangleCurves
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.LinkedPairs
import Canon.Lemmas.Knot.FramedTangleExamples
import Canon.Lemmas.Knot.FramedTangleRing
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.OrientedBall
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for the framed Homfly skein of a ball

The three standard pictures are completed to framed tangles in the ball of radius `6` with the
same four marked points on the equator, and the twisted strand to tangles with two marked points;
they give instances of the two relations. A strand bent out of its plane is isotopic to the
straight one. Two linear forms show that classes of tangles are not zero, and the skein of points
that no tangle can join is zero.
-/

noncomputable section

namespace Homfly.BallSkeinSanity

open Set Metric Knot Knot.BallCurve AxisStrands
open scoped ContDiff

/-! ### The pictures -/

/-- The inputs of the standard tangles: the points where the two axes enter the ball. -/
def inputs : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun i : Fin 2 => (-6 : ℝ) • ![axisOne, axisTwo] i

/-- The outputs of the standard tangles: the points where the two axes leave the ball. -/
def outputs : Set (EuclideanSpace ℝ (Fin 3)) :=
  range fun i : Fin 2 => (6 : ℝ) • ![axisOne, axisTwo] i

/-- The positive crossing in the ball of radius `6`. -/
def posTangle : {L // IsBallTangle 0 6 inputs outputs (fun _ => vertical) L} :=
  (crossStrands 1 (Or.inl rfl)).admissible rfl rfl

/-- The negative crossing in the ball of radius `6`. -/
def negTangle : {L // IsBallTangle 0 6 inputs outputs (fun _ => vertical) L} :=
  (crossStrands (-1) (Or.inr rfl)).admissible rfl rfl

/-- The oriented smoothing in the ball of radius `6`, with the same marked points. -/
def smoothTangle : {L // IsBallTangle 0 6 inputs outputs (fun _ => vertical) L} :=
  smoothStrands.admissible rfl (by
    rw [outputs]
    ext p
    simp only [mem_range, Fin.exists_fin_two, smoothStrands, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact or_comm)

/-- The strand along the first axis with `k` right-handed turns of its parallel. -/
def twistTangle (k : ℤ) :
    {L // IsBallTangle 0 6 (range fun _ : Fin 1 => (-6 : ℝ) • axisOne)
      (range fun _ : Fin 1 => (6 : ℝ) • axisOne) (fun _ => vertical) L} :=
  (twistStrands k).admissible rfl rfl

lemma isChartIn_id : IsChartIn (ball (0 : EuclideanSpace ℝ (Fin 3)) 6) id := by
  refine ⟨Skein.isOrientedBall_id, ?_⟩
  rw [image_id]
  intro p hp
  have b : ∀ k, p k ^ 2 ≤ 9 := fun k => by
    have := sq_le_sq' (abs_le.1 (hp k)).1 (abs_le.1 (hp k)).2
    linarith
  have hsq : ‖p‖ ^ 2 ≤ 27 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [b 0, b 1, b 2]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg p]

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The crossing with the two strands, its mirror image and its oriented smoothing, all with the
same marked points, give the crossing relation `x⁻¹ D₊ - x D₋ - z D₀`. -/
theorem crossing_relator_mem :
    Finsupp.single (Quot.mk _ posTangle) ((x⁻¹ : Rˣ) : R) -
        Finsupp.single (Quot.mk _ negTangle) (x : R) -
          Finsupp.single (Quot.mk _ smoothTangle) z ∈
      skeinRelators (ball 0 6) (IsBallTangle 0 6 inputs outputs fun _ => vertical) x v z := by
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
    simp only [crossStrands, smoothStrands, mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact or_comm

/-- A positive full twist of the parallel of a strand, the effect of a positive curl, gives the
framing relation `D - x v⁻¹ D'`. -/
theorem framing_relator_mem :
    Finsupp.single (Quot.mk _ (twistTangle 1)) (1 : R) -
        Finsupp.single (Quot.mk _ (twistTangle 0)) ((x : R) * (v⁻¹ : Rˣ)) ∈
      skeinRelators (ball 0 6)
        (IsBallTangle 0 6 (range fun _ : Fin 1 => (-6 : ℝ) • axisOne)
          (range fun _ : Fin 1 => (6 : ℝ) • axisOne) fun _ => vertical) x v z := by
  refine Or.inr ⟨id, twistTangle 1, twistTangle 0, isChartIn_id, ?_, ?_,
    Strands.agreeOff _ _ rfl rfl, rfl⟩
  · exact Strands.showsPicture _ (iUnion_const (twistedStrand 1))
  · exact Strands.showsPicture _ (iUnion_const (twistedStrand 0))

/-- The class of admissible framed curves in the skein. -/
def classOf {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (L : {L // IsBallTangle c r PI PO ν L}) : BallSkein c r PI PO ν x v z :=
  Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1)

/-- The crossing relation holds in the skein of the ball. -/
theorem crossing_relation :
    ((x⁻¹ : Rˣ) : R) • classOf x v z posTangle - (x : R) • classOf x v z negTangle =
      z • classOf x v z smoothTangle := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simpa [Finsupp.smul_single] using crossing_relator_mem x v z

/-- A positive curl is `x v⁻¹` times the straight strand in the skein of the ball. -/
theorem framing_relation :
    classOf x v z (twistTangle 1) = ((x : R) * (v⁻¹ : Rˣ)) • classOf x v z (twistTangle 0) := by
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simpa [Finsupp.smul_single] using framing_relator_mem x v z

/-- In the positive crossing the strand along the first axis is the upper one: at the origin it
is at height `1` and runs in the positive first direction, and the lower one, at height `-1`,
runs in the positive second direction. The negative crossing has no such point. -/
theorem positiveCrossing_over :
    (vec 0 0 1, vec 1 0 0, vertical) ∈ positiveCrossing ∧
      (vec 0 0 (-1), vec 0 1 0, vertical) ∈ positiveCrossing ∧
        (vec 0 0 1, vec 1 0 0, vertical) ∉ negativeCrossing := by
  have hh : HasDerivAt Skein.hill 0 0 := by
    have hm : IsMaxOn Skein.hill univ 0 := fun t _ => by
      show Skein.hill t ≤ Skein.hill 0
      rw [Skein.hill_zero]; exact Skein.hill_le_one t
    have hd := ((Skein.contDiff_hill).differentiable (by simp)).differentiableAt (x := (0 : ℝ))
    simpa [(hm.isLocalMax Filter.univ_mem).deriv_eq_zero] using hd.hasDerivAt
  have ho : deriv Knot.overArc 0 = vec 1 0 0 := by
    rw [← overCurve_one, show overCurve 1 = fun t => vec t 0 (Skein.hill t) from
      funext fun t => by simp [overCurve]]
    simpa using (hasDerivAt_vec (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const _ (0 : ℝ))
      hh).deriv
  have hu : deriv Knot.underArc 0 = vec 0 1 0 := by
    rw [← underCurve_one, show underCurve 1 = fun t => vec 0 t (-Skein.hill t) from
      funext fun t => by simp [underCurve]]
    simpa using (hasDerivAt_vec (hasDerivAt_const _ (0 : ℝ)) (hasDerivAt_id (0 : ℝ))
      hh.neg).deriv
  refine ⟨Or.inl ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩,
    Or.inr ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩, ?_⟩
  · simp [ho, Knot.overArc, toLp_eq_vec, Skein.hill_zero]
  · simp [hu, Knot.underArc, toLp_eq_vec, Skein.hill_zero]
  · rintro (⟨t, -, a, e, b, ha, -, h⟩ | ⟨t, -, a, e, b, ha, -, h⟩)
    · have h' := (Prod.mk.injEq _ _ _ _).mp h
      rw [← overCurve_neg_one] at h'
      simp [overCurve, vec_eq_iff] at h'
      obtain ⟨⟨rfl, h3⟩, -⟩ := h'
      norm_num [Skein.hill_zero] at h3
    · have h' := (Prod.mk.injEq _ _ _ _).mp h
      rw [← underCurve_neg_one] at h'
      have hs := deriv_sum_of (γ := underCurve (-1))
        (contDiff_vec contDiff_const contDiff_id (contDiff_const.mul Skein.contDiff_hill).neg)
        (fun s => by simp [underCurve]) t
      have hd0 : deriv (underCurve (-1)) t 0 = 0 := by
        have hd := ((contDiff_const.mul Skein.contDiff_hill).neg.differentiable
          (by simp)).differentiableAt (x := t) (f := fun s => -((-1 : ℝ) * Skein.hill s))
        show deriv (fun s => vec 0 s (-((-1 : ℝ) * Skein.hill s))) t 0 = 0
        have hv := (hasDerivAt_vec (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t)
          hd.hasDerivAt).deriv
        simp only [id_eq] at hv
        rw [hv]
        simp
      have h1 := congrArg (fun p => p.1 0) h'.2
      simp [hd0] at h1

/-- The oriented smoothing leads from the incoming end of the upper strand to the outgoing end of
the lower strand. -/
theorem smoothing_follows_orientation :
    smoothingArc 1 (-2) = vec (-2) 0 0 ∧ smoothingArc 1 2 = vec 0 2 0 ∧
      smoothingArc (-1) (-2) = vec 0 (-2) 0 ∧ smoothingArc (-1) 2 = vec 2 0 0 := by
  have h1 : Skein.smoothAbs (-2) = 2 := by rw [Skein.smoothAbs_eq_abs] <;> norm_num
  have h2 : Skein.smoothAbs 2 = 2 := by rw [Skein.smoothAbs_eq_abs] <;> norm_num
  simp [smoothingArc_eq, h1, h2] <;> norm_num

/-- The oriented smoothing has both of its arcs: it passes through the points where the two axes
leave the cube of half-width `2`. -/
theorem orientedSmoothing_arcs :
    (∃ q ∈ orientedSmoothing, q.1 = vec 2 0 0) ∧ ∃ q ∈ orientedSmoothing, q.1 = vec 0 2 0 :=
  ⟨⟨_, Or.inr ⟨2, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩,
      smoothing_follows_orientation.2.2.2⟩,
    ⟨_, Or.inl ⟨2, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩,
      smoothing_follows_orientation.2.1⟩⟩

/-- The turn of `twistFrame 1` is right-handed: on the way along the first axis the parallel
leaves the vertical towards the negative second axis. -/
theorem twistFrame_right_handed : twistFrame 1 (-1 / 2) 1 < 0 := by
  have hlt : Real.smoothTransition (1 / 4) < 1 / 2 := by
    have h1 : 0 < expNegInvGlue (1 / 4) := expNegInvGlue.pos_of_pos (by norm_num)
    have h2 : expNegInvGlue (1 / 4) < expNegInvGlue (1 - 1 / 4) := by
      norm_num [expNegInvGlue]
    rw [Real.smoothTransition, div_lt_iff₀ (by linarith)]
    linarith
  have h0 := Real.smoothTransition.pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hsin : 0 < Real.sin (2 * Real.pi * Real.smoothTransition (1 / 4)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h4 : ((-1 / 2 : ℝ) + 1) / 2 = 1 / 4 := by norm_num
  simpa [twistFrame, h4] using hsin

/-- The parallel counts: the strand with one full turn of its parallel and the straight strand
with the vertical parallel are different pictures. -/
theorem twistedStrand_ne : twistedStrand 1 ≠ twistedStrand 0 := fun h => by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => vec s 0 0) t = vec 1 0 0 := fun t =>
    (hasDerivAt_vec (hasDerivAt_id t) (hasDerivAt_const t 0) (hasDerivAt_const t 0)).deriv
  have hh : Real.smoothTransition (2⁻¹ : ℝ) = 2⁻¹ := by
    have h0 := expNegInvGlue.pos_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    norm_num [Real.smoothTransition] at h0 ⊢
    field_simp
    ring
  have hmem : (vec 0 0 0, vec 1 0 0, vec 0 0 (-1)) ∈ twistedStrand 1 := by
    refine ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩
    have h2 : 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi := by ring
    simp [twistFrame, toLp_eq_vec, hd, hh, h2]
  rw [h] at hmem
  obtain ⟨t, -, a, e, b, -, he, hq⟩ := hmem
  have h3 := congrArg (fun q => q.2.2 2) hq
  simp [twistFrame, toLp_eq_vec, hd] at h3
  linarith

/-! ### Isotopy -/

/-- The bent strand as a framed tangle. -/
def bentTangle (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    {L // IsBallTangle 0 6 (range fun _ : Fin 1 => (-6 : ℝ) • axisOne)
      (range fun _ : Fin 1 => (6 : ℝ) • axisOne) (fun _ => vertical) L} :=
  (bentStrands u hu).admissible rfl rfl

/-- The strand pushed upwards is isotopic to the straight one and is another tangle: it passes
through `(0, 0, 1)`. So the two have one class in the skein. -/
theorem isotopic_bent :
    FramedCurves.Isotopic _ (bentTangle 0 (by simp)) (bentTangle 1 (by simp)) ∧
      (∃ q ∈ (bentTangle 1 (by simp)).1.points, q.1 = vec 0 0 1) ∧
      (∀ q ∈ (bentTangle 0 (by simp)).1.points, q.1 ≠ vec 0 0 1) ∧
      classOf x v z (bentTangle 0 (by simp)) = classOf x v z (bentTangle 1 (by simp)) := by
  have hiso : FramedCurves.Isotopic _ (bentTangle 0 (by simp)) (bentTangle 1 (by simp)) := by
    refine ⟨1, 0, fun u _ t => overCurve u (12 * t - 6), fun _ _ _ => vertical,
      fun _ j => j.elim0, fun _ j => j.elim0, fun _ => ⟨?_, contDiff_const⟩, fun j => j.elim0,
      fun u hu => (bentTangle u hu).2, rfl, rfl⟩
    exact contDiff_vec (by fun_prop) contDiff_const
      (contDiff_fst.mul (Skein.contDiff_hill.comp (by fun_prop)))
  refine ⟨hiso, ?_, ?_, congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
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

/-! ### Tangles that are not isotopic -/

/-- A horizontal segment at height `h`. -/
def level (h : ℝ) : FramedCurves :=
  ⟨1, 0, fun _ => (fun t => vec t 0 h, fun _ => vertical), fun j => j.elim0⟩

/-- The framed curves keep off the plane of height zero. -/
def KeepsOff (L : FramedCurves) : Prop :=
  ∀ q ∈ L.points, q.1 2 ≠ 0

lemma keepsOff_level {h : ℝ} (h0 : h ≠ 0) : KeepsOff (level h) := by
  rintro q (hq | hq)
  · obtain ⟨i, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    simpa [level] using h0
  · exact (mem_iUnion.1 hq).choose.elim0

lemma height_of_mem_level {h : ℝ} {q} (hq : q ∈ (level h).points) : q.1 2 = h := by
  rcases hq with hq | hq
  · obtain ⟨i, t, -, a, e, b, -, -, rfl⟩ := mem_iUnion.1 hq
    simp [level]
  · exact (mem_iUnion.1 hq).choose.elim0

/-- An isotopy stays in its class at all times: segments on the two sides of a forbidden plane
are not isotopic within the class of curves that avoid the plane. -/
theorem not_isotopic_across :
    ¬ FramedCurves.Isotopic KeepsOff ⟨level 1, keepsOff_level one_ne_zero⟩
      ⟨level (-1), keepsOff_level (neg_ne_zero.2 one_ne_zero)⟩ := by
  rintro ⟨m, n, a, af, d, df, ha, hd, hadm, h0, h1⟩
  have hne : (vec 0 0 1, (1 : ℝ) • deriv (fun t => vec t 0 1) 0,
      (1 : ℝ) • vertical + (0 : ℝ) • deriv (fun t => vec t 0 1) 0) ∈ (level 1).points :=
    Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), 0, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [← h0] at hne
  obtain ⟨g, hg, hmem⟩ : ∃ g : ℝ → EuclideanSpace ℝ (Fin 3), Continuous g ∧ ∀ u, ∃ q,
      q ∈ FramedCurves.points ⟨m, n, fun i => (a u i, af u i), fun j => (d u j, df u j)⟩ ∧
        q.1 = g u := by
    rcases hne with hq | hq
    · obtain ⟨i, t, ht, -⟩ := mem_iUnion.1 hq
      exact ⟨fun u => a u i t, (ha i).1.continuous.comp (continuous_id.prodMk continuous_const),
        fun u => ⟨(a u i t, (1 : ℝ) • deriv (a u i) t,
          (1 : ℝ) • af u i t + (0 : ℝ) • deriv (a u i) t),
          Or.inl (mem_iUnion.2 ⟨i, t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩⟩
    · obtain ⟨j, t, -⟩ := mem_iUnion.1 hq
      exact ⟨fun u => d u j t, (hd j).1.continuous.comp (continuous_id.prodMk continuous_const),
        fun u => ⟨(d u j t, (1 : ℝ) • deriv (d u j) t,
          (1 : ℝ) • df u j t + (0 : ℝ) • deriv (d u j) t),
          Or.inr (mem_iUnion.2 ⟨j, t, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩⟩
  obtain ⟨q, hq, e0⟩ := hmem 0
  obtain ⟨q', hq', e1⟩ := hmem 1
  have g0 : g 0 2 = 1 := e0 ▸ height_of_mem_level (h0 ▸ hq)
  have g1 : g 1 2 = -1 := e1 ▸ height_of_mem_level (h1 ▸ hq')
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ Icc (0 : ℝ) 1, g u 2 = 0 :=
    intermediate_value_Icc' zero_le_one
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp hg).continuousOn
      (show (0 : ℝ) ∈ Icc (g 1 2) (g 0 2) by rw [g0, g1]; norm_num)
  obtain ⟨w, hw, ew⟩ := hmem u
  exact hadm u hu w hw (ew ▸ hu0)

/-- Two circles in the ball of radius `3`, each framed by a constant normal field. -/
def twoCircles (C : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (F : Fin 2 → EuclideanSpace ℝ (Fin 3))
    (hs : ∀ i, ContDiff ℝ ∞ (C i)) (hp : ∀ i, Function.Periodic (C i) (2 * Real.pi))
    (hd : ∀ i t, deriv (C i) t ≠ 0)
    (hi : ∀ {i j s t}, C i s = C j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hb : ∀ i t, ‖C i t‖ < 3) (hf : ∀ i t (a : ℝ), F i ≠ a • deriv (C i) t) :
    FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 3 ∅ ∅ where
  arcs := 0
  circles := 2
  arc i := i.elim0
  circle i t := C i (2 * Real.pi * t)
  arc_contDiff i := i.elim0
  circle_contDiff i := (hs i).comp (contDiff_const.mul contDiff_id)
  circle_periodic i t := by
    show C i (2 * Real.pi * (t + 1)) = C i (2 * Real.pi * t)
    rw [mul_add, mul_one]
    exact hp i _
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero i t := by
    rw [show (fun s => C i (2 * Real.pi * s)) = fun s => C i ((2 * Real.pi) * s) from rfl,
      deriv_comp_mul_left]
    exact smul_ne_zero (by positivity) (hd i _)
  arc_injective i := i.elim0
  circle_injective i j t ht t' ht' h := by
    obtain ⟨hij, k, hk⟩ := hi h
    have hkt : t - t' = k := by
      have : (2 * Real.pi) * (t - t') = (2 * Real.pi) * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.1, ht'.2]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, ht'.1]
    obtain rfl : k = 0 := by
      have := Int.cast_lt.1 h1
      have := Int.cast_lt.1 h2
      omega
    exact ⟨hij, by simpa [sub_eq_zero] using hkt⟩
  arc_ne_circle i := i.elim0
  arc_mem_ball i := i.elim0
  circle_mem_ball i t := mem_ball_zero_iff.2 (hb i _)
  arc_zero_mem_sphere i := i.elim0
  arc_one_mem_sphere i := i.elim0
  arc_zero_transverse i := i.elim0
  arc_one_transverse i := i.elim0
  range_arc_zero := range_eq_empty _
  range_arc_one := range_eq_empty _
  arcFrame i := i.elim0
  circleFrame i _ := F i
  arcFrame_contDiff i := i.elim0
  circleFrame_contDiff _ := contDiff_const
  circleFrame_periodic _ _ := rfl
  arcFrame_ne_smul i := i.elim0
  circleFrame_ne_smul i t a := by
    rw [deriv_comp_mul_left, smul_smul]
    exact hf i _ _

lemma normal_of_flat {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (k : Fin 3) (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, γ t k = 0) (F : EuclideanSpace ℝ (Fin 3)) (hF : F k ≠ 0) (t a : ℝ) :
    F ≠ a • deriv γ t := fun e => hF (by
  have hd := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt (x := t))
  have h0 : deriv γ t k = 0 := hd.unique (by simpa [Function.comp_def, h] using
    (hasDerivAt_const t (0 : ℝ)))
  simp [e, h0])

/-- The Hopf link in the ball. -/
def hopfPair : {L // IsBallTangle 0 3 ∅ ∅ (fun _ => vertical) L} :=
  ⟨_, twoCircles hopfCurve ![vec 0 0 1, vec 0 1 0] contDiff_hopfCurve periodic_hopfCurve
    deriv_hopfCurve_ne_zero hopfCurve_injective
    (fun i t => by
      have hsq : ‖hopfCurve i t‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [hopfCurve] <;>
          nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t]
      nlinarith [norm_nonneg (hopfCurve i t)])
    (fun i => by
      fin_cases i
      · exact normal_of_flat 2 (contDiff_hopfCurve 0) (fun t => by simp [hopfCurve]) _ (by simp)
      · exact normal_of_flat 1 (contDiff_hopfCurve 1) (fun t => by simp [hopfCurve]) _ (by simp)),
    rfl, fun i => i.elim0⟩

/-- Two circles side by side in a plane. -/
def splitPair : {L // IsBallTangle 0 3 ∅ ∅ (fun _ => vertical) L} :=
  ⟨_, twoCircles (fun i => xyCircle (![(-3 / 2 : ℝ), 3 / 2] i)) (fun _ => vec 0 0 1)
    (fun _ => contDiff_xyCircle _) (fun _ => periodic_xyCircle _)
    (fun _ => deriv_xyCircle_ne_zero _)
    (fun {i j s t} h => by
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      simp [xyCircle] at h0
      obtain rfl : i = j := by
        fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;>
          linarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t,
            Real.cos_le_one t]
      exact ⟨rfl, xyCircle_injective h⟩)
    (fun i t => by
      have hsq : ‖xyCircle (![(-3 / 2 : ℝ), 3 / 2] i) t‖ ^ 2 ≤ 25 / 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        fin_cases i <;> simp [xyCircle] <;>
          nlinarith [Real.sin_sq_add_cos_sq t, Real.cos_le_one t, Real.neg_one_le_cos t]
      nlinarith [norm_nonneg (xyCircle (![(-3 / 2 : ℝ), 3 / 2] i) t)])
    (fun i => normal_of_flat 2 (contDiff_xyCircle _) (fun t => rfl) _ (by simp)),
    rfl, fun i => i.elim0⟩

/-- The Hopf link is not isotopic to two circles side by side, and the two have different
classes of isotopy. -/
theorem hopfPair_not_isotopic :
    ¬ FramedCurves.Isotopic _ hopfPair splitPair ∧
      (Quot.mk (FramedCurves.Isotopic _) hopfPair ≠ Quot.mk _ splitPair) := by
  have e : ∀ (C : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i,
      (fun s => C i (2 * Real.pi * (s / (2 * Real.pi)))) = C i := fun C i => funext fun s => by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
  have hh : HasLinkedPair hopfPair.1 := ⟨(0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one, by
    show Knot.linkingIntegral (fun s => hopfCurve 0 (2 * Real.pi * (s / (2 * Real.pi))))
      (fun s => hopfCurve 1 (2 * Real.pi * (s / (2 * Real.pi)))) ≠ 0
    rw [e, e]
    exact linkingIntegral_hopfCurve_zero_one.ne⟩
  have hs : ¬ HasLinkedPair splitPair.1 := fun ⟨i, j, _, h⟩ =>
    h (GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun _ => rfl) (fun _ => rfl))
  refine ⟨fun h => hs ((hasLinkedPair_iff_of_isotopic h).1 hh), fun h => hs ?_⟩
  have := congrArg (Quot.lift (fun T : {L // IsBallTangle 0 3 ∅ ∅ (fun _ => vertical) L} =>
    HasLinkedPair T.1) fun _ _ h => propext (hasLinkedPair_iff_of_isotopic h)) h
  exact (iff_of_eq this).1 hh

/-! ### Linear forms, and marked points that cannot be joined -/

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The classes of tangles span the skein. -/
theorem span_classes : Submodule.span R (range (classOf (c := c) (r := r) (PI := PI) (PO := PO)
    (ν := ν) x v z)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single a s =>
    obtain ⟨L, rfl⟩ := Quot.exists_rep a
    rw [← mul_one s, ← Finsupp.smul_single' s]
    exact Submodule.smul_mem _ s (Submodule.subset_span (mem_range_self (f := classOf x v z) L))

/-- For `v = x` and `z = x⁻¹ - x` the coefficients of every relation add up to zero, in every
region and for every class of framed curves. -/
theorem relator_sum_eq_zero (hv : v = x) (hz : z = ((x⁻¹ : Rˣ) : R) - x)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (Adm : FramedCurves → Prop)
    (w : Quot (FramedCurves.Isotopic Adm) →₀ R) (hw : w ∈ skeinRelators U Adm x v z) :
    Finsupp.linearCombination R (fun _ => (1 : R)) w = 0 := by
  rcases hw with ⟨φ, Tp, Tm, Tz, -, -, -, -, -, -, rfl⟩ | ⟨φ, T, T', -, -, -, -, rfl⟩ <;>
    simp [hz, hv]

/-- Over the rationals: a relation at `v = x` and `z = x⁻¹ - x` has coefficients of sum zero. -/
theorem relator_sum_rat :
    ∀ (x v : ℚˣ) (z : ℚ), v = x → z = ((x⁻¹ : ℚˣ) : ℚ) - x →
      ∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (Adm : FramedCurves → Prop)
        (w : Quot (FramedCurves.Isotopic Adm) →₀ ℚ), w ∈ skeinRelators U Adm x v z →
          Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) w = 0 :=
  relator_sum_eq_zero

/-- For `v = x` and `z = x⁻¹ - x` a linear form sends the class of every tangle to `1`. -/
theorem exists_form_one (hv : v = x) (hz : z = ((x⁻¹ : Rˣ) : R) - x) :
    ∃ f : BallSkein c r PI PO ν x v z →ₗ[R] R, ∀ L, f (classOf x v z L) = 1 := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R fun _ => (1 : R))
    (Submodule.span_le.2 fun w hw => relator_sum_eq_zero x v z hv hz _ _ w hw), fun L => ?_⟩
  · exact (Submodule.liftQ_apply _ _ _).trans (by simp)

/-- In that case the skein of the two points of a diameter is not zero. -/
theorem twist_class_ne_zero [Nontrivial R] (hv : v = x) (hz : z = ((x⁻¹ : Rˣ) : R) - x) :
    classOf x v z (twistTangle 0) ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := exists_form_one x v z hv hz
  have := hf (twistTangle 0)
  rw [h, map_zero] at this
  exact zero_ne_one this

open Classical in
/-- For all parameters a linear form tells the tangles without points from the others. -/
theorem exists_form_empty :
    ∃ f : BallSkein c r PI PO ν x v z →ₗ[R] R,
      ∀ L, f (classOf x v z L) = if L.1.points = ∅ then 1 else 0 := by
  have key : ∀ L L' : {L // IsBallTangle c r PI PO ν L},
      FramedCurves.Isotopic _ L L' → (L.1.points = ∅ ↔ L'.1.points = ∅) := by
    rintro L L' ⟨m, n, a, af, c', cf, -, -, -, h0, h1⟩
    rw [← h0, ← h1, points_eq_empty_iff, points_eq_empty_iff]
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R
    (Quot.lift (fun L : {L // IsBallTangle c r PI PO ν L} => if L.1.points = ∅ then (1 : R) else 0)
      fun L L' h => if_congr (key L L' h) rfl rfl))
    (Submodule.span_le.2 ?_), fun L => ?_⟩
  · rintro w (⟨φ, Tp, Tm, Tz, -, hp, hm, hz, -, -, rfl⟩ | ⟨φ, T, T', -, h, h', -, rfl⟩)
    · have n0 : ∀ {P}, ∀ {L : {L // IsBallTangle c r PI PO ν L}}, ShowsPicture φ P L →
          (P ∩ Prod.fst ⁻¹' Skein.standardBall).Nonempty → ¬ L.1.points = ∅ :=
        fun h hP => points_ne_empty_of_shows h hP
      have hov : Knot.overArc 0 ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Skein.hill_zero]
      have hun : Knot.mirrorMap (Knot.overArc 0) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> simp [Knot.overArc, Knot.mirrorMap_apply, Skein.hill_zero]
      have hsm : smoothingArc 1 (-2) ∈ Skein.standardBall := fun k => by
        rw [smoothing_follows_orientation.1]
        fin_cases k <;> simp <;> norm_num
      have e1 := n0 hp ⟨_, Or.inl ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hov⟩
      have e2 := n0 hm ⟨_, Or.inl ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hun⟩
      have e3 := n0 hz ⟨_, Or.inl ⟨-2, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hsm⟩
      simp [e1, e2, e3]
    · have hl : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Skein.standardBall := fun k => by
        fin_cases k <;> norm_num
      have e1 := points_ne_empty_of_shows h
        ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
      have e2 := points_ne_empty_of_shows h'
        ⟨_, ⟨0, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, hl⟩
      simp [e1, e2, -Finsupp.single_mul]
  · exact (Submodule.liftQ_apply _ _ _).trans (by simp)

/-- The empty tangle of the unit ball. -/
def emptyBallTangle : FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 ∅ ∅ where
  arcs := 0
  circles := 0
  arc i := i.elim0
  circle j := j.elim0
  arc_contDiff i := i.elim0
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i := i.elim0
  circle_deriv_ne_zero j := j.elim0
  arc_injective i := i.elim0
  circle_injective j := j.elim0
  arc_ne_circle i := i.elim0
  arc_mem_ball i := i.elim0
  circle_mem_ball j := j.elim0
  arc_zero_mem_sphere i := i.elim0
  arc_one_mem_sphere i := i.elim0
  arc_zero_transverse i := i.elim0
  arc_one_transverse i := i.elim0
  range_arc_zero := range_eq_empty _
  range_arc_one := range_eq_empty _
  arcFrame i := i.elim0
  circleFrame j := j.elim0
  arcFrame_contDiff i := i.elim0
  circleFrame_contDiff j := j.elim0
  circleFrame_periodic j := j.elim0
  arcFrame_ne_smul i := i.elim0
  circleFrame_ne_smul j := j.elim0

/-- In a ball without marked points the empty tangle is not a multiple of a framed circle, for
any parameters of a nontrivial ring. -/
theorem empty_ne_smul_circle [Nontrivial R] (s : R) :
    BallSkein.mk (ν := ν) x v z emptyBallTangle (fun i => i.elim0) ≠
      s • BallSkein.mk x v z (Knot.FramedExample.ringTangle (1 / 2) (by norm_num) (by norm_num))
        (fun i => i.elim0) := fun h => by
  obtain ⟨f, hf⟩ := exists_form_empty (c := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1) (PI := ∅)
    (PO := ∅) (ν := ν) x v z
  have h1 := congrArg f h
  rw [map_smul] at h1
  have he : f (BallSkein.mk x v z emptyBallTangle fun i => i.elim0) = 1 := by
    refine (hf ⟨_, emptyBallTangle, rfl, fun i => i.elim0⟩).trans (if_pos ?_)
    exact (points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have hc : f (BallSkein.mk x v z
      (Knot.FramedExample.ringTangle (1 / 2) (by norm_num) (by norm_num)) fun i => i.elim0) =
        0 := by
    refine (hf ⟨_, Knot.FramedExample.ringTangle (1 / 2) (by norm_num) (by norm_num), rfl,
      fun i => i.elim0⟩).trans (if_neg fun h => ?_)
    exact one_ne_zero (((points_eq_empty_iff _).1 h).2)
  rw [he, hc, smul_zero] at h1
  exact one_ne_zero h1

/-- If no framed tangle has the given marked points, for example when there are more inputs than
outputs, the skein is zero. -/
theorem subsingleton_of_unbalanced (h : PI.ncard ≠ PO.ncard) :
    Subsingleton (BallSkein c r PI PO ν x v z) := by
  have : IsEmpty {L // IsBallTangle c r PI PO ν L} := ⟨fun ⟨_, T, _⟩ => by
    apply h
    have e : ∀ {P : Set (EuclideanSpace ℝ (Fin 3))} (f : Fin T.arcs → EuclideanSpace ℝ (Fin 3)),
        Function.Injective f → range f = P → P.ncard = T.arcs := fun f hf hP => by
      rw [← hP, ← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_fin]
    rw [e _ (fun i j hij => (T.arc_injective i j 0 (left_mem_Icc.2 zero_le_one) 0
        (left_mem_Icc.2 zero_le_one) hij).1) T.range_arc_zero,
      e _ (fun i j hij => (T.arc_injective i j 1 (right_mem_Icc.2 zero_le_one) 1
        (right_mem_Icc.2 zero_le_one) hij).1) T.range_arc_one]⟩
  have hq : IsEmpty (Quot (FramedCurves.Isotopic (IsBallTangle c r PI PO ν))) :=
    ⟨fun q => Quot.inductionOn q (IsEmpty.false (α := {L // IsBallTangle c r PI PO ν L}))⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a b]

/-- The parallel has the prescribed direction at the marked points: the diameter with the
vertical parallel is no tangle for the direction of the second axis. -/
theorem vertical_axis_not_mem :
    ¬ IsBallTangle 0 1 {chord 0 1 (vec 1 0 0) 0} {chord 0 1 (vec 1 0 0) 1} (fun _ => vec 0 1 0)
      (FramedCurves.ofBallTangle (Knot.FramedExample.framedAxis (fun _ => 0) (fun _ => 1)
        contDiff_const contDiff_const fun _ => Or.inr one_ne_zero)) := by
  rintro ⟨T, hT, hν⟩
  have ha : T.arcs = 1 := congrArg Sigma.fst hT
  have i : Fin T.arcs := ⟨0, by omega⟩
  have hmem : (T.arc i 0, (1 : ℝ) • deriv (T.arc i) 0,
      (1 : ℝ) • T.arcFrame i 0 + (0 : ℝ) • deriv (T.arc i) 0) ∈
        (FramedCurves.ofBallTangle T).points :=
    Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, 1, 0, one_pos, one_pos, rfl⟩)
  rw [hT] at hmem
  rcases hmem with hmem | hmem <;> obtain ⟨j, t, -, a, e, b, -, he, h⟩ := mem_iUnion.1 hmem
  · have h3 := congrArg (fun q => q.2.2 2) h
    have hd : deriv (chord (0 : EuclideanSpace ℝ (Fin 3)) 1 (vec 1 0 0)) t = vec 2 0 0 :=
      Knot.FramedExample.deriv_chord_axis t
    simp [(hν i).1, FramedCurves.ofBallTangle, Knot.FramedExample.framedAxis, hd] at h3
    linarith
  · exact j.elim0

/-- The diameter along the first axis, its parallel slanted out of the planes tangent to the
sphere at its ends. -/
def slantedAxis :
    Knot.FramedBallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1 {chord 0 1 (vec 1 0 0) 0}
      {chord 0 1 (vec 1 0 0) 1} :=
  { Knot.FramedExample.framedAxis (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
      fun _ => Or.inr one_ne_zero with
    arcFrame := fun _ _ => vec 1 0 1
    arcFrame_contDiff := fun _ => contDiff_const
    arcFrame_ne_smul := fun _ t _ a => by
      show vec 1 0 1 ≠ a • deriv (chord 0 1 (vec 1 0 0)) t
      rw [Knot.FramedExample.deriv_chord_axis, smul_vec, Ne, vec_eq_iff]
      norm_num }

/-- Parallels leave the marked points along the sphere: a slanted parallel would let a loop of the
tangent at its end turn the framing and identify a curl with a straight strand. -/
theorem slantedAxis_not_mem :
    ¬ IsBallTangle 0 1 {chord 0 1 (vec 1 0 0) 0} {chord 0 1 (vec 1 0 0) 1} (fun _ => vec 1 0 1)
      (FramedCurves.ofBallTangle slantedAxis) := by
  rintro ⟨T, hT, hν⟩
  have ha : T.arcs = 1 := congrArg Sigma.fst hT
  have i : Fin T.arcs := ⟨0, by omega⟩
  have hp : T.arc i 0 ∈ ({chord (0 : EuclideanSpace ℝ (Fin 3)) 1 (vec 1 0 0) 0} : Set _) :=
    (Set.ext_iff.1 T.range_arc_zero _).1 (mem_range_self (f := fun i => T.arc i 0) i)
  have h := (hν i).2.2.1
  rw [mem_singleton_iff.1 hp] at h
  simp [chord, vec, PiLp.inner_apply] at h

/-- The reflection in the horizontal plane carries the standard cube into the ball but is no
chart, so a positive crossing cannot be read as a negative one. -/
theorem mirrorMap_not_isChartIn :
    Knot.mirrorMap '' Skein.standardBall ⊆ ball (0 : EuclideanSpace ℝ (Fin 3)) 6 ∧
      ¬ IsChartIn (ball (0 : EuclideanSpace ℝ (Fin 3)) 6) Knot.mirrorMap := by
  refine ⟨?_, fun h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine isChartIn_id.2 ⟨Knot.mirrorMap p, fun k => ?_, rfl⟩
    fin_cases k <;> simpa [Knot.mirrorMap_apply] using hp _
  · have h' := (Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff Knot.mirrorMap).1 h.1.2.1
    rw [Knot.det_mirrorMap] at h'
    norm_num at h'

/-- A segment above the standard cube shows no crossing there. -/
theorem not_showsPicture_level : ¬ ShowsPicture id positiveCrossing (level 5) := fun h => by
  have hq : ((vec 0 0 1, vec 1 0 0, vertical) : _ × _ × _) ∈
      (level 5).points ∩ Prod.fst ⁻¹' (id '' Skein.standardBall) := by
    rw [h]
    refine ⟨_, ⟨positiveCrossing_over.1, fun k => ?_⟩, by simp⟩
    fin_cases k <;> simp
  have h5 := height_of_mem_level hq.1
  norm_num at h5

/-- Segments at two heights above and below the standard cube do not agree outside it. -/
theorem not_agreeOff_levels : ¬ AgreeOff id (level 5) (level (-5)) := fun h => by
  have hq : ((vec 0 0 5, (1 : ℝ) • deriv (fun t => vec t 0 5) 0,
      (1 : ℝ) • vertical + (0 : ℝ) • deriv (fun t => vec t 0 5) 0) : _ × _ × _) ∈
        (level 5).points \ Prod.fst ⁻¹' (id '' Skein.standardBall) := by
    refine ⟨Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), 0, by norm_num, 1, 1, 0, one_pos, one_pos, rfl⟩), ?_⟩
    rw [image_id]
    intro hc
    have := hc 2
    norm_num at this
  rw [h] at hq
  have h5 := height_of_mem_level hq.1
  norm_num at h5

/-- A coefficient ring of the framed theory: integral Laurent polynomials in the three independent
variables `x`, `v` and `z`. -/
abbrev FramedCoefficients : Type := AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)

/-- The monomial with exponents `g`, an invertible coefficient. -/
def coefficientMonomial (g : ℤ × ℤ × ℤ) : FramedCoefficientsˣ :=
  (toUnits (Multiplicative.ofAdd g)).map (AddMonoidAlgebra.of ℤ (ℤ × ℤ × ℤ))

/-- Over that ring a linear form is `1` on the tangles without points and `0` on all others. -/
theorem exists_form_empty_framedCoefficients {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}
    {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    open Classical in
    ∃ f : BallSkein c r PI PO ν (coefficientMonomial (1, 0, 0)) (coefficientMonomial (0, 1, 0))
        (coefficientMonomial (0, 0, 1) : FramedCoefficients) →ₗ[FramedCoefficients]
          FramedCoefficients,
      ∀ L, f (classOf (coefficientMonomial (1, 0, 0)) (coefficientMonomial (0, 1, 0))
        (coefficientMonomial (0, 0, 1) : FramedCoefficients) L) = if L.1.points = ∅ then 1 else 0 :=
  exists_form_empty _ _ _

/-- Over the rationals, at `v = x` and `z = x⁻¹ - x` the coefficients of every relation add up to
zero, so the skein of every ball has a linear form with the value `1` on every tangle. -/
theorem augmentation_descends :
    ∀ (x v : ℚˣ) (z : ℚ), v = x → z = ((x⁻¹ : ℚˣ) : ℚ) - x →
    (∀ (U : Set (EuclideanSpace ℝ (Fin 3))) (Adm : FramedCurves → Prop)
      (w : Quot (FramedCurves.Isotopic Adm) →₀ ℚ), w ∈ skeinRelators U Adm x v z →
        Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) w = 0) ∧
    ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (PI PO : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ∃ g : BallSkein c r PI PO ν x v z →ₗ[ℚ] ℚ, ∀ L : {L // IsBallTangle c r PI PO ν L},
        g (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L) 1) :
        BallSkein c r PI PO ν x v z) = 1 := fun x v z hv hz =>
  ⟨relator_sum_rat x v z hv hz, fun _ _ _ _ _ => exists_form_one x v z hv hz⟩

/-- In the skein three tangles that show the pictures of the crossing relation in a cube satisfy
it, and in the positive one of them the strand along the first axis is the upper one. -/
theorem crossing_relation_of_shows :
    (∀ (x v : ℚˣ) (z : ℚ),
    ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (PI PO : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Tp Tm Tz : {L // IsBallTangle c r PI PO ν L}), IsChartIn (ball c r) φ →
      ShowsPicture φ positiveCrossing Tp → ShowsPicture φ negativeCrossing Tm →
      ShowsPicture φ orientedSmoothing Tz → AgreeOff φ Tp Tm → AgreeOff φ Tp Tz →
      ((x⁻¹ : ℚˣ) : ℚ) • (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ Tp) 1) :
        BallSkein c r PI PO ν x v z) -
        (x : ℚ) • (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ Tm) 1) :
        BallSkein c r PI PO ν x v z) =
        z • (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ Tz) 1) :
        BallSkein c r PI PO ν x v z)) ∧
    (vec 0 0 1, vec 1 0 0, vertical) ∈ positiveCrossing ∧
      (vec 0 0 (-1), vec 0 1 0, vertical) ∈ positiveCrossing ∧
        (vec 0 0 1, vec 1 0 0, vertical) ∉ negativeCrossing := by
  refine ⟨fun x v z c r PI PO ν φ Tp Tm Tz hφ hp hm hz h h' => ?_, positiveCrossing_over⟩
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, h, h', rfl⟩

/-- In the skein a tangle with a positive curl in a cube is `x v⁻¹` times the tangle with the
curl removed, and the two pictures are different. -/
theorem framing_relation_of_shows :
    (∀ (x v : ℚˣ) (z : ℚ),
    ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (PI PO : Set (EuclideanSpace ℝ (Fin 3)))
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T T' : {L // IsBallTangle c r PI PO ν L}), IsChartIn (ball c r) φ →
      ShowsPicture φ (twistedStrand 1) T → ShowsPicture φ (twistedStrand 0) T' →
      AgreeOff φ T T' →
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ T) 1) :
        BallSkein c r PI PO ν x v z) =
        ((x : ℚ) * (v⁻¹ : ℚˣ)) • (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ T') 1) :
        BallSkein c r PI PO ν x v z)) ∧
    twistedStrand 1 ≠ twistedStrand 0 := by
  refine ⟨fun x v z c r PI PO ν φ T T' hφ h h' ha => ?_, twistedStrand_ne⟩
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inr ⟨φ, T, T', hφ, h, h', ha, rfl⟩

end Homfly.BallSkeinSanity

end
