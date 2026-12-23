import Canon.Lemmas.Braid.Homological.Conf.PlatHandle
import Canon.Lemmas.Braid.Homological.Conf.RayContinuation

/-!
# Bigelow's torus among the standard punctures

The homeomorphism of the covers to the standard punctures carries the class of the torus `T̃` to
the class of the lift of the standard figure eights through the nodes with the branches of the
rays: the moved figure eights and the standard ones are joined by straight segments that miss the
punctures.

## Main results

* `Braid.PlatDisc.exists_standardEights_torusClass_eq`: the image of the torus.
-/

open Set Metric Function CategoryTheory UnorderedConfigurationSpace AlgebraicTopology

open scoped Real

namespace Braid.PlatDisc

open Config

variable {n : ℕ} (D : PlatDisc n)

/-- `toStandard` in coordinates. -/
theorem re_toStandard (z : closedBall (0 : ℂ) 1) :
    (D.toStandard z : ℂ).re = Knots.interpolate (Knots.withEnds D.point)
      (Knots.withEnds fun j : Fin (2 * n) => standardCoord (2 * n) j) (z : ℂ).re :=
  rfl

/-- `toStandard` keeps the order of the real parts. -/
theorem re_toStandard_lt {z w : closedBall (0 : ℂ) 1} (h : (z : ℂ).re < (w : ℂ).re) :
    (D.toStandard z : ℂ).re < (D.toStandard w : ℂ).re := by
  rw [re_toStandard, re_toStandard]
  exact D.knots_spec.2.2.1 (Complex.re_mem_Icc (mem_closedBall_zero_iff.1 z.2))
    (Complex.re_mem_Icc (mem_closedBall_zero_iff.1 w.2)) h

/-- `toStandard` keeps a real part on its side of a puncture. -/
theorem re_toStandard_side (z : closedBall (0 : ℂ) 1) (j : Fin (2 * n)) :
    ((z : ℂ).re < D.point j → (D.toStandard z : ℂ).re < standardCoord (2 * n) j) ∧
      (D.point j < (z : ℂ).re → standardCoord (2 * n) j < (D.toStandard z : ℂ).re) := by
  have hz := Complex.re_mem_Icc (mem_closedBall_zero_iff.1 z.2)
  have hp : D.point j ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (D.point_mem j)
  rw [re_toStandard, ← D.knots_spec.2.2.2 j]
  exact ⟨D.knots_spec.2.2.1 hz hp, D.knots_spec.2.2.1 hp hz⟩

/-- Off the ends of the diameter `toStandard` multiplies the imaginary part by a positive
number. -/
theorem exists_im_toStandard_eq_mul {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ).re ∈ Ioo (-1 : ℝ) 1) :
    ∃ r : ℝ, 0 < r ∧ (D.toStandard z : ℂ).im = r * (z : ℂ).im :=
  Complex.im_chordMap_eq_mul D.knots_spec.1 D.knots_spec.2.1 D.knots_spec.2.2.1 hz

variable {D}

/-- A real convex combination of two numbers of one strict sign is not zero. -/
theorem mix_ne_zero {a b : ℝ} (h : 0 < a * b) (s : unitInterval) :
    (1 - (s : ℝ)) * a + (s : ℝ) * b ≠ 0 := fun e => by
  have e2 := congrArg (· * a) e
  simp only [add_mul, zero_mul] at e2
  rcases eq_or_lt_of_le s.2.2 with h' | h'
  · rw [h'] at e2
    linarith
  · nlinarith [mul_pos (sub_pos.2 h') (mul_self_pos.2 (left_ne_zero_of_mul h.ne')),
      mul_nonneg s.2.1 h.le]

/-- A point of a moved figure eight and the point of the standard one at the same time are on
one side of the axis, or, both on the axis, in one gap between the punctures. -/
theorem eightPoint_curve_sides (i : Fin n) (t : ℝ) :
    0 < (D.toStandard (D.figureEight i (t : UnitAddCircle)).1 : ℂ).im *
        ((standardEights n).curve i t).im ∨
      ∀ j : Fin (2 * n), 0 <
        ((D.toStandard (D.figureEight i (t : UnitAddCircle)).1 : ℂ).re -
            standardCoord (2 * n) j) *
          (((standardEights n).curve i t).re - standardCoord (2 * n) j) := by
  set u : Circle := AddCircle.toCircle (t : UnitAddCircle) with hu
  set z := (D.figureEight i (t : UnitAddCircle)).1 with hz
  have hzu : (z : ℂ) = D.eightPoint i (u : ℂ) := rfl
  have hre : (u : ℂ).re = Real.cos (2 * π * t) := by
    rw [hu, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]
  have him : (u : ℂ).im = Real.sin (2 * π * t) := by
    rw [hu, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_one]
  have hg := D.margin_pos
  by_cases h0 : (u : ℂ).re * (u : ℂ).im = 0
  · refine Or.inr fun j => ?_
    -- both points are on the axis
    let E := standardEights n
    have hcase : (u : ℂ).im = 0 ∨ (u : ℂ).im = 1 ∨ (u : ℂ).im = -1 := by
      rcases circle_coe_cases u h0 with (e | e) | (e | e) <;> simp [e]
    have hcs := Circle.normSq_coe u
    rw [Complex.normSq_apply] at hcs
    have hl := E.left_re i
    have hr := E.right_re i
    have ew : (E.curve i t).re = E.node i + E.width i * (u : ℂ).im := by
      rw [him]
      rfl
    have ea : (z : ℂ).re =
        D.mid i + (D.halfWidth i + D.margin / 2) * (u : ℂ).im -
          D.margin / 4 * (1 - (u : ℂ).re) := by
      rw [hzu]
      rfl
    have hh := D.margin_le_halfWidth i
    simp only [halfWidth, mid] at hh ea
    have hure : -1 ≤ (u : ℂ).re ∧ (u : ℂ).re ≤ 1 := by constructor <;> nlinarith
    have hlo : 0 ≤ D.margin / 4 * (1 - (u : ℂ).re) :=
      mul_nonneg (by linarith) (by linarith [hure.2])
    have hhi : D.margin / 4 * (1 - (u : ℂ).re) ≤ D.margin / 4 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith [hure.1]) (by linarith)
    have hside := D.re_toStandard_side z j
    have hmono := strictMono_standardCoord (2 * n)
    have hout : j ≠ leftIdx i → j ≠ rightIdx i →
        E.width i < |standardCoord (2 * n) j - E.node i| := fun h1 h2 =>
      E.outside i (standardPoint (2 * n) j) (standardPoint_mem _ j)
        (fun e => h1 (hmono.injective (congrArg (fun p : ball (0 : ℂ) 1 => (p : ℂ).re) e)))
        fun e => h2 (hmono.injective (congrArg (fun p : ball (0 : ℂ) 1 => (p : ℂ).re) e))
    have hlr : leftIdx i < rightIdx i := Fin.lt_def.2 (Nat.lt_succ_self _)
    have hpos : ∀ {a b : ℝ}, (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) → 0 < a * b := fun h =>
      h.elim (fun h => mul_pos h.1 h.2) fun h => mul_pos_of_neg_of_neg h.1 h.2
    refine hpos ?_
    simp only [sub_pos, sub_neg]
    change (_ ∧ standardCoord (2 * n) j < (E.curve i t).re) ∨
      (_ ∧ (E.curve i t).re < standardCoord (2 * n) j)
    rw [ew]
    have hl' : standardCoord (2 * n) (leftIdx i) ∈ Ioo (E.node i - E.width i) (E.node i) := hl
    have hr' : standardCoord (2 * n) (rightIdx i) ∈ Ioo (E.node i) (E.node i + E.width i) := hr
    rcases D.point_le_left_or_right_le i j with (h | rfl) | (h | rfl)
    · have hj : j < leftIdx i := D.strictMono_point.lt_iff_lt.1 (by linarith)
      have hq := hout hj.ne (hj.trans hlr).ne
      have hq' : standardCoord (2 * n) j < standardCoord (2 * n) (leftIdx i) := hmono hj
      rw [abs_of_neg (by linarith [hl'.2])] at hq
      refine Or.inl ⟨hside.2 ?_, ?_⟩
      · rcases hcase with e | e | e <;> rw [ea, e] <;> linarith
      · rcases hcase with e | e | e <;> rw [e] <;> linarith [E.width_pos i]
    · rcases hcase with e | e | e
      · refine Or.inl ⟨hside.2 ?_, ?_⟩
        · rw [ea, e]; linarith
        · rw [e]; linarith [hl'.2]
      · refine Or.inl ⟨hside.2 ?_, ?_⟩
        · rw [ea, e]; linarith
        · rw [e]; linarith [hl'.2, E.width_pos i]
      · refine Or.inr ⟨hside.1 ?_, ?_⟩
        · have hu0 : (u : ℂ).re = 0 := by rw [e] at hcs; nlinarith
          rw [ea, e, hu0]; linarith
        · rw [e]; linarith [hl'.1]
    · have hj : rightIdx i < j := D.strictMono_point.lt_iff_lt.1 (by linarith)
      have hq := hout (hlr.trans hj).ne' hj.ne'
      have hq' : standardCoord (2 * n) (rightIdx i) < standardCoord (2 * n) j := hmono hj
      rw [abs_of_pos (by linarith [hr'.1])] at hq
      refine Or.inr ⟨hside.1 ?_, ?_⟩
      · rcases hcase with e | e | e <;> rw [ea, e] <;> linarith
      · rcases hcase with e | e | e <;> rw [e] <;> linarith [E.width_pos i]
    · rcases hcase with e | e | e
      · refine Or.inr ⟨hside.1 ?_, ?_⟩
        · rw [ea, e]; linarith
        · rw [e]; linarith [hr'.1]
      · refine Or.inl ⟨hside.2 ?_, ?_⟩
        · have hu0 : (u : ℂ).re = 0 := by rw [e] at hcs; nlinarith
          rw [ea, e, hu0]; linarith
        · rw [e]; linarith [hr'.2]
      · refine Or.inr ⟨hside.1 ?_, ?_⟩
        · rw [ea, e]; linarith
        · rw [e]; linarith [hr'.1, E.width_pos i]
  · refine Or.inl ?_
    have hb : (z : ℂ).re ∈ Ioo (-1 : ℝ) 1 := by
      have h := D.re_eightPoint_mem i u
      have h1 := D.two_margin_le_add_one (leftIdx i)
      have h2 := D.two_margin_le_one_sub (rightIdx i)
      rw [hzu]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨r, hr, e⟩ := D.exists_im_toStandard_eq_mul hb
    rw [e, hzu, show (D.eightPoint i (u : ℂ)).im = -(D.margin / 4) * ((u : ℂ).re * (u : ℂ).im)
      from rfl, EightData.curve, Lemniscate.im_curve, ← hre, ← him]
    have h2 := mul_pos (mul_pos (mul_pos hr hg) ((standardEights n).height_pos i))
      (mul_self_pos.2 h0)
    nlinarith

/-- The figure eights of `T̃`, moved to the standard disc. -/
noncomputable def standardTuple (D : PlatDisc n) :
    C(Manifold.FlatTorus n, Tuples (standardPunctures (2 * n)) n) :=
  ⟨fun x => ⟨pointHomeo D.toStandard_mem_iff ∘ (D.torusTuple x).1,
      (pointHomeo D.toStandard_mem_iff).injective.comp (D.torusTuple x).2⟩,
    continuous_tuple fun i => (pointHomeo D.toStandard_mem_iff).continuous.comp
      ((continuous_entry i).comp D.torusTuple.continuous)⟩

/-- The segments to the standard figure eights miss the punctures. -/
theorem standardTuple_segment_notMem (x : Manifold.FlatTorus n) (i : Fin n) (s : unitInterval) :
    ((1 - (s : ℝ) : ℝ) : ℂ) * Config.point (D.standardTuple x) i +
        ((s : ℝ) : ℂ) * (standardEights n).curve i (Manifold.FlatTorus.lift x i) ∉
      punctures (standardPunctures (2 * n)) := by
  intro hmem
  obtain ⟨j, hj⟩ := mem_punctures_standardPunctures.1 hmem
  have hcast : ((Manifold.FlatTorus.lift x i : ℝ) : UnitAddCircle) =
      (x : UnitAddTorus (Fin n)) i :=
    congrFun (Manifold.FlatTorus.proj_lift x) i
  have h := eightPoint_curve_sides (D := D) i (Manifold.FlatTorus.lift x i)
  rw [hcast] at h
  change 0 < (Config.point (D.standardTuple x) i).im * _ ∨
    ∀ j : Fin (2 * n), 0 < ((Config.point (D.standardTuple x) i).re - _) * _ at h
  rcases h with h | h
  · refine mix_ne_zero h s ?_
    simpa using (congrArg Complex.im hj).symm
  · refine mix_ne_zero (h j) s ?_
    have := congrArg Complex.re hj
    simp at this
    rw [this]
    ring

/-- **The image of `T̃`** is the class of the lift of the torus of standard figure eights through
the nodes with the branches of the rays. -/
theorem exists_standardEights_torusClass_eq (c : D.BaseLift) :
    ∃ T : C(Manifold.FlatTorus n, LogCover.Total (funs (P := standardPunctures (2 * n)) (n := n))),
      (∀ x, LogCover.proj (T x) = (standardEights n).torus x) ∧
      LogCover.log (T 0) 0 = (standardEights n).prodLogAt 0 ∧
      LogCover.log (T 0) 1 = (standardEights n).sepLogAt 0 ∧
      (HomologicalComplex.homologyMap (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom
          (D.torusClass c) =
        (HomologicalComplex.homologyMap (singularChainMap ℤ T) n).hom
          (Manifold.FlatTorus.torusClass n) := by
  obtain ⟨hTp, hT0⟩ := Classical.choose_spec (D.exists_torusLift c)
  change (∀ θ, LogCover.proj (D.torusLift c θ) = _) at hTp
  change D.torusLift c 0 = _ at hT0
  obtain ⟨e0, e1⟩ := D.log_toStandardCover_handleEnd c
  have hz : ∀ i, Config.point (D.standardTuple 0) i =
      (D.toStandard ((D.handleTuple 1).1 i).1 : ℂ) := fun i => by
    refine congrArg (fun z => (D.toStandard z : ℂ)) (Subtype.ext ?_)
    show D.eightPoint i ((AddCircle.toCircle (0 : UnitAddCircle) : Circle) : ℂ) =
      D.handlePoint 1 i
    rw [AddCircle.toCircle_zero]
    simp [eightPoint, handlePoint, Complex.ext_iff]
  obtain ⟨T, hp, hl0, hl1, hT⟩ := exists_standardEights_lift_homologyMap_eq
    ((D.toStandardCover c : C(_, _)).comp (D.torusLift c)) D.standardTuple
    (fun x => by
      show LogCover.proj (D.toStandardCover c (D.torusLift c x)) = _
      rw [proj_toStandardCover, hTp]
      rfl)
    (fun x i j h => D.re_toStandard_lt (lt_of_le_of_lt
      (D.re_eightPoint_mem i (AddCircle.toCircle ((x : UnitAddTorus (Fin n)) i))).2
      (lt_of_lt_of_le (by linarith [D.right_add_le_left h, D.margin_pos])
        (D.re_eightPoint_mem j (AddCircle.toCircle ((x : UnitAddTorus (Fin n)) j))).1)))
    (standardTuple_segment_notMem (D := D))
    (fun i => by rw [hz, toStandard_middle, Complex.ofReal_im])
    (by simp only [hz, ContinuousMap.comp_apply, hT0]; exact e0)
    (by simp only [hz, ContinuousMap.comp_apply, hT0]; exact e1)
  refine ⟨T, hp, hl0, hl1, ?_⟩
  rw [← hT n, singularChainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

end Braid.PlatDisc
