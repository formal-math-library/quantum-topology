import Canon.CobordismProgram.Wall.Proofs.Base.Two.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.Two.ElbowFalling

/-!
# The leg crossing the wall

The leg labelled one crosses the wall once, at time four fifths, with the time increasing along
the frame.  Mixing its position, last times and factor linearly with those of the crossing interval
keeps one crossing between the intervals, so among the sliced walls of the upper half it is in the
component of the tilted crossing.

## Main definitions

* `CobordismProgram.Walls.crossingGraph`: the leg on the way to it.

## Main results

* `CobordismProgram.Walls.π₀_mk_risingLeg`: the component of the leg.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.DimensionOne (Index labelsIndex)
open CobordismLow.Opens (value fieldBord fieldBord_map_apply)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (graphVector)
open CobordismProgram.Excision (sideSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

/-- The intervals on the way from the leg to the crossing. -/
def crossingIntervals : MovingGrid I fun _ : Fin 1 ↦ 1 where
  lo _ j := ⟨fun s ↦ ![-(1 / 2) + (s : ℝ) / 2, 7 / 8 - (s : ℝ) / 8] j, by
    fin_cases j <;> simp <;> fun_prop⟩
  hi _ j := ⟨fun s ↦ ![1 / 2 - (s : ℝ) / 4, 15 / 16 + (s : ℝ) / 16] j, by
    fin_cases j <;> simp <;> fun_prop⟩
  lo_lt_hi _ j s := by
    have h₁ := s.2.1
    have h₂ := s.2.2
    fin_cases j <;> simp <;> linarith
  monotone_lo _ s i j h := by
    have h₂ := s.2.2
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    linarith
  monotone_hi _ s i j h := by
    have h₁ := s.2.1
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    linarith

/-- Their outer ends. -/
theorem mem_span_crossingIntervals {s : I} {t : Fin 1 → ℝ} :
    t ∈ crossingIntervals.span s ↔
      t 0 ∈ Ioo (-(1 / 2) + (s : ℝ) / 2) (15 / 16 + (s : ℝ) / 16) := by
  refine ⟨fun h ↦ ?_, fun h r ↦ ?_⟩
  · simpa [crossingIntervals] using h 0
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    simpa [crossingIntervals] using h

/-- The last times on the way vanish nowhere. -/
theorem crossingDir_ne_zero {t s : ℝ} (ht : t ∈ legRange) (hs : s ∈ Icc (0 : ℝ) 1) :
    (![(1 - s) * t + s, -((1 - s) * circleRoot t) + s] : Fin 2 → ℝ) ≠ 0 := fun e ↦ by
  have h0 : (1 - s) * t + s = 0 := congrFun e 0
  have h1 : -((1 - s) * circleRoot t) + s = 0 := congrFun e 1
  have hsq := circleRoot_mul_self ht
  have hpos := circleRoot_pos ht
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · norm_num at h0
  have h : circleRoot t = -t := mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (by linarith)
  rw [h] at hsq hpos
  nlinarith [ht.1]

/-- The factor on the way is positive. -/
theorem crossingScale_pos {t s : ℝ} (ht : t ∈ legRange) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - s) * circleRoot t + s := by
  nlinarith [circleRoot_pos ht, hs.1, hs.2, mul_nonneg (sub_nonneg.2 hs.2) (circleRoot_pos ht).le]

/-- **The leg on the way to the crossing.** -/
def crossingGraph : Legs 1 1 where
  grid := crossingIntervals
  span_subset s t ht := by
    have h := mem_span_crossingIntervals.1 ht
    exact ⟨by linarith [h.1, s.2.1], by linarith [h.2, s.2.2]⟩
  height _ q := (1 - q.2) * (3 / 5 - circleRoot q.1) + q.2 * (q.1 - 1 / 2)
  contDiffOn_height _ := ((contDiffOn_const.sub contDiff_snd.contDiffOn).mul
    (contDiffOn_const.sub (contDiffOn_circleRoot.comp contDiff_fst.contDiffOn
      fun q hq ↦ hq.1))).add
    (contDiff_snd.contDiffOn.mul (contDiff_fst.contDiffOn.sub contDiffOn_const))
  bounded_height _ := (Metric.isBounded_Icc (-1 : ℝ) 1).subset (by
    rintro _ ⟨q, ⟨hq, hs⟩, rfl⟩
    have h0 := (circleRoot_pos hq).le
    have h1 : circleRoot q.1 ≤ 1 := by
      nlinarith [circleRoot_mul_self hq, mul_self_nonneg q.1]
    constructor <;> nlinarith [hq.1, hq.2, hs.1, hs.2])
  injective_height _ _ _ _ _ := Subsingleton.elim _ _
  dir _ q := ![(1 - q.2) * q.1 + q.2, -((1 - q.2) * circleRoot q.1) + q.2]
  continuousOn_dir _ := continuousOn_pi.2 fun j ↦ by
    fin_cases j
    · exact (((continuous_const.sub continuous_snd).mul continuous_fst).add
        continuous_snd).continuousOn
    · exact (((continuous_const.sub continuous_snd).mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_fst.mul continuous_fst)))).neg.add
          continuous_snd).continuousOn
  dir_ne_zero _ _ hq := crossingDir_ne_zero hq.1 hq.2
  scale _ q := (1 - q.2) * circleRoot q.1 + q.2
  continuousOn_scale _ := (((continuous_const.sub continuous_snd).mul (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_fst.mul continuous_fst)))).add continuous_snd).continuousOn
  scale_ne_zero _ _ hq := (crossingScale_pos hq.1 hq.2).ne'

/-- The velocity on the way. -/
theorem wallCoord_velocity_crossingGraph (i : Fin 1) {t : Fin 1 → ℝ} {s : I}
    (ht : t ∈ crossingIntervals.span s) :
    wallCoord (crossingGraph.velocity i (t, s)) =
      (1 - (s : ℝ)) * (t 0 / circleRoot (t 0)) + (s : ℝ) :=
  crossingGraph.wallCoord_velocity (q := (t, s)) ht
    (((((hasDerivAt_circleRoot (crossingGraph.span_subset s t ht)).const_sub (3 / 5)).const_mul
      (1 - (s : ℝ))).add (((hasDerivAt_id (t 0)).sub_const (1 / 2)).const_mul (s : ℝ))).congr_deriv
        (by ring))

/-- On the way the wall is crossed upwards after time one half, off the intervals. -/
theorem crossingGraph_wall (i : Fin 1) (t : Fin 1 → ℝ) (s : I)
    (ht : t ∈ crossingIntervals.span s) (h0 : crossingGraph.height i (t 0, s) = 0) :
    (∀ j, t 0 ∉ Icc (crossingIntervals.lo 0 j s) (crossingIntervals.hi 0 j s)) ∧
      0 < crossingGraph.scale i (t 0, s) * crossingGraph.dir i (t 0, s) 0 *
        wallCoord (crossingGraph.velocity i (t, s)) := by
  have hr : t 0 ∈ legRange := crossingGraph.span_subset s t ht
  have hpos := circleRoot_pos hr
  have hsq := circleRoot_mul_self hr
  have hs0 := s.2.1
  have hs1 := s.2.2
  have e : (1 - (s : ℝ)) * (3 / 5 - circleRoot (t 0)) + (s : ℝ) * (t 0 - 1 / 2) = 0 := h0
  have hhalf : 1 / 2 ≤ t 0 := by
    by_contra h
    push Not at h
    have hroot : 4 / 5 < circleRoot (t 0) := by nlinarith [hr.1]
    rcases eq_or_lt_of_le hs1 with hs | hs
    · rw [hs] at e
      linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith : t 0 - 1 / 2 ≤ 0)]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · fin_cases j
    · change t 0 ∈ Icc (-(1 / 2) + (s : ℝ) / 2) (1 / 2 - (s : ℝ) / 4) at hj
      rcases eq_or_lt_of_le hs0 with hs | hs
      · have ht2 : t 0 = 1 / 2 := by linarith [hj.2]
        rw [← hs] at e
        have hroot : circleRoot (t 0) = 3 / 5 := by linarith
        rw [hroot, ht2] at hsq
        norm_num at hsq
      · linarith [hj.2]
    · change t 0 ∈ Icc (7 / 8 - (s : ℝ) / 8) (15 / 16 + (s : ℝ) / 16) at hj
      rcases le_or_gt (4 / 5) (t 0) with ht4 | ht4
      · have hroot : circleRoot (t 0) ≤ 3 / 5 := by nlinarith
        rcases eq_or_lt_of_le hs0 with hs | hs
        · rw [← hs] at e hj
          have : circleRoot (t 0) < 3 / 5 := by nlinarith [hj.1]
          linarith
        · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hroot)]
      · have hroot : circleRoot (t 0) ≤ 67 / 100 := by nlinarith [hj.1]
        have hs6 : 3 / 5 < (s : ℝ) := by linarith [hj.1]
        nlinarith [mul_le_mul_of_nonneg_left hroot (sub_nonneg.2 hs1), hj.1]
  · rw [wallCoord_velocity_crossingGraph i ht]
    have h2 : 0 < (1 - (s : ℝ)) * t 0 + (s : ℝ) := by nlinarith
    have h3 : 0 < (1 - (s : ℝ)) * (t 0 / circleRoot (t 0)) + (s : ℝ) := by
      have hq : 0 < t 0 / circleRoot (t 0) := div_pos (by linarith) hpos
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) hq.le]
    exact mul_pos (mul_pos (crossingScale_pos hr s.2) h2) h3

/-- On the way the values are in the upper half. -/
theorem crossingGraph_half (i : Fin 1) (t : Fin 1 → ℝ) (s : I)
    (ht : t ∈ crossingIntervals.span s) :
    InWallHalf (k := 0) 1 (crossingGraph.height i (t 0, s)) (crossingGraph.dir i (t 0, s)) := by
  have hr : t 0 ∈ legRange := crossingGraph.span_subset s t ht
  have hs0 := s.2.1
  have hs1 := s.2.2
  rw [inWallHalf_iff]
  by_cases hb : 0 < (1 - (s : ℝ)) * t 0 + (s : ℝ)
  · exact Or.inl (show 0 < 1 * ((1 - (s : ℝ)) * t 0 + (s : ℝ)) by rwa [one_mul])
  push Not at hb
  have ht0 : t 0 ≤ 0 := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le hs0 with hs | hs
    · rw [← hs] at hb
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) h.le]
  have hs : (s : ℝ) < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hroot : 4 / 5 < circleRoot (t 0) := by
    nlinarith [circleRoot_mul_self hr, circleRoot_pos hr, hr.1]
  refine Or.inr (Or.inr ⟨fun e ↦ ?_, fun e ↦ ?_⟩)
  · have e' : (1 - (s : ℝ)) * (3 / 5 - circleRoot (t 0)) + (s : ℝ) * (t 0 - 1 / 2) = 0 := e
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith : t 0 - 1 / 2 ≤ 0)]
  · have e' : -((1 - (s : ℝ)) * circleRoot (t 0)) + (s : ℝ) = 0 := e
    nlinarith [hr.1]

/-- **The leg labelled one is in the component of the tilted crossing.** -/
theorem π₀_mk_risingLeg :
    SSet.π₀.mk (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (labelsIndex (SegalGamma.segalMorphism 2 1) 1)).app (op ⦋0⦌) elbowLegs) =
      SSet.π₀.mk halfEdge := by
  refine π₀_mk_member crossingGraph crossingGraph_wall crossingGraph_half ?_ ?_
  · refine (fieldBord_map_apply
      (labelsIndex (SegalGamma.segalMorphism 2 1) 1) elbowLegs.1).trans ?_
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
    · funext r
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
        (funext fun j ↦ funext fun x ↦ ?_) <;>
      · change ![_, _] j = ![_, _] j
        fin_cases j <;> norm_num
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
      refine mem_part_reindex_self.trans (Iff.trans ?_ (crossingGraph.mem_part_member _).symm)
      have hheight : ∀ t : ℝ,
          crossingGraph.height 0 (t, ((0 : I) : ℝ)) = elbowGraphs.height 1 (t, ((0 : I) : ℝ)) :=
        fun t ↦ show (1 - ((0 : I) : ℝ)) * (3 / 5 - circleRoot t) + ((0 : I) : ℝ) * (t - 1 / 2) =
          3 / 5 + legSide 1 * circleRoot t by simp [legSide]; ring
      have hspan : p.1.2 ∈ crossingIntervals.span 0 ↔ p.1.2 ∈ legsIntervals.span 0 := by
        rw [mem_span_crossingIntervals, mem_span_legsIntervals]
        simp
      constructor
      · rintro ⟨-, (i : Fin 2), hφ, hi⟩
        obtain rfl : i = 1 := by
          rw [Bridge.toCanonGamma_map_segalMorphism] at hφ
          by_contra hne
          exact Option.some_ne_none _ (hφ.symm.trans (if_neg hne))
        obtain ⟨ht, hx⟩ := (elbowGraphs.mem_part_member _).1 hi
        exact ⟨hspan.2 ht, hx.trans (congrArg (Pi.single 0) (hheight _).symm)⟩
      · rintro ⟨ht, hx⟩
        refine ⟨mem_box_iff.2 (mem_span_legsIntervals.1 (hspan.1 ht)), (1 : Fin 2), ?_,
          (elbowGraphs.mem_part_member _).2
            ⟨hspan.1 ht, hx.trans (congrArg (Pi.single 0) (hheight _))⟩⟩
        rw [Bridge.toCanonGamma_map_segalMorphism]
        rfl
    · obtain ⟨hu, i, hi⟩ := (crossingGraph.mem_total_member _).1 hp'
      let y := CobordismLow.Opens.basePoint
        (elbowGraphs.member (a := ⦋0⦌) (ContinuousMap.const _ 0)) _ _ _ ⟨p, hp⟩
      have hu' : p.1.2 ∈ legsIntervals.span 0 := by
        have h := mem_span_crossingIntervals.1 hu
        exact mem_span_legsIntervals.2 (by simpa using h)
      have hi' : p.1.1 = Pi.single 0 (elbowGraphs.height 1 (p.1.2 0, ((0 : I) : ℝ))) := by
        refine hi.trans (congrArg (Pi.single 0) ?_)
        change (1 - ((0 : I) : ℝ)) * (3 / 5 - circleRoot (p.1.2 0)) +
          ((0 : I) : ℝ) * (p.1.2 0 - 1 / 2) = 3 / 5 + legSide 1 * circleRoot (p.1.2 0)
        simp [legSide]
        ring
      refine (elbowGraphs.value_member _ y (i := 1) hi').trans
        (Eq.trans ?_ (crossingGraph.value_member _ ⟨p, hp'⟩ hi).symm)
      have hu₁ := velocity_eq_planePoint elbowGraphs (q := (p.1.2, (0 : I))) hu'
        (wallCoord_velocity_elbowGraphs 1 hu')
      have hu₂ := velocity_eq_planePoint crossingGraph (q := (p.1.2, (0 : I))) hu
        (wallCoord_velocity_crossingGraph i hu)
      have hd : crossingGraph.dir i (p.1.2 0, ((0 : I) : ℝ)) =
          elbowGraphs.dir 1 (p.1.2 0, ((0 : I) : ℝ)) := by
        simp [crossingGraph, elbowGraphs, legSide]
      have hc : crossingGraph.scale i (p.1.2 0, ((0 : I) : ℝ)) =
          elbowGraphs.scale 1 (p.1.2 0, ((0 : I) : ℝ)) := by
        simp [crossingGraph, elbowGraphs, legSide]
      have hv : elbowGraphs.velocity 1 (p.1.2, (0 : I)) =
          crossingGraph.velocity i (p.1.2, (0 : I)) := by
        rw [hu₁, hu₂]
        simp [legSide, neg_div]
      change (lineTuple (elbowGraphs.dir 1 (p.1.2 0, ((0 : I) : ℝ)))
          (elbowGraphs.scale 1 (p.1.2 0, ((0 : I) : ℝ))) (elbowGraphs.velocity 1 (p.1.2, (0 : I))),
          nonzeroTimes (elbowGraphs.dir 1 (p.1.2 0, ((0 : I) : ℝ)))) =
        (lineTuple (crossingGraph.dir i (p.1.2 0, ((0 : I) : ℝ)))
          (crossingGraph.scale i (p.1.2 0, ((0 : I) : ℝ)))
            (crossingGraph.velocity i (p.1.2, (0 : I))),
          nonzeroTimes (crossingGraph.dir i (p.1.2 0, ((0 : I) : ℝ))))
      rw [hd, hc, hv]
  · let ρ : StructuredFamily (fieldStructure (frameType 1 1)) 1 (fun _ : Fin 1 ↦ 1) ⦋0⦌ :=
      StructuredFamily.reindex (Wall.sideCrossing 0).1
        (Bridge.toCanonGamma.map lineIndexIso.inv.1).toFun
        (fun i ↦ (lineIndexIso.inv.2.unop i).toOrderHom) (𝟙 _)
    let E := ((sideSub (Wall.wallSide 0)).toDiagram.map lineIndexIso.inv).app (op ⦋0⦌)
      (Wall.sideCrossing 0)
    have hE : E.1 = ρ := fieldBord_map_apply lineIndexIso.inv (Wall.sideCrossing 0).1
    have hfam : (halfEdge.1 :
        StructuredFamily (fieldStructure (slicedType 1)) 1 (fun _ : Fin 1 ↦ 1) ⦋0⦌).family =
          ρ.family :=
      Eq.trans rfl (congrArg (fun τ : StructuredFamily (fieldStructure (frameType 1 1)) 1
        (fun _ : Fin 1 ↦ 1) ⦋0⦌ ↦ τ.family) hE)
    have hval : ∀ (τ : StructuredFamily (fieldStructure (frameType 1 1)) 1 (fun _ : Fin 1 ↦ 1) ⦋0⦌)
        (_ : τ = ρ) (q : τ.family.total), value τ q = Wall.crossingVec 0 := by
      rintro _ rfl q
      exact Wall.value_sideCrossing 0
        (CobordismLow.Opens.basePoint (Wall.sideCrossing 0).1 _ _ _ q)
    refine StructuredFamily.eq_of_value_eq
      (hfam.trans (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_))) fun p hp hp' ↦ ?_
    · funext r
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
        (funext fun j ↦ funext fun x ↦ ?_)
      · fin_cases j
        · change (0 : ℝ) = -(1 / 2) + ((1 : I) : ℝ) / 2
          norm_num
        · change (3 / 4 : ℝ) = 7 / 8 - ((1 : I) : ℝ) / 8
          norm_num
      · fin_cases j
        · change (1 / 4 : ℝ) = 1 / 2 - ((1 : I) : ℝ) / 4
          norm_num
        · change (1 : ℝ) = 15 / 16 + ((1 : I) : ℝ) / 16
          norm_num
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
      have hone : ∀ t : ℝ, crossingGraph.height 0 (t, ((1 : I) : ℝ)) = t - 1 / 2 := fun t ↦
        show (1 - ((1 : I) : ℝ)) * (3 / 5 - circleRoot t) + ((1 : I) : ℝ) * (t - 1 / 2) = _ by
          simp
      have hspan : ∀ t : Fin 1 → ℝ, t ∈ crossingIntervals.span 1 ↔ t 0 ∈ Ioo (0 : ℝ) 1 :=
        fun t ↦ mem_span_crossingIntervals.trans (by norm_num)
      refine mem_part_reindex_self.trans (Iff.trans ?_ (crossingGraph.mem_part_member _).symm)
      constructor
      · rintro ⟨-, β', -, hp⟩
        obtain ⟨hx, ht⟩ := (Wall.mem_part_sideCrossing 0).1 hp
        exact ⟨(hspan _).2 (ht 0), hx.trans (congrArg (Pi.single 0) (hone _).symm)⟩
      · rintro ⟨ht, hx⟩
        refine ⟨mem_box_iff.2 ((hspan _).1 ht), (0 : Fin 1), rfl,
          (Wall.mem_part_sideCrossing 0).2 ⟨hx.trans (congrArg (Pi.single 0) (hone _)), fun i ↦ ?_⟩⟩
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact (hspan _).1 ht
    · obtain ⟨hu, i, hi⟩ := (crossingGraph.mem_total_member _).1 hp'
      refine Eq.trans ?_ (crossingGraph.value_member _ ⟨p, hp'⟩ hi).symm
      refine Eq.trans (congrArg (heightTilt (k := 0) 1 one_ne_zero)
        (hval E.1 hE ⟨p, hp⟩)) ?_
      have hu₂ := velocity_eq_planePoint crossingGraph (q := (p.1.2, (1 : I))) hu
        (wallCoord_velocity_crossingGraph i hu)
      have hdir : crossingGraph.dir i (p.1.2 0, ((1 : I) : ℝ)) = ![1, 1] := by
        simp [crossingGraph]
      have hsc : crossingGraph.scale i (p.1.2 0, ((1 : I) : ℝ)) = 1 := by
        simp [crossingGraph]
      have h0 : Wall.crossingVec 0 0 = planePoint 1 1 :=
        (Wall.crossingVec_last 0).trans (Prod.ext rfl (funext fun r ↦ by
          obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
          simp [planePoint]))
      have hb₁ : tiltedTimes 1 (Wall.crossingVec 0) ((heightIndex 0).succAbove 0) = 1 := by
        refine (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ (0 : Fin 1)).trans ?_
        change (Wall.crossingVec 0 0).2 (Fin.last 0) = 1
        rw [h0]
        rfl
      have hb : tiltedTimes 1 (Wall.crossingVec 0) = ![1, 1] := funext fun r ↦ by
        induction r using Fin.succAboveCases (heightIndex 0) with
        | x =>
          rw [tiltedTimes_height, show heightIndex 0 = (0 : Fin 2) from rfl]
          rfl
        | p q =>
          obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) q 0
          exact hb₁
      have hvel : (1 - ((1 : I) : ℝ)) * (p.1.2 0 / circleRoot (p.1.2 0)) + ((1 : I) : ℝ) = 1 := by
        simp
      change (graphVector (heightIndex 0) (tiltedTimes 1 (Wall.crossingVec 0)) (Wall.crossingVec 0),
          tiltedLastTimes 1 one_ne_zero (Wall.crossingVec 0)) =
        (lineTuple (crossingGraph.dir i (p.1.2 0, ((1 : I) : ℝ)))
          (crossingGraph.scale i (p.1.2 0, ((1 : I) : ℝ)))
            (crossingGraph.velocity i (p.1.2, (1 : I))),
          nonzeroTimes (crossingGraph.dir i (p.1.2 0, ((1 : I) : ℝ))))
      rw [hu₂, hvel, hdir, hsc]
      refine Prod.ext (funext fun r ↦ ?_) (Subtype.ext (hb.trans (nonzeroTimes_val fun e ↦ by
        simpa using congrFun e 0).symm))
      change graphVector (heightIndex 0) (tiltedTimes 1 (Wall.crossingVec 0)) (Wall.crossingVec 0)
        r = lineTuple ![1, 1] 1 (planePoint 1 1) r
      induction r using Fin.succAboveCases (heightIndex 0) with
      | x =>
        rw [CobordismGeneral.Values.graphVector_self, tiltedTimes_height, Fin.sum_univ_one, hb₁, h0,
          show heightIndex 0 = (0 : Fin 2) from rfl]
        simp [lineTuple]
      | p q =>
        obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) q 0
        rw [CobordismGeneral.Values.graphVector_succAbove, h0,
          show (heightIndex 0).succAbove (0 : Fin 1) = (1 : Fin 2) from rfl]
        simp [lineTuple]

end CobordismProgram.Walls
