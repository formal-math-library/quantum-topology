import Canon.CobordismProgram.Wall.Proofs.Strands.GapTime
import Canon.CobordismProgram.Wall.Proofs.Strands.Standard
import Mathlib.Topology.Order.ProjIcc

/-!
# Stages between a family of strands and standard strands

A family of strands becomes standard in three successive stages: the coordinates after the first
are moved up by one; the first coordinate goes linearly to the time less the time of sign change;
the intervals go linearly to standard ones while the time of the sheets is shrunk to the middle.
Every stage is a family of strands with the same classes.

## Main definitions

* `CobordismProgram.Strands.ramp i w`: the amount of the `i`-th stage done at a parameter.
* `CobordismProgram.Strands.stageCurves hσ w`: the strands at a stage.

## Main results

* `CobordismProgram.Strands.isStrandFamily_stageCurves`: every stage is a family of strands.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Strands

variable {l m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The amount of the stage of number `i` of three that is done at a parameter of the whole. -/
def ramp (i : ℕ) (w : C(TopologicalSimplex l, unitInterval)) :
    C(TopologicalSimplex l, unitInterval) :=
  ⟨fun s ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (w s : ℝ) - i),
    continuous_projIcc.comp (by fun_prop)⟩

/-- A later stage starts when the earlier one is done. -/
theorem ramp_eq_one_of_ne_zero {i : ℕ} {w : C(TopologicalSimplex l, unitInterval)}
    {s : TopologicalSimplex l} (h : (ramp (i + 1) w s : ℝ) ≠ 0) : (ramp i w s : ℝ) = 1 := by
  have h' : (0 : ℝ) < 3 * (w s : ℝ) - ((i + 1 : ℕ) : ℝ) := not_le.1 fun hle ↦ h (by
    simp only [ramp, ContinuousMap.coe_mk]
    rw [Set.projIcc_of_le_left zero_le_one hle])
  push_cast at h'
  simp only [ramp, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_right_le zero_le_one (by linarith)]

/-- At the start no stage is done. -/
theorem ramp_zero (i : ℕ) {w : C(TopologicalSimplex l, unitInterval)} {s : TopologicalSimplex l}
    (h : (w s : ℝ) = 0) : (ramp i w s : ℝ) = 0 := by
  simp only [ramp, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_le_left zero_le_one (by rw [h]; simp)]

/-- At the end all three stages are done. -/
theorem ramp_one {i : ℕ} (hi : i ≤ 2) {w : C(TopologicalSimplex l, unitInterval)}
    {s : TopologicalSimplex l} (h : (w s : ℝ) = 1) : (ramp i w s : ℝ) = 1 := by
  have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  simp only [ramp, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_right_le zero_le_one (by rw [h]; linarith)]

/-- A point at a stage: the first coordinate on the way to `y`, the others on the way up by one. -/
def stagePoint (v z y : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  consCoord ((1 - z) * x 0 + z * y) fun j ↦ (1 - v) * x (j + 1) + v * x j

/-- Points at a stage determine the points they come from. -/
theorem eq_of_stagePoint {v z y y' : ℝ} {x x' : ℕ → ℝ} (hvz : z ≠ 0 → v = 1)
    (h : stagePoint v z y x = stagePoint v z y' x') : x = x' := by
  obtain ⟨h₀, hs⟩ := consCoord_inj.1 h
  rcases eq_or_ne v 1 with hv | hv
  · funext j
    simpa [hv] using congrFun hs j
  · have hz : z = 0 := by_contra fun e ↦ hv (hvz e)
    funext j
    induction j with
    | zero => simpa [hz] using h₀
    | succ j ih =>
      have := congrFun hs j
      rw [ih] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 hv.symm) (by linarith)

/-- Convex combinations keep strict inequalities. -/
theorem lt_mix {g x y x' y' : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (h : x < y) (h' : x' < y') :
    (1 - g) * x + g * x' < (1 - g) * y + g * y' := by
  rcases hg.1.eq_or_lt with e | e
  · subst e
    simpa using h
  · nlinarith [mul_pos e (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 hg.2) (sub_pos.2 h).le]

/-- The times over a box are bounded. -/
theorem exists_bounds_span (I : IntervalGrid k l) :
    ∃ L U : ℝ, ∀ q ∈ span I, q.1 ∈ Icc L U := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  obtain ⟨L, hL⟩ := (isCompact_range ((I 0).continuous_lo 0)).bddBelow
  obtain ⟨U, hU⟩ := (isCompact_range ((I 0).continuous_hi (Fin.last _))).bddAbove
  exact ⟨L, U, fun q hq ↦ ⟨(hL (mem_range_self q.2)).trans hq.1.le,
    hq.2.le.trans (hU (mem_range_self q.2))⟩⟩

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}

/-- The time of sign change at a stage. -/
def stageGap (w : C(TopologicalSimplex a.len, unitInterval)) (f : Sheet σ)
    (s : TopologicalSimplex a.len) : ℝ :=
  (1 - (ramp 2 w s : ℝ)) * gapTime σ f.1 s +
    (ramp 2 w s : ℝ) * stdGap (sheetClass σ f.1).val

/-- The grid at a stage. -/
def stageGrid (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a)
    (w : C(TopologicalSimplex a.len, unitInterval)) : IntervalGrid k a.len :=
  mixGrid σ.family.intervals (stdGrid k a.len) (ramp 2 w)

/-- The time on a sheet at a stage. -/
def stageTime (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a)
    (w : C(TopologicalSimplex a.len, unitInterval)) (q : ℝ × TopologicalSimplex a.len) : ℝ :=
  shrinkTime σ.family.intervals (stdGrid k a.len) (ramp 2 w) q

variable (hσ : IsStrandFamily σ) (w : C(TopologicalSimplex a.len, unitInterval))

include hσ in
/-- The time of sign change at a stage moves continuously. -/
theorem continuous_stageGap (f : Sheet σ) : Continuous (stageGap w f) := by
  have := hσ.continuous_gapTime f.2
  unfold stageGap
  fun_prop

/-- **The strands at a stage.** -/
def stageCurves : Curves m k a.len where
  Idx := Sheet σ
  finite := (sheetCurves hσ.increasing).finite
  grid := stageGrid σ w
  map f q := stagePoint (ramp 0 w q.2) (ramp 1 w q.2) (q.1 - stageGap w f q.2)
    (onPlane f.1 (stageTime σ w q, q.2))
  scale f q := (1 - (ramp 2 w q.2 : ℝ)) * sheetScale f (stageTime σ w q, q.2) + ramp 2 w q.2
  label := sheetLabel
  isGraphData :=
    { exists_bound := by
        obtain ⟨N₀, hN⟩ := (shrinkCurves hσ.increasing (stdGrid k a.len)
          (ramp 2 w)).isGraphData.exists_bound_le
        obtain ⟨hz, -⟩ := hN N₀ le_rfl
        obtain ⟨-, hs⟩ := hN (N₀ + 2) (Nat.le_add_right _ _)
        refine ⟨N₀ + 1, fun f q hq j hj ↦ ?_, fun f ↦ ?_⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.lt_of_lt_of_le (Nat.succ_pos N₀) hj)
          have h₁ : onPlane f.1 (stageTime σ w q, q.2) j = 0 := hz f q hq j (by omega)
          have h₂ : onPlane f.1 (stageTime σ w q, q.2) (j + 1) = 0 := hz f q hq _ (by omega)
          simp [stagePoint, h₁, h₂]
        · let g : (ℝ × (Fin (N₀ + 2) → ℝ)) × (ℝ × ℝ × ℝ) → Fin (N₀ + 1) → ℝ := fun z ↦
            Fin.cons ((1 - z.2.2.1) * z.1.2 0 + z.2.2.1 * (z.1.1 - z.2.2.2))
              fun j : Fin N₀ ↦ (1 - z.2.1) * z.1.2 j.succ.castSucc + z.2.1 * z.1.2 ⟨j, by omega⟩
          have hg : ContDiff ℝ ∞ g := by
            refine contDiff_pi.2 fun j ↦ ?_
            refine Fin.cases ?_ (fun j ↦ ?_) j <;>
              simp only [g, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
          have hh := IsSmoothAlongFibres.of_contDiff_param (g := g) hg
            (φ := fun s ↦ ((ramp 0 w s : ℝ), (ramp 1 w s : ℝ), stageGap w f s))
            ((continuous_subtype_val.comp (ramp 0 w).continuous).prodMk
              ((continuous_subtype_val.comp (ramp 1 w).continuous).prodMk
                (continuous_stageGap hσ w f))) univ
          have hin : IsSmoothAlongFibres (fun q : ℝ × TopologicalSimplex a.len ↦
              (q.1, fun j : Fin (N₀ + 2) ↦ onPlane f.1 (stageTime σ w q, q.2) j))
              (span (stageGrid σ w)) :=
            ((IsSmoothAlongFibres.of_contDiff (g := fun t : ℝ ↦ t) contDiff_id)).prodMk (hs f)
          refine (hh.comp hin (isOpen_span _) isOpen_univ (mapsTo_univ _ _)).congr
            (isOpen_span _) fun q _ ↦ funext fun j ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [g, stagePoint]
      bounded := fun f j ↦ by
        have hD := (shrinkCurves hσ.increasing (stdGrid k a.len) (ramp 2 w)).isGraphData
        obtain ⟨L, U, hLU⟩ := exists_bounds_span (stageGrid σ w)
        choose B hB using fun i ↦ (hD.bounded f i).exists_norm_le
        have : CompactSpace (TopologicalSimplex a.len) :=
          isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
        let K : Set (ℝ × ℝ × ℝ × ℝ × TopologicalSimplex a.len) :=
          Icc L U ×ˢ (Metric.closedBall 0 (B 0) ×ˢ (Metric.closedBall 0 (B (j - 1)) ×ˢ
            (Metric.closedBall 0 (B j) ×ˢ univ)))
        have hK : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
          ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod isCompact_univ)))
        let G : ℝ × ℝ × ℝ × ℝ × TopologicalSimplex a.len → ℝ := fun z ↦
          if j = 0 then (1 - (ramp 1 w z.2.2.2.2 : ℝ)) * z.2.1 +
            (ramp 1 w z.2.2.2.2 : ℝ) * (z.1 - stageGap w f z.2.2.2.2)
          else (1 - (ramp 0 w z.2.2.2.2 : ℝ)) * z.2.2.2.1 + (ramp 0 w z.2.2.2.2 : ℝ) * z.2.2.1
        have hG : Continuous G := by
          have := continuous_stageGap hσ w f
          by_cases h : j = 0 <;> simp only [G, h, if_true, if_false] <;> fun_prop
        refine (hK.image hG).isBounded.subset ?_
        rintro _ ⟨q, hq, rfl⟩
        have hball : ∀ i, onPlane f.1 (stageTime σ w q, q.2) i ∈ Metric.closedBall 0 (B i) :=
          fun i ↦ mem_closedBall_zero_iff.2 (hB i _ ⟨q, hq, rfl⟩)
        set X := onPlane f.1 (stageTime σ w q, q.2) with hX
        refine ⟨(q.1, X 0, X (j - 1), X j, q.2),
          ⟨hLU q hq, hball 0, hball (j - 1), hball j, trivial⟩, ?_⟩
        cases j with
        | zero => simp [G, stagePoint, ← hX]
        | succ j => simp [G, stagePoint, ← hX]
      injective := fun q hq f f' e ↦
        Sheet.eq_of_apply_eq hσ.increasing (mapsTo_shrinkTime _ _ _ hq)
          (eq_of_stagePoint (fun h ↦ ramp_eq_one_of_ne_zero h) e) }
  scale_pos f q hq :=
    (shrinkCurves hσ.increasing (stdGrid k a.len) (ramp 2 w)).scale_pos f q hq
  continuousOn_scale f :=
    (shrinkCurves hσ.increasing (stdGrid k a.len) (ramp 2 w)).continuousOn_scale f

/-- The first coordinate at a stage. -/
theorem map_stageCurves_zero (f : Sheet σ) (q : ℝ × TopologicalSimplex a.len) :
    (stageCurves hσ w).map f q 0 =
      (1 - (ramp 1 w q.2 : ℝ)) * height σ f.1 (stageTime σ w q) q.2 +
        (ramp 1 w q.2 : ℝ) * (q.1 - stageGap w f q.2) :=
  rfl

include hσ in
/-- The first coordinate at a stage is negative over exactly the intervals below the class, and
vanishes over none. -/
theorem stage_sign (f : Sheet σ) (y : Fin (k 0 + 1)) {t : ℝ} {s : TopologicalSimplex a.len}
    (ht : (t, s) ∈ span (stageGrid σ w))
    (hy : t ∈ Icc ((stageGrid σ w 0).lo y s) ((stageGrid σ w 0).hi y s)) :
    (y.val < (sheetClass σ f.1).val → (stageCurves hσ w).map f (t, s) 0 < 0) ∧
      ((sheetClass σ f.1).val ≤ y.val → 0 < (stageCurves hσ w).map f (t, s) 0) := by
  have hg := (ramp 2 w s).2
  obtain ⟨hz₀, hz₁⟩ := (ramp 1 w s).2
  obtain ⟨hgap₁, hgap₂⟩ := hσ.gapTime_spec f.2 y s
  obtain ⟨hstd₁, hstd₂⟩ := stdGap_spec (k := k) (sheetClass σ f.1).val y s
  rw [map_stageCurves_zero]
  rcases hz₁.eq_or_lt with hz | hz
  · simp only [hz, sub_self, zero_mul, zero_add, one_mul, sub_neg, sub_pos]
    refine ⟨fun h ↦ hy.2.trans_lt ?_, fun h ↦ lt_of_lt_of_le ?_ hy.1⟩
    · exact lt_mix hg (hgap₁ h) (hstd₁ h)
    · exact lt_mix hg (hgap₂ h) (hstd₂ h)
  · have hg0 : (ramp 2 w s : ℝ) = 0 := by_contra fun e ↦ hz.ne (ramp_eq_one_of_ne_zero e)
    have hA : stageTime σ w (t, s) = t := shrinkTime_zero _ _ hg0 t
    have hgap : stageGap w f s = gapTime σ f.1 s := by simp [stageGap, hg0]
    have hyσ : t ∈ Icc ((σ.family.intervals 0).lo y s) ((σ.family.intervals 0).hi y s) := by
      simpa [stageGrid, mixGrid, IntervalFamily.combine, hg0] using hy
    have htσ : (t, s) ∈ span σ.family.intervals := by
      have := mapsTo_shrinkTime σ.family.intervals (stdGrid k a.len) (ramp 2 w) ht
      simpa only [shrinkTime_zero _ _ hg0] using this
    obtain ⟨hneg, hpos⟩ := hσ.height_sign f.2 htσ
    simp only [hA, hgap]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : t < gapTime σ f.1 s := hyσ.2.trans_lt (hgap₁ h)
      nlinarith [hneg.2 h', mul_nonpos_of_nonneg_of_nonpos hz₀ (sub_nonpos.2 h'.le)]
    · have h' : gapTime σ f.1 s < t := (hgap₂ h).trans_le hyσ.1
      nlinarith [hpos.2 h', mul_nonneg hz₀ (sub_nonneg.2 h'.le)]

/-- At a zero of the first coordinate it increases. -/
theorem velocity_stage_pos (f : Sheet σ) {q : ℝ × TopologicalSimplex a.len}
    (hq : q ∈ span (stageGrid σ w)) (h0 : (stageCurves hσ w).map f q 0 = 0) :
    0 < velocity ((stageCurves hσ w).map f) q 0 := by
  obtain ⟨t, s⟩ := q
  obtain ⟨hz₀, hz₁⟩ := (ramp 1 w s).2
  change 0 < deriv (fun u ↦ (stageCurves hσ w).map f (u, s) 0) t
  simp only [map_stageCurves_zero] at h0 ⊢
  rcases hz₁.eq_or_lt with hz | hz
  · simp [hz]
  · have hg0 : (ramp 2 w s : ℝ) = 0 := by_contra fun e ↦ hz.ne (ramp_eq_one_of_ne_zero e)
    have hA : ∀ u, stageTime σ w (u, s) = u := shrinkTime_zero _ _ hg0
    have hgap : stageGap w f s = gapTime σ f.1 s := by simp [stageGap, hg0]
    have htσ : (t, s) ∈ span σ.family.intervals := by
      have := mapsTo_shrinkTime σ.family.intervals (stdGrid k a.len) (ramp 2 w) hq
      simpa only [shrinkTime_zero _ _ hg0] using this
    obtain ⟨hneg, hpos⟩ := hσ.height_sign f.2 htσ
    simp only [hA, hgap] at h0 ⊢
    have hh : height σ f.1 t s = 0 := by
      rcases lt_trichotomy (height σ f.1 t s) 0 with h | h | h
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hz₀ (sub_nonpos.2 (hneg.1 h).le)]
      · exact h
      · nlinarith [mul_nonneg hz₀ (sub_nonneg.2 (hpos.1 h).le)]
    have hd : HasDerivAt (fun u ↦ height σ f.1 u s) (velocity (onPlane f.1) (t, s) 0) t :=
      f.2.hasDerivAt σ.family.isBordismFamily_total (isMoving_of_increasing hσ.increasing) htσ 0
    have hd' : HasDerivAt (fun u ↦ (1 - (ramp 1 w s : ℝ)) * height σ f.1 u s +
        (ramp 1 w s : ℝ) * (u - gapTime σ f.1 s))
        ((1 - (ramp 1 w s : ℝ)) * velocity (onPlane f.1) (t, s) 0 + (ramp 1 w s : ℝ) * 1) t :=
      (hd.const_mul _).add (((hasDerivAt_id t).sub_const _).const_mul _)
    rw [hd'.deriv]
    nlinarith [mul_pos (sub_pos.2 hz) (hσ.velocity_pos f.2 htσ hh)]

/-- **Every stage is a family of strands.** -/
theorem isStrandFamily_stageCurves : IsStrandFamily (stageCurves hσ w).family where
  increasing := Curves.isIncreasing_family _
  inward p h0 := by
    obtain ⟨hq, f, -, e⟩ := (stageCurves hσ w).total_bordism.le p.2
    refine lt_of_lt_of_eq ?_
      (congrFun (congrArg Prod.fst ((stageCurves hσ w).frame_eq (p := p) e)) 0).symm
    exact mul_pos ((stageCurves hσ w).scale_pos f _ hq)
      (velocity_stage_pos hσ w f hq ((congrFun e 0).trans h0))
  offCuts y p hy h0 := by
    obtain ⟨hq, f, -, e⟩ := (stageCurves hσ w).total_bordism.le p.2
    obtain ⟨h₁, h₂⟩ := stage_sign hσ w f y hq hy
    rw [← congrFun e 0] at h0
    rcases lt_or_ge y.val (sheetClass σ f.1).val with h | h
    · exact (h₁ h).ne h0
    · exact (h₂ h).ne' h0

end CobordismProgram.Strands
