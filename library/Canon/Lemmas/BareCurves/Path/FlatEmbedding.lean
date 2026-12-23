/-
The shifted conormal of a knot is a closed submanifold of the resolved conifold.
-/
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Path.FlatPart
import Canon.Lemmas.BareCurves.Path.FlatPoint

/-!
# The shifted conormal in the resolved conifold is closed

## Main result

* `BareCurves.IsFlatConormal.isClosedEmbedding`: the statement.
-/

open Homfly (Annulus.region)
open KnotContact Metric Set SkeinCount Topology


namespace BareCurves

variable {K : SpaceKnot} {b g : ℝ → ℝ} {N N' : ℝ → Space} {R h : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {e : X → Coord} {i : thickening Annulus.region → X}

/-- The shifted conormal is closed in the resolved conifold. -/
theorem IsFlatConormal.isClosedEmbedding (hK : IsFlatConormal E K b g N N' R h e i) :
    IsClosedEmbedding i := by
  have hh := hK.height_pos
  -- the shifted conormal in a flat part
  have hj (m : thickening Annulus.region) :
      4 * h ≤ ‖(conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).2‖ :=
    hK.le_norm _ ⟨_, by simp [conormalPoint], (inner_conormalPoint_zero hK.toIsConormalFrame _).2.2⟩
  have hj' (m : thickening Annulus.region) :
      ‖(conormalPoint K b g N N' 0 0 0 (torusCoord 0 m)).1‖ < R := by
    simpa [conormalPoint] using hK.norm_lt (torusCoord 0 m).1
  let j (m : thickening Annulus.region) : flatPart (R + 1) h :=
    ⟨conormalPoint K b g N N' 0 0 0 (torusCoord 0 m), (hj' m).trans (lt_add_one R), by
      linarith [hj m]⟩
  obtain ⟨σ, -, -, -, h1, h2⟩ := exists_flatForm (i := j) hK.toIsConormalFrame one_pos hh
    fun _ => rfl
  have hjc : IsClosedEmbedding j := ⟨h1.1.isEmbedding, h2⟩
  have h0 (q : flatPart (R + 1) h) : (q : Phase).2 ≠ 0 := norm_pos_iff.1 (hh.trans q.2.2)
  have hc : Continuous fun m => e (i m) :=
    (contDiffOn_flatPoint.continuousOn.comp_continuous (continuous_subtype_val.comp hjc.continuous)
      fun m => h0 (j m)).congr fun m => (hK.apply_eq m).symm
  have hp : IsProperMap fun m => e (i m) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun C hC => ?_⟩
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn contDiff_level.continuous.continuousOn
    have h3 : IsCompact (closedBall (0 : Space) R ×ˢ
        (closedBall (0 : Space) M ∩ {y | 4 * h ≤ ‖y‖})) := (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm))
    refine (hjc.isCompact_preimage ((IsInducing.subtypeVal.isCompact_preimage_iff fun q hq => ?_).2
      h3)).of_isClosed_subset (hC.isClosed.preimage hc) fun m hm => ?_
    · obtain ⟨h4, -, h5⟩ := hq
      exact ⟨⟨q, (mem_closedBall_zero_iff.1 h4).trans_lt (lt_add_one R),
        (by linarith : h < 4 * h).trans_le h5⟩, rfl⟩
    · have h4 : level (e (i m)) ≤ M := (le_abs_self _).trans (hM _ hm)
      rw [hK.apply_eq, level_flatPoint (h0 (j m))] at h4
      exact ⟨mem_closedBall_zero_iff.2 (hj' m).le, mem_closedBall_zero_iff.2
        ((le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans h4),
          hj m⟩
  have he := hK.isSmoothEmbedding.isEmbedding
  have h3 : IsClosedEmbedding fun m => e (i m) := .of_continuous_injective_isClosedMap hc
    (fun m m' hm => hjc.injective (Subtype.ext (injOn_flatPoint (h0 (j m)) (h0 (j m'))
      ((hK.apply_eq m).symm.trans (hm.trans (hK.apply_eq m')))))) hp.isClosedMap
  refine ⟨.of_comp (he.continuous_iff.2 hc) he.continuous h3.isEmbedding, ?_⟩
  rw [← he.injective.preimage_image (range i), ← range_comp]
  exact h3.isClosed_range.preimage he.continuous

end BareCurves
