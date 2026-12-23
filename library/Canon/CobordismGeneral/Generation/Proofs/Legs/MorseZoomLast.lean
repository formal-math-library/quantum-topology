import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomEnd
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomStart

/-!
# The last stage of the zoom

At the last stage the zoomed times are those of the quadratic data at zoom factor zero, the
positions are the standard ones, the frames at the centres are the unit vectors and the labels are
those of the centres.  So the zoomed patches end at the family of the data.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.coordinateFrame_zero`: frames at the chosen points.
* `CobordismGeneral.Generation.HasMorseCentre.zoomTimes_zero`: the times at factor zero.
* `CobordismGeneral.Generation.IsZoomWindow.labelled_zoomPatches_one`: the last stage.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Patches (markPoint padCoords inclLinear_padCoords)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateTag labelled
  frameCoords_combination)
open scoped Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}
  {D : MovingGrid (Canon.TopologicalSimplex a.len) k₀}

/-- **At the chosen points the frames are the unit vectors**, with the labels there. -/
theorem IsPatchedAround.coordinateFrame_zero (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) :
    coordinateFrame σ (pointMap σ c) (0, s) = (fun j ↦ Pi.single j 1) ∧
      ∀ i, coordinateTag σ (pointMap σ c) i (0, s) = (pointValue σ c s).2 := by
  obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
  have h0 := hσ.zero_mem_coordDomain s
  have hval : value σ ⟨_, (hW.mem_inter h0).2⟩ = pointValue σ c s := by
    rw [pointValue_eq σ c (hσ.mem s)]
    refine congrArg (value σ) (Subtype.ext ?_)
    change inclPoint _ (pointMap σ c (0, s), s) = (c s, s)
    rw [inclPoint_eq, pointMap, hσ.coordPoint_zero, inclLinear_projLinear_pointBound (hσ.mem s)]
  refine ⟨funext fun j ↦ ?_, fun i ↦ ?_⟩
  · have hd := hW.fibreDeriv_frame h0 j
    rw [hval] at hd
    set v := coordinateFrame σ (pointMap σ c) (0, s) j
    have he : fibreDeriv (pointMap σ c) (0, s) v =
        projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 j) :=
      ((projLinear_inclLinear _).symm.trans (congrArg (projLinear (n + 1) (pointBound σ)) hd))
    calc v = pointCoords σ c s (fibreDeriv (pointMap σ c) (0, s) v) :=
          (hσ.pointCoords_fibreDeriv s v).symm
      _ = _ := by
        rw [he]
        have e := frameCoords_combination (hσ.pointValue_fst s).1 (Pi.single j 1)
        rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp), Pi.single_eq_same,
          one_smul] at e
        exact e
  · change (Sites.coordinateValue σ (pointMap σ c) (0, s)).2 = _
    rw [hW.coordinateValue_eq h0, hval]

/-- **The zoomed times at factor zero are those of the data.** -/
theorem HasMorseCentre.zoomTimes_zero (h : HasMorseCentre σ c k) (w : Coord (n + 1))
    (s : Canon.TopologicalSimplex a.len) :
    zoomTimes σ c k (w, s, 0) = (h.zoomData D).times (w, s) := by
  refine funext fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r
  · rw [zoomTimes_last, h.zoomData_times_last]
  · rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · rw [zoomTimes_untimed _ hj, h.zoomData_times_untimed D _ hj, zero_smul,
        h.isPatchedAround.lowerAt_zero, Pi.zero_apply, add_zero]
    · rw [zoomTimes_timed _ ⟨j, hj⟩]
      exact (h.zoomData_times_timed D w s ⟨j, hj⟩).symm

/-- **The zoom ends at the family of the data at zoom factor zero.** -/
theorem IsZoomWindow.labelled_zoomPatches_one {ρ S : Canon.TopologicalSimplex a.len → ℝ}
    {β : Fin m} (h : HasMorseCentre σ c k) (hw : IsZoomWindow σ c k ρ S D) (hρ : Continuous ρ)
    {θ : ∀ r, Fin (k₀ r + 1) →o Fin 2} (hX : (h.zoomData D).IsAdmissible θ)
    {b : SimplexCategory} (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    labelled (isPlaced_zoomPatches (β := β) h hw hρ) (hw.continuousOn_zoomTag h)
        (g.prodMk (ContinuousMap.const _ 1)) = hX.family β g := by
  have h1 : 1 - ((1 : unitInterval) : ℝ) = 0 := by simp
  refine Sites.labelled_congr_point _ _ _ (hX.isPlaced β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u s ↦ ?_) rfl (fun i u s _ ↦ ?_) (fun i u s _ ↦ ?_) fun i u s _ ↦ ?_
  · change (h.zoomData D).times (u, g s) ∈ D.span (g s) ↔
      ‖u‖ < ρ (g s) ∧ zoomTimes σ c k (u, g s, 1 - ((1 : unitInterval) : ℝ)) ∈ D.span (g s)
    rw [h1, h.zoomTimes_zero (D := D)]
    exact ⟨fun hq ↦ ⟨hw.norm_lt_zoomData h (q := (u, g s)) hq, hq⟩, And.right⟩
  · change inclLinear (n + 1) (n + 1 + 1) (markPoint 0 u, (h.zoomData D).times (u, g s)) =
      inclLinear (n + 1) (2 * (n + 1 + 1)) (zoomPosition (n + 1) ((1 : unitInterval) : ℝ)
        (markPoint 0 u), zoomTimes σ c k (u, g s, 1 - ((1 : unitInterval) : ℝ)))
    rw [h1, h.zoomTimes_zero (D := D), ← inclLinear_padCoords (K := 2 * (n + 1 + 1)) (by omega)]
    congr 2
    simp [zoomPosition]
  · change (fun j ↦ Pi.single j 1) = coordinateFrame σ (pointMap σ c)
      ((1 - ((1 : unitInterval) : ℝ)) • u, g s)
    rw [h1, zero_smul, (h.isPatchedAround.coordinateFrame_zero (g s)).1]
  · change (pointValue σ c (g s)).2 = coordinateTag σ (pointMap σ c) _
      ((1 - ((1 : unitInterval) : ℝ)) • u, g s)
    rw [h1, zero_smul, (h.isPatchedAround.coordinateFrame_zero (g s)).2]

end CobordismGeneral.Generation
