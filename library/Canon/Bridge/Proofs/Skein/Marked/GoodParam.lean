/-
Systems of framed curves are the axes of good links.
-/
import Canon.Bridge.Proofs.Skein.Marked.Reconstruct

/-!
# Good links along framed curves

Thin strips along framed curves are good bands with the curves in the middle: every system of
framed curves of a marked surface is the axis, at the level zero, of a good link.

## Main results

* `Skein.MarkedBridge.exists_goodParam`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F] {B : Set F}

/-- **Good links along framed curves**, with the curves in the middle of the bands. -/
theorem exists_goodParam (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite)
    (T : MarkedCurves F B) :
    ∃ (c : Fin T.numLoops → ℝ × ℝ → F × ℝ) (a : Fin T.numArcs → ℝ × ℝ → F × ℝ),
      IsGoodParam B c a ∧ IsAxis B c a T.loop T.arc ∧ ∀ j t, coreLevel B (a j) t = 0 := by
  obtain ⟨N, P, hP, hspan⟩ := exists_spanning_motion o
  have h := T.isMarkedCurves
  obtain ⟨fl, f, hc⟩ := exists_isCrossing o hP hspan h
  have hfam := isGermFamily_strips (loop := fun _ => T.loop) (arc := fun _ => T.arc) hP (fun _ => h)
    (fun i => (h.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (h.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2)
    (fun _ => hc) (e := fun _ _ _ => 0) (fun _ _ => contDiff_const) fun _ _ _ => by simp
  obtain ⟨r, hr, H⟩ := hfam.exists_pos_forall_class o hB
  obtain ⟨-, L, hL, -⟩ := H r ⟨hr, le_rfl⟩
  obtain ⟨hg, hax, -⟩ := hL 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨_, _, hg, hax, fun j t => ?_⟩
  have key : ∀ b, endLevel B (levelThin (fun _ _ => 0) r (stripArcs P f (fun _ _ => 0) T.arc) j)
      (endTime b) = 0 := fun b => by
    refine (eq_endLevel (endTime_mem b) (uniqueEnd_of_param hg.1 j b) (by norm_num) ?_).symm
    simpa [levelThin, levelMap, levelLine, stripArcs, moved, pushMap_zero hP] using h.end_mem j b
  have h0 := key false
  have h1 := key true
  simp only [endTime, cond_false, cond_true] at h0 h1
  simp [coreLevel, levelLine, h0, h1]

end Skein.MarkedBridge
