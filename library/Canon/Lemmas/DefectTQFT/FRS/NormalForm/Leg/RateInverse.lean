/-
The inverse of a function with positive rate on a segment.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordCurve
import Canon.Lemmas.Analysis.Seeley.Segment

/-!
# Inverses on segments

A function smooth on `[0, 1]` with positive rate there has a smooth inverse on the segment of its
values.

## Main results

* `DefectTQFT.FRS.exists_rateInverse`: the inverse.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- **A smooth inverse on a segment of values.** -/
theorem exists_rateInverse {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin f (Icc 0 1) s) :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (Icc (f 0) (f 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ψ (f s) = s) ∧ ∀ u ∈ Icc (f 0) (f 1), ψ u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨g, hg, hgf⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one hf
  have hgd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv g s := fun s hs => by
    refine (hd s hs).trans_eq ?_
    rw [derivWithin_congr (fun t ht => (hgf t ht).symm) (hgf s hs).symm]
    exact (hg.differentiable (by simp) s).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  obtain ⟨δ, hδ, hδp⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_lt continuous_const (hg.continuous_deriv (by simp))) hgd
  obtain ⟨H, hH, hHd, hHf⟩ := Real.exists_increasing_extend (p := -δ / 2) (q := 1 + δ / 2)
    (f := g) hg.contDiffOn (fun t ht => hδp (Metric.mem_thickening_iff.2
      ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, by
        rw [Real.dist_eq, abs_lt]
        constructor <;> cases max_cases 0 (min 1 t) <;> cases min_cases (1 : ℝ) t <;>
          linarith [ht.1, ht.2]⟩)) (a := 0) (b := 1) (by linarith) zero_le_one (by linarith)
  have hmono : StrictMono H := strictMono_of_deriv_pos hHd
  have heq : ∀ s ∈ Icc (0 : ℝ) 1, H s = f s := fun s hs => (hHf s hs).trans (hgf s hs)
  have hleft : ∀ t, invFun H (H t) = t := leftInverse_invFun hmono.injective
  have hsm : ∀ t, ContDiffAt ℝ ∞ (invFun H) (H t) := fun t => by
    obtain ⟨L, hL, hLs⟩ := RibbonGraphB.exists_leftInverse_contDiffAt hH (hHd t).ne'
    refine hLs.self_of_nhds.congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← ((hH.contDiffAt.hasStrictDerivAt (by simp)).hasStrictFDerivAt_equiv
      (hHd t).ne').map_nhds_eq_of_equiv, eventually_map]
    exact hL.mono fun v hv => (hleft v).trans hv.symm
  have honto : ∀ u ∈ Icc (f 0) (f 1), ∃ s ∈ Icc (0 : ℝ) 1, H s = u := fun u hu =>
    intermediate_value_Icc zero_le_one hH.continuous.continuousOn
      (by rwa [heq 0 ⟨le_rfl, zero_le_one⟩, heq 1 ⟨zero_le_one, le_rfl⟩])
  refine ⟨invFun H, fun u hu => ?_, fun s hs => by rw [← heq s hs, hleft], fun u hu => ?_⟩ <;>
    obtain ⟨s, hs, rfl⟩ := honto u hu
  · exact (hsm s).contDiffWithinAt
  · rwa [hleft]

end DefectTQFT.FRS

end
