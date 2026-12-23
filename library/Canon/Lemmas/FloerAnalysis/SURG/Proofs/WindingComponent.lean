/-
The conformal triangles beside a generator of the winding diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.WindingComponent

/-!
# Conformal triangles beside a generator

Each triangle beside a generator of the winding diagram is conformally a disc in the strip over
its band, also the one that winds round the band of the meridian.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_isDiagTriangle`: the conformal triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

/-- Between `0` and `2 π` the height of a translate has negative difference quotient at `π`. -/
theorem dslope_translateHeight_neg {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    dslope translateHeight π s < 0 := by
  rcases eq_or_ne s π with rfl | hne
  · rw [dslope_same, show deriv translateHeight π = Real.cos π / 4 from
      ((Real.hasDerivAt_sin π).div_const 4).deriv, Real.cos_pi]
    norm_num
  · rw [dslope_of_ne _ hne, slope_def_field, translateHeight, translateHeight, Real.sin_pi,
      zero_div, sub_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_neg_of_pos_of_neg (div_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 h) (by norm_num))
        (by linarith)
    · refine div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (by norm_num)) (by linarith)
      rw [show s = (s - 2 * π) + 2 * π by ring, Real.sin_add_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith)

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}

/-- **The conformal triangle beside a generator**, over each band. -/
theorem exists_isDiagTriangle (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)
    (j : Fin d) : ∃ Ψ, F.IsDiagTriangle a b σ k j Ψ := by
  have hpos : Isotopy.IsPositiveAt (F.band j) 0 := by
    have h := F.band_pos j (0, 0) (by simp)
    have hd := (((F.isBand j).contMDiff (0, 0)).mdifferentiableAt (by simp)).mfderiv
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ, chartAt_self_eq, mfld_simps] at hd
    rw [hd] at h
    exact h
  obtain ⟨hθ0, hθ1⟩ := F.diagHeight_ne_zero hσ hk j
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨hL, -⟩ := F.diagLevel_mem_self hσ (a := a) (b := b) hk
    obtain ⟨-, hiff, hd⟩ := F.windingLevel_eq_iff a b hL
    simp only [IsDiagTriangle, diagTriangle, windingEdge, coreVertex, diagHeight, if_pos] at hθ0 hθ1 ⊢
    exact (F.isBand _).exists_cutTriangle hpos (F.differentiable_windingLevel a b)
      (F.antitone_windingLevel a b) hiff hd hθ0 hθ1
  · obtain ⟨hL, hLπ⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
    simp only [IsDiagTriangle, diagTriangle, windingEdge, coreVertex, diagHeight, if_neg hj]
    exact (F.isBand _).exists_graphTriangle hpos
      (translateHeight_spec.1.differentiable (by simp)) (by simp [translateHeight]) hLπ
      (fun s hs => dslope_translateHeight_neg
        (ordConnected_Ioo.uIcc_subset hL ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hs))
      fun s _ => (translateHeight_spec.2.2 s).trans_lt (by norm_num)

end WindingFrame

end FloerAnalysis.Surgery

end
