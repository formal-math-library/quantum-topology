/-
A fan with free boundary as a graph cell which is a composite through an arc.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerDisc
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerFan

/-!
# A fan with free boundary

The first stage of a fan is joined to the cell of a graph, which is a composite through an arc.

## Main results

* `HigherFusion.FingerFan.exists_graphCell_isArcComposite`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram
open scoped ContDiff

noncomputable section

namespace HigherFusion.FingerFan

/-- **A fan is joined to the cell of a graph, which is a composite through an arc.** -/
theorem exists_graphCell_isArcComposite {r : ℕ} (S : Fan r) :
    ∃ (h : ℝ × (Fin 3 → ℝ) → ℝ) (hh : ContDiff ℝ ∞ h)
      (b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (hb : Continuous b)
      (hli : ∀ q, LinearIndependent ℝ (b q))
      (J : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len 0)
      (hc : (BdryChart.graphOf h hh b hb hli).IsCell J J),
      SSet.π₀.mk (X := ((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1))))
          (BdryChart.cell S.isCell_start fun _ : Fin 1 => 0) =
        SSet.π₀.mk (BdryChart.cell hc fun _ : Fin 1 => 0) ∧
      IsArcComposite (BdryChart.cell hc fun _ : Fin 1 => 0) :=
  ⟨fun q => FingerDisc.height S.κ S.m (0, q.2),
    (FingerDisc.contDiff_height S.κ S.m).comp (contDiff_const.prodMk contDiff_snd),
    fun q => FingerDisc.basis S.κ (0, q.2),
    (FingerDisc.continuous_basis S.κ).comp (continuous_const.prodMk continuous_snd),
    fun q => FingerDisc.linearIndependent_basis S.κ (0, q.2), FingerDisc.discInts S.J₂,
    FingerDisc.isCell_disc S.κ_pos S.abs_sub_le, S.π₀_mk_start,
    FingerDisc.isArcComposite_disc S.κ_pos S.abs_sub_le⟩

end HigherFusion.FingerFan

end
