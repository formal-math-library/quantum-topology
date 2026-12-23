/-
Quasiconvexity in the fibre of a fibred hyperbolic 3-manifold group.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.ScottSwarup
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.ArcExport
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Assembly
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ClosedCase
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CrossingFamily

/-!
# Quasiconvexity in the fibre

A finitely generated subgroup of infinite index in a surface kernel of a closed hyperbolic
3-manifold group is quasiconvex: it has cubic distortion, by crossing chains of axes, the bound on
lines with uncrossed translates and the bound on the periods of short elements.

## Main results

* `LowDimensionalTopology.isQuasiconvex_of_relIndex_eq_zero`
-/

noncomputable section

open Set Function Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace LowDimensionalTopology

/-- **Quasiconvexity in the fibre** (Scott–Swarup). -/
theorem isQuasiconvex_of_relIndex_eq_zero
    {N : Type} [TopologicalSpace N] [CompactSpace N] (St : CompleteStructure N)
    {x : N} (χ : FundamentalGroup N x →* Multiplicative ℤ) {g : ℕ} (hg : 2 ≤ g)
    (e : χ.ker ≃* PresentedGroup {Canon.SurfaceWord.orientableWord g})
    (T : Set (FundamentalGroup N x)) (hT : T.Finite) (hgen : Subgroup.closure T = ⊤)
    (B : Subgroup (FundamentalGroup N x)) (hB : B.FG) (hle : B ≤ χ.ker)
    (hidx : B.relIndex χ.ker = 0) : B.IsQuasiconvex T := by
  refine isQuasiconvex_of_cubicDistortion ?_ St χ hg e T hT hgen B hB hle hidx
  intro K _ _ φ o hDX hfinX hfreeX _ _ S _ ρ hSL hax hD hfin B hB hidx
  obtain ⟨D_X, hDX⟩ := hDX
  obtain ⟨D, hD⟩ := hD
  have harc := Lerf.exists_arc_bound φ hDX hfinX hfreeX ρ hSL hax hfin
  exact Lerf.exists_cubic_chains_finiteIndex φ hDX hfinX hfreeX ρ hSL hax hD hfin
    (Lerf.exists_crossing_chain hD hfin hax) (fun B hB _ => harc B hB)
    (fun B hB hidx =>
      Lerf.exists_period_le_of_uncrossed φ ρ hDX hfinX hfreeX hSL hax hfin hB hidx (harc B hB))
    B hB hidx

end LowDimensionalTopology
