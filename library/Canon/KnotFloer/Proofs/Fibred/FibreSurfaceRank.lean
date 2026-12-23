/-
Hat homology of rank at most one from the genus on makes every least Seifert surface a fibre
surface.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.KnotStart
import Canon.KnotFloer.Proofs.Fibred.BallGerms
import Canon.KnotFloer.Proofs.Fibred.FibreSurfaceRoot
import Canon.KnotFloer.Proofs.Fibred.PairSheets
import Canon.KnotFloer.Proofs.Fibred.ProductStep
import Canon.KnotFloer.Proofs.Fibred.Skeleton
import Canon.KnotFloer.Proofs.Fibred.TwoPartsRoot
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.GenusZeroFibre

/-!
# Rank at most one makes fibre surfaces

For a knot of positive genus whose hat homology modulo two has rank at most one at each level from
the genus on, the exterior cut along a least Seifert surface has no two odd parts.  So, down a
hierarchy, the germs along its edge are onto, and the surface has a page function.  A least surface
of genus zero is a disc, which always has one.

## Main results

* `FarFloer.FibredDetection.exists_isPageFunction_of_levelRank_le_one`
* `FarFloer.FibredDetection.isFibreSurface_of_levelRank_le_one`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {K : _root_.Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Page functions from rank one.** If the hat homology modulo two of a knot has rank at most one
at each level from the genus on, every Seifert surface of least genus has a page function. -/
theorem exists_isPageFunction_of_levelRank_le_one {H : GridConcordance.FilteredComplex}
    (hH : GridConcordance.IsHatKnotComplex K H)
    (hrank : ∀ a : ℤ, (_root_.Knot.genus K : ℤ) ≤ a → FloerAnalysis.Grid.levelRank H a ≤ 1)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (hg : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0) :
    ∃ G, IsPageFunction K S G := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  rcases Nat.eq_zero_or_pos (_root_.Knot.genus K) with h0 | hpos
  · exact exists_isPageFunction_of_isOfType_zero hS (h0 ▸ hg)
  refine exists_isPageFunction_of_isSeifertSurface hS hg fun k F hk hgk hF τ E φ hX => ?_
  filter_upwards [hX.eventually_exists_taut_unfilled hgk hF] with ε hε P hadm hheight hsgn hf ht
  obtain ⟨Q, -, hQh, hQs, -, -, hE, hne, -⟩ := hε
  have hedge : P.edge = Q.edge := by simp only [Piece.edge, hheight, hQh]
  have hne' : P.sutures.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := hne
    exact ⟨x, hedge.ge hx, (hsgn x (hedge.ge hx)).2.2 ((hQs x hx).2.1 hx')⟩
  exact (property_of_not_hasTwoParts (C := fun R => IsGermOnto R.height R.sign) ht (hedge ▸ hE)
    hne' hf (fun R φ ε hR ht hf _ hg hp _ hε H => isGermOnto_of_productSheet ht
      (hR.isConnected_edge (hedge ▸ hE)) (hR.sutures_nonempty hne') hf hg hp hε
        fun R' h => (H R' h).2)
    (fun R φ ψ ε η hR ht hf hno hg hg' hr _ _ _ hnull hε hη H H' =>
      isGermOnto_of_pair ht (hR.isConnected_edge (hedge ▸ hE)) (hR.sutures_nonempty hne') hf hno
        hg hg' hr hnull hε hη H fun R' h => (H' R' h).2)
    (fun R _ hR he hc => isGermOnto_of_ball R hR he hc)
    (not_hasTwoParts_firstPiece hH hrank hpos hk hF hX hadm hheight hsgn)).2

/-- **Fibre surfaces from rank one.** If the hat homology modulo two of a knot has rank at most one
at each level from the genus on, every Seifert surface of least genus is a fibre surface. -/
theorem isFibreSurface_of_levelRank_le_one {H : GridConcordance.FilteredComplex}
    (hH : GridConcordance.IsHatKnotComplex K H)
    (hrank : ∀ a : ℤ, (_root_.Knot.genus K : ℤ) ≤ a → FloerAnalysis.Grid.levelRank H a ≤ 1)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : _root_.Knot.IsSeifertSurface K S)
    (hg : _root_.Surface.IsOfType S (_root_.Knot.genus K) 1 0) :
    _root_.Knot.IsFibreSurface K S := by
  obtain ⟨G, hG⟩ := exists_isPageFunction_of_levelRank_le_one hH hrank hS hg
  exact hG.isFibreSurface hg

end FarFloer.FibredDetection

end
