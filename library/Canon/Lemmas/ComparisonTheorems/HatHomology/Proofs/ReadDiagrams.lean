/-
Lemmas only: the diagrams on which the homology of the knot of a link is read.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.ArcPlacedForm
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.KnotPartners
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.TorusPieces
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.LinkReference

/-!
# Diagrams of the knot of a link

The hat homology of a link in the three-sphere is read on an admissible diagram with two basepoints
of the knot that the link becomes in a connected sum of copies of `S² × S¹`.  Such a diagram is
placed along the arcs of the knot, its second basepoint filters the hat complex, and any two of them
are partners.

## Main results

* `ComparisonTheorems.HatHomology.isFiltered_and_arePartners_of_isKnotification`: two diagrams.
* `ComparisonTheorems.HatHomology.isFiltered_pointed`: the second basepoint.
* `ComparisonTheorems.HatHomology.isPlacedAlong_pointed`: the arcs of the knot.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FurtherNotions.KnotFloer FurtherNotions.LinkKnotFloer

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}

/-- **Any two admissible diagrams** of the knot of a link are filtered, and they are partners. -/
theorem isFiltered_and_arePartners_of_isKnotification {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hL : IsKnotification o K (Manifold.sphereOrientation 3) L) {D E : PointedDiagram}
    {z : D.Surface} {y : E.Surface} (hk : D.k = 1) (hD : D.IsKnotDiagramOf o (fun _ => z) K)
    (hA : D.IsAdmissible) (hk' : E.k = 1) (hE : E.IsKnotDiagramOf o (fun _ => y) K)
    (hA' : E.IsAdmissible) : BP.IsFiltered ⟨D, {z}⟩ ∧ ArePartners ⟨D, {z}⟩ ⟨E, {y}⟩ := by
  obtain ⟨P, -, -, hP, hP', -⟩ := exists_linkPointed_isTorusPiece L (Nat.le_add_left 1 m)
  obtain ⟨_, _, R, p, hR, -, href, -⟩ := exists_isReference_of_isKnotification hP hP' hL
  obtain ⟨hF, h⟩ := isFiltered_and_arePartners href hR hk hD hA
  exact ⟨hF, h.symm.trans (isFiltered_and_arePartners href hR hk' hE hA').2⟩

variable {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1) {z : D.Surface}
  (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

include hD

/-- A diagram with two basepoints is placed along the arcs of its knot. -/
theorem isPlacedAlong_pointed [CompactSpace Y] [ConnectedSpace Y] :
    IsPlacedAlong (M := ⟨Y, o.toOther⟩) K ⟨AnalyticBridge.pointed D hd, {z}⟩ := by
  let M : Canon.ClosedOrientedManifold 3 := ⟨Y, o.toOther⟩
  have : ConnectedSpace M.carrier := ‹ConnectedSpace Y›
  have h := isPlacedAlong_of_isKnotDiagramOf (M := M)
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD)
  have hz : (finite_range fun _ : Fin (AnalyticBridge.pointed D hd).k => z).toFinset = {z} :=
    Finset.coe_injective (by simp)
  rwa [hz] at h

/-- **The second basepoint** of an admissible diagram of the knot of a link filters the hat
complex. -/
theorem isFiltered_pointed {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hA : (AnalyticBridge.pointed D hd).IsAdmissible) :
    BP.IsFiltered ⟨AnalyticBridge.pointed D hd, {z}⟩ :=
  (isFiltered_and_arePartners_of_isKnotification hK rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hA rfl
    (AnalyticBridge.isKnotDiagramOf_pointed D hd hD) hA).1

end ComparisonTheorems.HatHomology

end
