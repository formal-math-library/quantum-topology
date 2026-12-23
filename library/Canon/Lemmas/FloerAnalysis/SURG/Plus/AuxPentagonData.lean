/-
The data of the five families serve the two quadruples of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPentagon

/-!
# Common data of the two quadruples

Marked points, an open set and a metric for the five families are data both for the quadruple
without the auxiliary family and for the one without the lower circles.  So one generic choice of
paths serves the associativity laws of both.

## Main definitions

* `FloerAnalysis.Surgery.TriangleFrame.IsAuxSmall.quadrupleData`: data of the quadruple.
* `FloerAnalysis.Surgery.TriangleFrame.IsAuxSmall.auxQuadrupleData`: data of the auxiliary one.

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_mem_marked_of_subset`: regions of fewer circles hold
  marked points.
-/

open Set Function Manifold Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- Every region off a closed set of some of the circles holds a marked point. -/
theorem MultiAnalyticData.exists_mem_marked_of_subset {n : ℕ} {D : MultiDiagram n}
    (Δ : MultiAnalyticData D) {A : Set D.Surface} (hA : IsClosed A)
    (hsub : A ⊆ ⋃ i, ⋃ c, range (D.curve i c)) {p : D.Surface} (hp : p ∉ A) :
    ∃ z ∈ Δ.marked, z ∈ connectedComponentIn Aᶜ p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨q, hqA, hqC⟩ := D.dense_compl_curves.inter_open_nonempty _
    hA.isOpen_compl.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hqC
  refine ⟨m, hm, ?_⟩
  rw [connectedComponentIn_eq hqA]
  exact connectedComponentIn_mono q (compl_subset_compl.2 hsub) hmq

namespace Surgery.TriangleFrame.IsAuxSmall

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1} (h : F.IsAuxSmall Q K circ lo hi ch q hε hε')
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

/-- The data of the five families as data of the quadruple of the surgery triangle. -/
def quadrupleData (P : MultiAnalyticData (auxPentagon h hS hc)) :
    MultiAnalyticData (F.quadruple h.isSmall hS hc) where
  marked := P.marked
  nearDiagonal := P.nearDiagonal
  metric := P.metric
  exists_isNearlySymmetric := P.exists_isNearlySymmetric.imp fun _ hJ i j => by
    fin_cases i <;> fin_cases j
    exacts [hJ 0 0, hJ 0 2, hJ 0 3, hJ 0 4, hJ 2 0, hJ 2 2, hJ 2 3, hJ 2 4, hJ 3 0, hJ 3 2,
      hJ 3 3, hJ 3 4, hJ 4 0, hJ 4 2, hJ 4 3, hJ 4 4]
  meetsEveryRegion _ hp := P.exists_mem_marked_of_subset
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
      (isCompact_range
        ((F.quadruple h.isSmall hS hc).curve_isSmoothEmbedding i c).contMDiff.continuous).isClosed)
    (iUnion_subset fun i => by
      fin_cases i
      exacts [subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 0,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 2,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 3,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 4]) hp
  w_mem := P.w_mem
  disjoint_closure i := by
    fin_cases i
    exacts [P.disjoint_closure 0, P.disjoint_closure 2, P.disjoint_closure 3, P.disjoint_closure 4]

/-- The data of the five families as data of the auxiliary quadruple. -/
def auxQuadrupleData (hε8 : ε < 1 / 8) (P : MultiAnalyticData (auxPentagon h hS hc)) :
    MultiAnalyticData (F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS hc) where
  marked := P.marked
  nearDiagonal := P.nearDiagonal
  metric := P.metric
  exists_isNearlySymmetric := P.exists_isNearlySymmetric.imp fun _ hJ i j => by
    fin_cases i <;> fin_cases j
    exacts [hJ 1 1, hJ 1 2, hJ 1 3, hJ 1 4, hJ 2 1, hJ 2 2, hJ 2 3, hJ 2 4, hJ 3 1, hJ 3 2,
      hJ 3 3, hJ 3 4, hJ 4 1, hJ 4 2, hJ 4 3, hJ 4 4]
  meetsEveryRegion _ hp := P.exists_mem_marked_of_subset
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
      (isCompact_range
        ((F.auxQuadruple hε hε' hε8 h.isSmall.le_radius hS
          hc).curve_isSmoothEmbedding i c).contMDiff.continuous).isClosed)
    (iUnion_subset fun i => by
      fin_cases i
      exacts [subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 1,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 2,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 3,
        subset_iUnion (fun i => ⋃ c, range (F.pentagonFamilies hε hε' i c)) 4]) hp
  w_mem := P.w_mem
  disjoint_closure i := by
    fin_cases i
    exacts [P.disjoint_closure 1, P.disjoint_closure 2, P.disjoint_closure 3, P.disjoint_closure 4]

end Surgery.TriangleFrame.IsAuxSmall

end FloerAnalysis
