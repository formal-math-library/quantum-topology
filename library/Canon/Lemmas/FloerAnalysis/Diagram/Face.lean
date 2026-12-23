/-
The faces of a multi-diagram.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# Faces of multi-diagrams

Some of the families of a multi-diagram, in any order, form a multi-diagram on the same surface
with the same basepoints.  Data for polygons of the multi-diagram are data of the face.

## Main definitions

* `FloerAnalysis.MultiDiagram.face`: the diagram of the chosen families.
* `FloerAnalysis.MultiAnalyticData.face`: the data of a face.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.MultiDiagram

variable {n m : ℕ}

/-- The *face* of the families that an injective map chooses. -/
abbrev face (D : MultiDiagram n) (e : Fin m → Fin n) (he : Injective e) (hm : 2 ≤ m) :
    MultiDiagram m where
  two_le := hm
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve i := D.curve (e i)
  w := D.w
  curve_isSmoothEmbedding i := D.curve_isSmoothEmbedding (e i)
  curve_disjoint i := D.curve_disjoint (e i)
  transverse i j h := D.transverse (e i) (e j) (he.ne h)
  no_triple_point i j l hij hjl hil :=
    D.no_triple_point (e i) (e j) (e l) (he.ne hij) (he.ne hjl) (he.ne hil)
  w_injective := D.w_injective
  w_notMem c i := D.w_notMem c (e i)
  component i := D.component (e i)

end FloerAnalysis.MultiDiagram

namespace FloerAnalysis.MultiAnalyticData

variable {n m : ℕ} {D : MultiDiagram n}

/-- The data of a multi-diagram are data of each face. -/
@[simps!] def face (Δ : MultiAnalyticData D) (e : Fin m → Fin n) (he : Injective e) (hm : 2 ≤ m) :
    MultiAnalyticData (D.face e he hm) where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ hJ i j => hJ (e i) (e j)
  meetsEveryRegion p hp := by
    have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
    have hAC : (⋃ i, ⋃ c, range (D.curve (e i) c)) ⊆ ⋃ l, ⋃ c, range (D.curve l c) :=
      iUnion_subset fun i => subset_iUnion (fun l => ⋃ c, range (D.curve l c)) (e i)
    have hAcl : IsClosed (⋃ i, ⋃ c, range (D.curve (e i) c)) :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
        (isCompact_range ((D.isCurveFamily_curve (e i)).continuous c)).isClosed
    obtain ⟨q, hqA, hqC⟩ := D.dense_compl_curves.inter_open_nonempty _
      hAcl.isOpen_compl.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
    obtain ⟨z, hz, hzq⟩ := Δ.meetsEveryRegion q hqC
    refine ⟨z, hz, ?_⟩
    rw [connectedComponentIn_eq hqA]
    exact connectedComponentIn_mono q (compl_subset_compl.2 hAC) hzq
  w_mem := Δ.w_mem
  disjoint_closure i := Δ.disjoint_closure (e i)

end FloerAnalysis.MultiAnalyticData
