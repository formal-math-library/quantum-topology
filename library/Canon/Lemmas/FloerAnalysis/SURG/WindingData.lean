/-
Data for holomorphic polygons of the two triples of a winding frame at once.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# One set of data for both winding triples

The two winding triples differ in the basepoint alone, so data of the triple at `w` in which `z`
is a marked point are data of the triple at `z`, and such data exist.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.zData`: the data of the triple at `z`.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.exists_data_mem_marked`: data with both basepoints marked.
-/

noncomputable section

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ}

/-- Data of the triple at `w` with `z` marked, as data of the triple at `z`: the same marked
points, set about the diagonal and metric. -/
def zData (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked) :
    MultiAnalyticData (F.tripleZ a b) :=
  ⟨Δ.marked, Δ.nearDiagonal, Δ.metric, Δ.exists_isNearlySymmetric, Δ.meetsEveryRegion,
    fun _ => hz, Δ.disjoint_closure⟩

variable (a b)

/-- Some data of the triple at `w` have `z` as a marked point. -/
theorem exists_data_mem_marked :
    ∃ Δ : MultiAnalyticData (F.tripleW a b), F.zPoint ∈ Δ.marked := by
  obtain ⟨Δ, hΔ⟩ := (F.tripleW a b).exists_multiAnalyticData_subset
    (finite_singleton F.zPoint) (disjoint_singleton_left.2 fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact (F.tripleZ a b).w_notMem ⟨0, one_pos⟩ i hi)
  exact ⟨Δ, hΔ rfl⟩

end FloerAnalysis.Surgery.WindingFrame
