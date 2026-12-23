/-
The union of a cut family along circles is the union of the circles.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerAnalysis.Stab.Admissible

/-!
# The union of a cut family along circles is the union of the circles

## Main results

* `FloerAnalysis.BP.union_eq_circleSet`: the union of a cut family along circles is the union of the
  circles.
* `FloerAnalysis.BP.exists_crossingChart_of_union`: the crossings of two families of cuts along the
  circles of a diagram have charts.
-/

open Set Filter Topology unitInterval
open scoped Manifold ContDiff

namespace FloerAnalysis.BP

open Isotopy

variable {D D' : PointedDiagram}

/-- The union of a cut family along circles is the union of the circles. -/
theorem union_eq_circleSet {X : Type*} [TopologicalSpace X] {n : ℕ} {γ : Fin n → Circle → X}
    {F : CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (γ i)) :
    F.union = Manifold3.circleSet γ :=
  iUnion_congr hF

/-- The crossings of two families of cuts along the circles of a diagram have charts. -/
theorem exists_crossingChart_of_union {ι κ : Type*} {F : CutFamily D.Surface ι}
    {G : CutFamily D.Surface κ} (hF : F.union = Manifold3.circleSet D.lower)
    (hG : G.union = Manifold3.circleSet D.upper) :
    ∀ p ∈ F.union ∩ G.union, ∃ c, Manifold3.IsCrossingChart univ F.union G.union p c := by
  rw [hF, hG]
  exact fun p hp => D.exists_isCrossingChart hp

end FloerAnalysis.BP
