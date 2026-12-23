/-
Being an empty polygon depends only on the values off the curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts

/-!
# Being an empty polygon depends only on the values off the curves

## Main results

* `FloerAnalysis.BP.isEmptyPolygon_congr`: Being an empty polygon depends only on the values off the
  curves.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {E : PointedDiagram}

/-- Being an empty polygon depends only on the values off the curves. -/
theorem isEmptyPolygon_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {a b : Fin d → Set S} {n : ℕ} {x y : SymmetricProductSpace S d} {f g : S → ℤ}
    (h : EqOn f g (offCurves a b)) (hf : IsPolygonDomain a b n x y f) :
    IsPolygonDomain a b n x y g := by
  obtain ⟨⟨φ, hφ⟩, h01, hd, hc, hno, hpts⟩ := hf
  have hset : {p ∈ offCurves a b | f p = 1} = {p ∈ offCurves a b | g p = 1} :=
    Set.ext fun p => and_congr_right fun hp => by rw [h hp]
  have hm : ∀ p, pointMeasureAt a b f p = pointMeasureAt a b g p := by
    intro p
    unfold pointMeasureAt
    split_ifs with hp
    · refine congrArg (· / 4) (Finset.sum_congr rfl fun j _ => congrArg Int.cast (h ?_))
      have := (Classical.choose_spec hp).cornerSet_subset j
        (mem_image_of_mem _ (CornerChart.middle_mem_sector j))
      exact this.2
    · rfl
  refine ⟨⟨φ, fun p hp k => h hp ▸ hφ p hp k⟩, fun p hp => h hp ▸ h01 p hp, hset ▸ hd, ?_,
    fun p hp => hm p ▸ hno p hp, fun p hp => hset ▸ hpts p hp⟩
  simp only [← hm]
  exact hc

end FloerAnalysis.BP
