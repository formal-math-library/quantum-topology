import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.Quasicategory
import Canon.Lemmas.InfinityCat.CoherentNerveYoneda
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.StableTensorProduct

/-!
# The ∞-category of small idempotent complete stable ∞-categories

The simplicial set `SSet.catPerf` consists of the simplices of the ∞-category of small ∞-categories
whose edges are exact functors between idempotent complete stable ∞-categories.  These edges are
closed under composition, so it is an ∞-category, and as a part of a coherent nerve it has a Yoneda
embedding.

## Main results

* `ComplementaryLemmas.quasicategory_catPerf`
* `ComplementaryLemmas.nonempty_yonedaEmbedding_catPerf`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat FurtherTheorems.PerfectStacks

namespace ComplementaryLemmas

/-- The edges of `catPerf`: the exact functors between its objects. -/
def catPerfEdges : Set (quasicategoryOfQuasicategories.{u} _⦋1⦌) :=
  {s | (IsStableCategory (s.obj ⟨⟨0⟩⟩).obj ∧ IsIdempotentComplete (s.obj ⟨⟨0⟩⟩).obj) ∧
    (IsStableCategory (s.obj ⟨⟨1⟩⟩).obj ∧ IsIdempotentComplete (s.obj ⟨⟨1⟩⟩).obj) ∧
    IsExactFunctor (quasicategoryOfQuasicategories.edgeFunctor s)}

/-- `catPerf` consists of the simplices all of whose edges are exact functors between small
idempotent complete stable ∞-categories. -/
theorem catPerf_eq_edgeSubcomplex :
    catPerf.{u} = edgeSubcomplex quasicategoryOfQuasicategories catPerfEdges := by
  ext ⟨n⟩ σ
  refine ⟨fun h e => ⟨?_, ?_, h.2 e⟩, fun h => ⟨fun i => ?_, fun e => (h e).2.2⟩⟩
  · exact h.1 (SimplexCategory.δ 1 ≫ e)
  · exact h.1 (SimplexCategory.δ 0 ≫ e)
  · exact (h (SimplexCategory.σ 0 ≫ i)).1

/-- `catPerf` is an ∞-category. -/
theorem quasicategory_catPerf : Quasicategory (catPerf.{u} : SSet.{u + 1}) := by
  have := FoundationalLemmas.quasicategory_quasicategoryOfQuasicategories.{u}
  rw [catPerf_eq_edgeSubcomplex]
  exact quasicategory_edgeSubcomplex _ fun t h₂ h₀ => ⟨h₂.1, h₀.2.1,
    (isExactFunctor_iff_isRightExact h₂.1.1 h₀.2.1.1).2
      (FoundationalLemmas.isRightExact_of_triangle t
      ((isExactFunctor_iff_isRightExact h₂.1.1 h₂.2.1.1).1 h₂.2.2)
      ((isExactFunctor_iff_isRightExact h₀.1.1 h₀.2.1.1).1 h₀.2.2))⟩

/-- `catPerf` has a Yoneda embedding. -/
theorem nonempty_yonedaEmbedding_catPerf :
    Nonempty (YonedaEmbedding.{u} (catPerf.{u} : SSet.{u + 1})) := by
  have hι : Mono catPerf.{u}.ι := inferInstance
  obtain ⟨j, hj⟩ := @CoherentNerve.exists_isYonedaEmbedding_of_mono _ QCat.KanCore.{u} _ _
    quasicategory_catPerf catPerf.ι hι
  exact ⟨⟨quasicategory_catPerf, j, hj.2⟩⟩

end ComplementaryLemmas
