/-
Defect data of dimension three have only one reading.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleWordUnique
import Canon.Lemmas.FurtherTheory.GrayReadingRealise

/-!
# Uniqueness of readings

The sphere around a surface tells its source from its target, and the circle around a line tells the
cyclic word of the signed surfaces on it. So source, target and folding maps can be read off in one
way only.

## Main results

* `DefectTQFT.exists_forall_adjacencyReading_eq`
-/

universe u

namespace DefectTQFT

/-- Every defect data of dimension three have exactly one reading. -/
theorem exists_forall_adjacencyReading_eq (D : DefectData.{u} 3) :
    ∃ A : AdjacencyReading D, ∀ B : AdjacencyReading D, B = A := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  refine ⟨A, fun B => ?_⟩
  have h := fun x => FurtherTheory.GrayRealise.twoPointSphere_inj
    ((B.adjacency_surface x).symm.trans (A.adjacency_surface x))
  have hs : B.source = A.source := funext fun x => (h x).1
  have ht : B.target = A.target := funext fun x => (h x).2
  have hf : B.fold = A.fold := funext (B.fold_eq A)
  cases A
  cases B
  cases hs
  cases ht
  cases hf
  rfl

end DefectTQFT
