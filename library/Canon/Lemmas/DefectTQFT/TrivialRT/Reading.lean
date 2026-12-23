/-
The source, target and folding maps of the trivial Reshetikhin–Turaev defect data.
-/
import Canon.DefectTQFT.Gray.Category
import Canon.DefectTQFT.TrivialRT.EulerData
import Canon.DefectTQFT.TrivialRT.Multimodule
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns
import Canon.Lemmas.FurtherTheory.DefectTQFT.CircleFold

/-!
# The folding map of the trivial Reshetikhin–Turaev defect data

## Main results

* `DefectTQFT.exists_adjacencyReading_eulerRTData`: the spheres around the labels say which regions
  lie beside a surface and which surfaces meet at a line, as the labels do.
* `FurtherTheory.TrivialRT.exists_adjacencyReading_defectData`: the same without insertions.
-/

universe u

noncomputable section

namespace DefectTQFT

open StratifiedComplex RTDefect

/-- **The source, target and folding maps.**  A surface has the source and the target of its label,
and a line is folded to the cyclic list of its label, with the signs there, or to its region if the
list is empty. -/
theorem exists_adjacencyReading_eulerRTData (k : Type u) [Field k] :
    ∃ A : AdjacencyReading (eulerRTData k),
      (∀ σ : SurfaceLabel k, A.source σ = ULift.up σ.source ∧ A.target σ = ULift.up σ.target) ∧
      ∀ x : LineMultimodule k, A.fold x = if x.size = 0 then .inl (ULift.up x.bulk)
        else .inr (Cycle.ofList (List.ofFn fun i =>
          (((x.sheet i).surface : (eulerRTData k).Label 2), (x.sheet i).sign))) := by
  let A := (eulerRTData k).reading
  refine ⟨A, fun σ => ?_, fun x => ?_⟩
  · have h : Class.mk (twoPointSphere (A.source σ) (A.target σ)) =
        Class.mk (twoPointSphere (L := (eulerRTData k).Label) (ULift.up σ.source)
          (ULift.up σ.target)) :=
      (A.adjacency_surface σ).symm
    exact twoPointSphere_eq_iff.1 h
  · let wall (i : Fin x.size) : (eulerRTData k).Label 2 × ℤˣ :=
      ((x.sheet i).surface, (x.sheet i).sign)
    let region (i : ℕ) : (eulerRTData k).Label 3 :=
      ULift.up (if h : i < x.size then (x.sheet ⟨i, h⟩).after else x.bulk)
    refine (FurtherTheory.DefectFold.fold_reversedCircle A wall region x rfl
      (isDefectSphere_lineSphere k _ x).reverse).trans ?_
    by_cases hx : x.size = 0
    · rw [if_pos hx, if_pos hx]
      exact congrArg (fun r => Sum.inl (ULift.up r)) (dif_neg (by omega))
    · rw [if_neg hx, if_neg hx]

end DefectTQFT

namespace FurtherTheory.TrivialRT

open DefectTQFT DefectTQFT.StratifiedComplex

/-- **The source, target and folding maps without insertions.**  The one region lies on both sides
of every surface, and a line is folded to the cyclic list of its label, with the signs there, or to
the region if the list is empty. -/
theorem exists_adjacencyReading_defectData (k : Type u) [Field k] :
    ∃ A : AdjacencyReading (defectData k),
      (∀ σ : SurfaceAlgebra k, A.source σ = PUnit.unit ∧ A.target σ = PUnit.unit) ∧
      ∀ x : Multimodule k, A.fold x = if x.size = 0 then .inl PUnit.unit
        else .inr (Cycle.ofList (List.ofFn fun i =>
          (((x.sheet i).1 : (defectData k).Label 2), (x.sheet i).2))) := by
  refine ⟨(defectData k).reading, fun σ => ⟨rfl, rfl⟩, fun x => ?_⟩
  have h : IsDefectSphere (adjacency k) (i := 1) (lineSphere x) :=
    isDefectSphere_circleSphere (adjacency k) (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
  exact FurtherTheory.DefectFold.fold_reversedCircle (defectData k).reading x.sheet
    (fun _ => PUnit.unit) x rfl h.reverse

end FurtherTheory.TrivialRT
