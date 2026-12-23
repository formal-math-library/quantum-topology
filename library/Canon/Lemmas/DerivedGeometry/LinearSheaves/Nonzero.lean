import Canon.Lemmas.DerivedGeometry.LinearSheaves.Module
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.Empty
import Canon.Lemmas.FurtherNotions.ModuleUnit.ZeroModule

/-!
# The infinity-category of complexes is not a point

The complex `k` has homology in degree zero and its shift has none.

## Main results

* `DerivedGeometry.LinearSheaves.not_isEquivalence_toPoint_vect`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat FurtherNotions

namespace DerivedGeometry.LinearSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Nontrivial k]

/-- The sheaves on the point over a nonzero ring do not form a point. -/
theorem not_isEquivalence_toPoint_qcoh_point : ¬ IsEquivalence
    (ZeroCategory.isTerminalPoint.from (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) := by
  intro h
  have := h.1
  let y : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_of_isEquivalence_toPoint h
    (SSet.const (Prestack.freeSheaf (Prestack.point k) 1))
      (𝟙 _)).exists_edge (Prestack.freeSheaf (Prestack.point k) 0)
  refine Prestack.not_homologyVanishes_freeSheaf (Prestack.point k) 0 y (fun e he h => ?_)
    (homologyVanishes_of_invertibleEdge (Prestack.point k) e he y ?_)
  · obtain rfl := eq_zero_of_mem_groundDeg k one_ne_zero he
    exact zero_ne_one (α := k) ((map_zero _).symm.trans h)
  · rw [SSet.const_app_vertex]
    exact Prestack.homologyVanishes_freeSheaf_of_lt (Prestack.point k) 1 y Int.zero_lt_one

/-- **Complexes over a nonzero ring do not form a point.** -/
theorem not_isEquivalence_toPoint_vect : ¬ IsEquivalence
    (ZeroCategory.isTerminalPoint.from (underlying (vectProj k) : SSet.{u + 1})) := by
  intro h
  have := h.1
  have := (isSymmetricMonoidal_modProj (groundSemifree k)).isCoCartesianFibration.1
  have := quasicategory_fibre (vectProj k) (NFin.pt.{u + 1} 1)
  refine not_isEquivalence_toPoint_qcoh_point (k := k) ((congrArg IsEquivalence
    (ZeroCategory.isTerminalPoint.hom_ext _ _)).mp ((@isEquivalence_of_rlp _ _ this _
      (rlp_fibreMap rlp_evaluation_point isSymMonFunctor_evaluation_point.1
        (NFin.pt.{u + 1} 1))).comp h))

end DerivedGeometry.LinearSheaves
