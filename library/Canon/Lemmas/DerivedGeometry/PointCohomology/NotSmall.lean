import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.PointCohomology.Modules
import Canon.Lemmas.InfinityCat.ModuleVertices

/-!
# The complexes do not form a small set

There are free complexes of every rank, so that the sheaves on the point are not a small set, and
no small simplicial set is a module over them.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Volume I,
Chapter 1, Section 10.

## Main results

* `DerivedGeometry.Prestack.not_small_qcoh_point`
* `DerivedGeometry.Prestack.not_isCommutativeModule_of_small`
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The sheaves on the point are not a small set. -/
theorem not_small_qcoh_point : ¬ Small.{u} ((QCoh (point k) : SSet.{u + 1}) _⦋0⦌) := by
  intro h
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  have hy : IsStronglyInitial y :=
    (isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1
      (isStronglyInitial_groundSemifree k)
  let rank (x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌) : Cardinal.{u} :=
    Cardinal.mk (Σ a, ((tupleOf ((evaluation _ y).app _ x.1).1).obj a).basis)
  refine not_small_cardinal.{u, u} (@small_of_surjective _ _ h rank fun c => ?_)
  let T : SemifreeTuple k := ⟨groundSemifree k, FinPtd.of 1, fun _ =>
    SemifreeModule.free _ fun _ : c.out => 0⟩
  obtain ⟨x, hx⟩ := exists_underlyingEvaluation_eq _ hy
    ⟨⟨tupleVertex T, (tupleVertex_mem T rfl).1⟩, (tupleVertex_mem T rfl).2⟩
  refine ⟨x, ?_⟩
  show Cardinal.mk (Σ a, ((tupleOf ((evaluation _ y).app _ x.1).1).obj a).basis) = c
  rw [show ((evaluation _ y).app _ x.1).1 = tupleVertex T from congrArg (fun M => M.1.1) hx]
  exact (Cardinal.mk_congr (Equiv.uniqueSigma fun _ : Fin 1 => c.out)).trans c.mk_out

variable {k}

/-- No small simplicial set is a module over the complexes. -/
theorem not_isCommutativeModule_of_small {M : SSet.{u + 1}} (m : M _⦋0⦌) [Small.{u} (M _⦋0⦌)]
    (s : M ⟶ NMarked.{u + 1} Unit) (r : M ⟶ QCohTensor (point k)) :
    ¬ IsCommutativeModule (qcohProj (point k)) s r :=
  fun h => not_small_qcoh_point k (h.small_fibre m 1)

end DerivedGeometry.Prestack
