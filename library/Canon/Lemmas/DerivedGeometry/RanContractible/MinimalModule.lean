import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.RanContractible.BaseChangeSection
import Canon.Lemmas.DerivedGeometry.VectRigid.HomologyBasis
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp

/-!
# Replacing complexes over a field by complexes with zero differential

Over a field every module over the ground algebra receives an invertible edge from a free module
with zero differential, and so from the value at the ground algebra of the section of base changes
of such a module.

## Main results

* `DerivedGeometry.RanContractible.exists_invertibleEdge_moduleObject`
* `DerivedGeometry.RanContractible.exists_invertibleEdge_baseChangeSection`
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u}

section

variable [CommRing k] (V : SemifreeModule (groundAlgebra k).obj)

/-- The section of base changes at an algebra is the base change to that algebra. -/
theorem baseChangeSection_app_algebraVertex (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    (baseChangeSection V).app _ (algebraVertex R) =
      (moduleCategoryIncl R).app _ (moduleObject R (coefficients V R.1)) := by
  refine (CoherentNerve.ofOrderFunctor_comp_enriched (J := ULift.{u} (Fin 1)) (baseChangeFunctor V)
    (CoherentNerve.down.{u} _ ⋙ nerveEquiv.symm (R : (semifreeAlgebras k).Obj))).trans ?_
  exact congrArg (fun z : ComposableArrows (moduleTuples k).Obj 0 =>
    CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 0 ⋙ z))
    (ComposableArrows.ext₀ (F := (nerveEquiv (C := (semifreeAlgebras k).Obj)).symm R ⋙
      CoherentNerve.underlying (baseChangeFunctor V))
      (G := ComposableArrows.mk₀ (coefficientTuple V R)) rfl)

/-- Base change to the ground algebra does nothing to a free module. -/
theorem coefficients_free_ground {ι : Type u} (d : ι → ℤ) :
    coefficients (SemifreeModule.free (groundAlgebra k).obj d) (groundAlgebra k) =
      SemifreeModule.free (groundAlgebra k).obj d := by
  unfold coefficients SemifreeModule.baseChange SemifreeModule.free
  congr
  exact funext fun _ => Finsupp.mapRange_zero

end

variable [Field k] [Algebra ℚ k]

/-- **Every module over the ground algebra of a field receives an invertible edge from one with
zero differential.** -/
theorem exists_invertibleEdge_moduleObject (x : (moduleCategory (groundSemifree k)) _⦋0⦌) :
    ∃ (ι : Type u) (d : ι → ℤ)
      (e : SSet.Edge (moduleObject (groundSemifree k) (SemifreeModule.free (groundAlgebra k).obj d))
        x), InfinityCat.IsInvertibleEdge e := by
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨ι, d, f, hf, -⟩ := exists_free_quasiIso M.toDGModule
  have := quasicategory_moduleCategory (groundSemifree k)
  exact ⟨ι, d, _, (InfinityCat.isInvertibleEdge_iff_isIso_class _).2
    (SemifreePair.isIso_homMk_chainMapEdge_ofHom (R := groundSemifree k) hf)⟩

/-- **Every module over the ground algebra of a field receives an invertible edge from the value
of the section of base changes of a module with zero differential.** -/
theorem exists_invertibleEdge_baseChangeSection
    (x : (moduleCategory (groundSemifree k)) _⦋0⦌) :
    ∃ V : SemifreeModule (groundAlgebra k).obj, (∀ i, V.differential i = 0) ∧
      ∃ v : (moduleCategory (groundSemifree k)) _⦋0⦌,
        (moduleCategoryIncl (groundSemifree k)).app _ v =
          (baseChangeSection V).app _ (algebraVertex (groundSemifree k)) ∧
        ∃ e : SSet.Edge v x, InfinityCat.IsInvertibleEdge e := by
  obtain ⟨ι, d, e, he⟩ := exists_invertibleEdge_moduleObject x
  refine ⟨SemifreeModule.free (groundAlgebra k).obj d, fun _ => rfl, _, ?_, e, he⟩
  rw [baseChangeSection_app_algebraVertex, coefficients_free_ground]

end DerivedGeometry.RanContractible

end
