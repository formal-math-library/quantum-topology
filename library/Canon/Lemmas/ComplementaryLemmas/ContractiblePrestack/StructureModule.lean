import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.DerivedGeometry.OperatorFibreEdges
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.Lemmas.InfinityCat.UnitVertexUnique

/-!
# The functions on a smooth scheme are the unit D-module

Let the D-modules on a prestack be the derived infinity-category of the left D-modules on a smooth
scheme.  Then the structure sheaf of the scheme with its action, in degree zero, is the unit.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.exists_complex_iso_unit`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} [Smooth X.obj.hom] {Y : DerivedGeometry.Prestack k}
  {Λ : dModuleFibre X ⟶ DModTensor Y} {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod Y}

/-- **The structure sheaf in degree zero is the unit D-module.** -/
theorem exists_complex_iso_unit (hP : ∀ X, P X → Smooth X.hom) (h : IsDModuleLocalization Λ L) :
    ∃ K : CochainComplex (DModule X.obj) ℤ,
      Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K ≅
          (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (structureModule X.obj)) ∧
        Nonempty (hoObj (structureSheaf (deRham Y)) ≅
          hoObj (L.app _ (ComposableArrows.mk₀ K))) := by
  let K := structureKFlat X.obj
  refine ⟨(ofKFlat X.obj).obj K, ⟨Iso.refl _⟩, ?_⟩
  let a : (nerve (isKFlatDModuleComplex X.obj).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ K
  let e₀ : dModuleFibre X _⦋1⦌ :=
    ⟨ComposableArrows.mk₁ (DModuleTuple.unitMap X), unitMap_mem_operatorFibre X⟩
  have h₁ : IsUnitVertex ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P))
      ((singlesOver X).app _ a) := by
    refine ⟨e₀, ?_, isCoCartesianEdge_operatorFibre
      (DModuleTuple.isStronglyCocartesian_unitMap hP X) rfl, ?_⟩
    · refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact funext fun i => Fin.elim0 i
    · exact Subtype.ext (ComposableArrows.ext₀ rfl)
  have h₂ := IsUnitVertex.of_areNaturallyEquivalentOver h.areNaturallyEquivalent (a := a)
    (h₁.map h.isSymMonFunctor)
  have := quasicategory_dgAlgebra k
  refine IsUnitVertex.nonempty_iso (isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) _) (isUnitVertex_structureSheaf (deRham Y)) ?_
  refine (congrArg (IsUnitVertex _) ?_).mp h₂
  exact congrArg (fun y => (L.app _ y).1) (ComposableArrows.ext₀ rfl :
    (nerveMap (ofKFlat X.obj)).app (op ⦋0⦌) a = ComposableArrows.mk₀ ((ofKFlat X.obj).obj K))

end ComplementaryLemmas.ContractiblePrestack

end
