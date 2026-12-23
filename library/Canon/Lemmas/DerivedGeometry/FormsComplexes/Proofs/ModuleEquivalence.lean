import Canon.Lemmas.DerivedGeometry.DG.Proofs.UnitPairs
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Proofs.Comparison
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Proofs.GroundComparison
import Canon.Lemmas.DerivedGeometry.FormsComplexes.UnitEdge
import Canon.Lemmas.DerivedGeometry.Proofs.GeneratedModules

/-!
# Modules over semifree algebras as modules over simplicial algebras

Over a ring that contains the rational numbers, the modules over semifree algebras and the modules
over their simplicial algebras of cycles are equivalent, over the category of semifree algebras.

## Main results

* `DerivedGeometry.SemifreePair.exists_isEquivalenceOver`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open InfinityCat.FamilySheaves (isPullback_oneProj isCoCartesianFibration_oneProj)

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

/-- The simplicial modules of forms with values in algebras are coCartesian. -/
theorem isCoCartesianEdge_toSimplicialModules_unitPairMap [Algebra ℚ k]
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (f : R.1 ⟶ S.1) :
    IsCoCartesianEdge (modulesProj k)
      ((toSimplicialModules k).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitPairMap f))) :=
  IsCoCartesianEdge.of_isPullback isPullback_oneProj
    (cast (congrArg (fun x => IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (SimplicialModuleTuple.proj k)
        (SimplicialModuleTuple.quasiIsoEdges k)).app (op ⦋1⦌) x))
          (nerveMap_app_mk₁ (F := toSimplicial k) (unitPairMap f)).symm)
            (isCoCartesianEdge_toSimplicial_unitPairMap f))

/-- **Modules over semifree algebras are modules over their simplicial algebras of cycles.** -/
theorem exists_isEquivalenceOver [Algebra ℚ k] {E F : SSet.{u + 1}} {π : E ⟶ _}
    {q : E ⟶ nerve (SemifreeAlgebraMaps k)} {ρ : F ⟶ _} {r : F ⟶ nerve (SemifreeAlgebraMaps k)}
    (sq : IsPullback π q (moduleOneProj k)
      (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj))
    (sq' : IsPullback ρ r (modulesProj k) (nerveMap (cyclesFunctor k))) :
    ∃ J : E ⟶ F, IsEquivalenceOver q r J := by
  obtain ⟨L, hπ, hq⟩ := sq.exists_lift (toSingle k) (nerveMap (toAlgebra k)) toSingle_moduleOneProj
  obtain ⟨T, hρ, hr⟩ := sq'.exists_lift (toSimplicialModules k) (nerveMap (toAlgebra k))
    (toSimplicialModules_proj k)
  obtain ⟨J, hJ, hJT, hJc⟩ := exists_comparison sq sq' hπ hq hρ hr
  have hs := isEquivalence_fibreMap_ground sq sq' hπ hq hρ hr hJ hJT
  refine ⟨J, isEquivalenceOver_of_unitSection k sq sq' hJ hs hJc fun t => ?_⟩
  obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective t
  let φ : (show SemifreeAlgebraMaps k from groundSemifree k) ⟶ S :=
    InducedCategory.homMk (fromGround S.1)
  have hr' : IsCoCartesianFibration r := (isCoCartesianFibration_oneProj
    (isCoCartesianFamily_simplicialModuleFamilyProj k).1).of_isPullback sq'
  let x := ComposableArrows.mk₁ (unitPairMap φ.hom)
  refine ⟨nerve.edgeMk φ, L.app (op ⦋1⦌) x, ?_, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq (op ⦋1⦌)) x).trans
      (nerveMap_app_mk₁ (F := toAlgebra k) (unitPairMap φ.hom))
  · refine (congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app hπ (op ⦋1⦌)) x)).trans (Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app (algebraConstantForms_unitSection (k := k))
          (op ⦋1⦌)) (ComposableArrows.mk₁ φ)).symm)
    exact congrArg ((nerveMap (toTuples k) ≫ SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (nerveMap_app_mk₁ (F := unitPairs k) φ).symm
  · refine (hJT.isCoCartesianEdge_app_iff hr' x).2 (IsCoCartesianEdge.of_isPullback sq' ?_)
    exact cast (congrArg (IsCoCartesianEdge (modulesProj k))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hρ (op ⦋1⦌)) x).symm)
        (isCoCartesianEdge_toSimplicialModules_unitPairMap φ.hom)

end DerivedGeometry.SemifreePair
