import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Points
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Restriction to the trivial torsors, for models of the family of modules

When semifree algebras model animated algebras, the family of modules has a model over animated
algebras. If every model has descent along the descent cones, restriction of quasi-coherent
sheaves on a classifying stack to the trivial torsors is a symmetric monoidal equivalence.

## Main results

* `DerivedGeometry.exists_restrict_torsorPoints_of_descent`: restriction, given descent.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- On a classifying stack, quasi-coherent sheaves are the coCartesian sections of the family of
modules over the resolutions of the trivial torsors, as soon as semifree algebras model animated
algebras and models of that family descend along the descent cones. -/
theorem exists_restrict_torsorPoints_of_descent
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (j : moduleFamily k ⟶ X), IsCoCartesianFibration q → InfinityCat.IsEquivalence j →
        j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1} →
        ∀ c : DescentCone k, InfinityCat.IsEquivalence
          (coCartesianSectionsRestrict q (c.cone.hom ▷ NFin.{u + 1} ≫ 𝟙 _) c.inclusion.left))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) :
    ∃ (s : nerve (TrivialTorsors k H) ⟶ (Prestack.dgPoints Z : SSet.{u + 1}))
      (hs : s ≫ Prestack.dgPoints.algebra Z = TrivialTorsors.resolutionsMap k H),
      AreNaturallyEquivalent (η.left : nerve (TrivialTorsors k H) ⟶ Z.points)
          (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _) ∧
        let R : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶
            (coCartesianSections (moduleFamilyProj k)
              (TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
          coCartesianSectionsRestrictTo (moduleFamilyProj k) s
            ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ NFin.{u + 1}) hs))
        InfinityCat.IsEquivalence R ∧
          IsSymMonFunctor (Prestack.qcohProj Z)
            (coCartesianSectionsProj (moduleFamilyProj k)
              (TrivialTorsors.resolutionsMap k H ▷ NFin.{u + 1})) R := by
  obtain ⟨X, q, j, hq, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  exact exists_restrict_torsorPoints hT (isCoCartesianFamily_moduleFamilyProj k).1 hq.1 hj hw
    (hdesc X q j hq.1 hj hw) hη

end DerivedGeometry

end
