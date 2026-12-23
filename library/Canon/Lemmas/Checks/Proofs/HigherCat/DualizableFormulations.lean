import Canon.Lemmas.Checks.Proofs.HigherCat.DualizableDegrees
import Canon.Lemmas.Checks.Proofs.HigherCat.DualizableObjects
import Canon.Lemmas.Checks.Proofs.HigherCat.DualsWithAdjoints
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Two formulations of dualizable objects

Douglas, Schommer-Pries and Snyder define 1-, 2- and 3-dualizable objects of a symmetric monoidal
(∞,3)-category by a dual and chains of adjoints, and then again as the objects which lie in a
symmetric monoidal subcategory that is 1-, 2- or 3-dualizable. The two formulations agree.

## Main results

* `Checks.DualizableDegrees.isKDualizableObject_one_iff`,
  `Checks.DualizableDegrees.isKDualizableObject_two_iff`,
  `Checks.DualizableDegrees.isKDualizableObject_three_iff`: the three degrees.
* `Checks.DualizableDegrees.isKDualizableObject_iff_isFullyDualizableObject`: fully dualizable
  objects of a symmetric monoidal (∞,2)-category.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace Checks.DualizableDegrees

/-- **1-dualizable objects.** An object of a symmetric monoidal (∞,n)-category, `1 ≤ n`, lies in a
1-dualizable symmetric monoidal subcategory exactly when it has a dual in the homotopy category. -/
theorem isKDualizableObject_one_iff {m : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + m)}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 1 A x ↔
      CobordismLow.IsDualizable (isSymmetricMonoidal_truncation hA.1)
        (truncationObj (A.obj (1 : ℕ)) x) :=
  (isKDualizableObject_iff_isFullyDualizable_truncation le_rfl hA x).trans
    (CobordismLow.DualLink.isDualizable_iff_isFullyDualizable _ _).symm

/-- **2-dualizable objects.** An object of a symmetric monoidal (∞,3)-category lies in a
2-dualizable symmetric monoidal subcategory exactly when it has a dual whose coevaluation and
evaluation have adjoints without end. -/
theorem isKDualizableObject_two_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 2 A x ↔ IsTwoDualizableObject A x :=
  (isKDualizableObject_iff_isFullyDualizable_truncation (k := 2) (m := 1) one_le_two hA x).trans
    ((isFullyDualizable_iff_isFullyDualizableObject
      (isSymmetricMonoidalComplete_truncation (k := 2) (m := 1) hA) _).trans
      (isTwoDualizableObject_iff_truncation hA x).symm)

/-- **3-dualizable objects.** An object of a symmetric monoidal (∞,3)-category lies in a
3-dualizable symmetric monoidal subcategory exactly when it has a dual whose coevaluation and
evaluation have adjoints without end, the units and the counits of which have adjoints without
end. -/
theorem isKDualizableObject_three_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject 3 A x ↔ IsThreeDualizableObject A x :=
  (Checks.DualizableObjects.isKDualizableObject_iff_isFullyDualizable (by omega) hA x).trans
    (isFullyDualizable_iff_isThreeDualizableObject hA x)

/-- **Fully dualizable objects of an (∞,2)-category.** An object of a symmetric monoidal
(∞,2)-category lies in a symmetric monoidal subcategory with duals exactly when it has a dual whose
coevaluation and evaluation have adjoints without end. -/
theorem isKDualizableObject_iff_isFullyDualizableObject
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) : IsKDualizableObject 2 A x ↔ IsFullyDualizableObject A x :=
  (Checks.DualizableObjects.isKDualizableObject_iff_isFullyDualizable one_le_two hA x).trans
    (isFullyDualizable_iff_isFullyDualizableObject hA x)

/-- In a 2-dualizable symmetric monoidal (∞,3)-category every object has a dual whose coevaluation
and evaluation have adjoints without end. -/
theorem isTwoDualizableObject_of_isKDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidalComplete A) (h : IsKDualizable 2 A) (x : (A.obj (1 : ℕ)).Obj) :
    IsTwoDualizableObject A x :=
  (isKDualizableObject_two_iff hA x).1 ⟨A, 𝟙 A, x, inferInstance, hA.1, h,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 rfl⟩

/-- In a 2-dualizable symmetric monoidal (∞,2)-category every object has a dual whose coevaluation
and evaluation have adjoints without end. -/
theorem isFullyDualizableObject_of_isKDualizable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hA : IsSymmetricMonoidalComplete A) (h : IsKDualizable 2 A) (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizableObject A x :=
  (isKDualizableObject_iff_isFullyDualizableObject hA x).1 ⟨A, 𝟙 A, x, inferInstance, hA.1, h,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 rfl⟩

end Checks.DualizableDegrees
