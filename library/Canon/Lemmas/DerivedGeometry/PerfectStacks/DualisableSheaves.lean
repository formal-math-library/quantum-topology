import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DGModule.DualisablePerfect
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.Operators.Functor

/-!
# Dualisable quasi-coherent sheaves are perfect

Evaluation at a dg point is symmetric monoidal, so the value of a dualisable sheaf is a
dualisable module, and dualisable modules are perfect (Ben-Zvi–Francis–Nadler, §3.1).

## Main results

* `DerivedGeometry.SemifreeModule.IsRetractOfFinite.isPerfect`
* `DerivedGeometry.Prestack.isPerfectObject_of_isDualisable`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A semifree module that is a retract of a finite one is perfect. -/
theorem SemifreeModule.IsRetractOfFinite.isPerfect {A : DGAlgCat.{u} k} {M : SemifreeModule A}
    (h : M.IsRetractOfFinite) : M.toDGModule.IsPerfect :=
  ⟨M, ⟨_, (DGModule.homCycleOfHom (𝟙 M.toDGModule)).2,
    fun _ => ⟨fun y hy => ⟨y, hy, rfl⟩, fun _ _ hx => hx⟩⟩, h⟩

namespace Prestack

variable [Algebra ℚ k]

/-- A dualisable quasi-coherent sheaf is perfect. -/
theorem isPerfectObject_of_isDualisable (Y : Prestack k)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsDualisable (qcohProj Y) x) :
    IsPerfectObject Y x := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  intro y
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod v),
      IsSymMonFunctor (qcohProj Y) (modProj v) F →
        ∀ a, ((tupleOf ((F ≫ (Mod v).ι).app _ x.1)).obj a).toDGModule.IsPerfect from
    key _ _ (isSymMonFunctor_evaluation hq Y y)
  intro v F hF
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨(QCohTensor Y : SSet.{u + 1}), qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  have hd := isDualisable_map (C := C) (D := modTensorCategory R) hF h
  obtain ⟨M, hM⟩ := exists_eq_moduleObject (R := R) ((InfinityCat.underlyingMap F hF.1).app _ x)
  rw [hM] at hd
  have hp := (isRetractOfFinite_of_isDualisable M hd).isPerfect
  rw [show (F ≫ (Mod (algebraVertex R)).ι).app _ x.1 =
    (moduleCategoryIncl R).app _ (moduleObject R M) from congrArg
      ((moduleCategoryIncl R).app _) hM]
  intro a
  exact hp

end Prestack

end DerivedGeometry
