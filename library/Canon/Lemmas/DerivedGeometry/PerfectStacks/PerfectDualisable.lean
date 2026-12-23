import Canon.DerivedGeometry.PerfectStack
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.InfinityCat.FamilyTensor.GlobalSections

/-!
# Perfect quasi-coherent sheaves are dualisable

The quasi-coherent sheaves on a prestack are the coCartesian sections of the family of modules
over its dg points, so a sheaf with dualisable values is dualisable.  Retracts of finite semifree
modules being dualisable, perfect sheaves are dualisable (Ben-Zvi–Francis–Nadler, §3.1).

## Main results

* `DerivedGeometry.Prestack.isDualisable_of_isPerfectObject`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A module over any vertex with perfect components is dualisable, if retracts of finite
semifree modules are. -/
theorem isDualisable_of_forall_isPerfect
    (hR : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
      M.IsRetractOfFinite → IsDualisable (modProj (algebraVertex R)) (moduleObject R M))
    {v : (DGAlgebra k) _⦋0⦌} (w : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ a, ((tupleOf ((Mod v).ι.app _ w.1)).obj a).toDGModule.IsPerfect) :
    IsDualisable (modProj v) w := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := R) w
  exact hR R M ((SemifreeModule.isPerfect_iff_isRetractOfFinite M).1 (h (0 : Fin 1)))

namespace Prestack

/-- **Perfect quasi-coherent sheaves on a prestack are dualisable**, if retracts of finite
semifree modules are. -/
theorem isDualisable_of_isPerfectObject (Y : Prestack k)
    (hR : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (M : SemifreeModule R.1.obj),
      M.IsRetractOfFinite → IsDualisable (modProj (algebraVertex R)) (moduleObject R M))
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (h : IsPerfectObject Y x) :
    IsDualisable (qcohProj Y) x := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := quasicategory_dgPoints Y
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  refine familyOver.isDualisable_of_forall_value (isCoCartesianFamily_moduleFamilyProj k)
    (D := fun y => ⟨_, modProj ((dgPoints.algebra Y).app _ y),
      hv _⟩)
    (t := fun y => (Mod ((dgPoints.algebra Y).app _ y)).ι) (fun y => isPullback_mod _) x
    fun y w hw => isDualisable_of_forall_isPerfect hR w fun a => ?_
  revert a
  rw [hw]
  exact h y

end Prestack

end DerivedGeometry
