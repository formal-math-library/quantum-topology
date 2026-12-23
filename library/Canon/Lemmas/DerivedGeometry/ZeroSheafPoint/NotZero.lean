import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.ZeroSheafPoint
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence

/-!
# The structure sheaf of the point is not zero

Over a nontrivial ring the unit complex has more than one endomorphism, so it is not a zero object
of the complexes, which are the sheaves on the point.

## Main results

* `DerivedGeometry.Prestack.ZeroOnPoint.not_subsingleton_end_structureSheaf`
* `DerivedGeometry.Prestack.ZeroOnPoint.not_isZeroVertex_structureSheaf`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack.ZeroOnPoint

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [CommRing k] [Algebra ℚ k] in
/-- An equivalence keeps objects with one endomorphism. -/
theorem subsingleton_end_app {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F) {x : X _⦋0⦌}
    [Subsingleton (hoObj x ⟶ hoObj x)] :
    Subsingleton (hoObj (F.app _ x) ⟶ hoObj (F.app _ x)) :=
  have := isEquivalence_hoFunctor_map hF
  ((Functor.FullyFaithful.ofFullyFaithful (hoFunctor.map F).toFunctor).homEquiv
    (X := hoObj x) (Y := hoObj x)).symm.subsingleton

/-- **The structure sheaf of the point has more than one endomorphism** over a nontrivial ring. -/
theorem not_subsingleton_end_structureSheaf [Nontrivial k] :
    ¬ Subsingleton (hoObj (structureSheaf (point k)) ⟶ hoObj (structureSheaf (point k))) := by
  intro h
  have := quasicategory_dgAlgebra k
  let R := groundSemifree k
  let y := groundDGPointOfPoint k
  have hE : IsEquivalence (underlyingEvaluation _ y) :=
    isEquivalence_underlyingEvaluation_of_isStronglyInitial _
      ((isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1
        (isStronglyInitial_groundSemifree k))
  let C : SymmetricMonoidalInfinityCategory :=
    ⟨Mod (algebraVertex R), modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have := hE.1
  have := hE.2.1
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := hE.2.1
  let m : (underlying C.proj : SSet.{u + 1}) _⦋0⦌ :=
    (underlyingEvaluation _ y).app (op ⦋0⦌) (structureSheaf (point k))
  have : Subsingleton (hoObj m ⟶ hoObj m) := subsingleton_end_app hE
  have hm : InfinityCat.IsTensorOf C.proj ![] m.1 :=
    (congrArg (fun x => InfinityCat.IsTensorOf C.proj x _) (funext fun j => j.elim0)).mp
      ((isTensorOf_empty_of_isUnitVertex (isUnitVertex_structureSheaf (point k))).map
        (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ y))
  exact not_subsingleton_end_ground (subsingleton_end_of_units (C := C) (x := m) hm
    (o := moduleObject R (SemifreeModule.unit R.1.obj))
    (isTensorOf_empty_of_isUnitVertex (isUnitVertex_unitObject R)))

/-- **The structure sheaf of the point is not zero** over a nontrivial ring. -/
theorem not_isZeroVertex_structureSheaf [Nontrivial k] :
    ¬ IsZeroVertex (QCoh (point k) : SSet.{u + 1}) (structureSheaf (point k)) := fun h =>
  have := quasicategory_qcoh (point k)
  not_subsingleton_end_structureSheaf ⟨(isZero_hoObj h).eq_of_src⟩

end DerivedGeometry.Prestack.ZeroOnPoint
