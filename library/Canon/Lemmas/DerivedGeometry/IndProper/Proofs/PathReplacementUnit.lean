import Canon.Lemmas.DerivedGeometry.AffineSheaves.SpecPoints
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.Proofs.CompactUnitTransfer

/-!
# The unit of the sheaves on the path replacement of an affine point

When dg algebras model animated algebras, the sheaves on the path replacement of a map out of an
affine prestack are, monoidally, the modules over a semifree algebra.  So, when the unit modules
are compact generators, their unit is compact in the homotopy category and detects zero objects.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.1.

## Main results

* `DerivedGeometry.Prestack.exists_monoidalEquivalence_modules`: the comparison.
* `DerivedGeometry.Prestack.exists_compact_detecting_unit_pathReplacement`: the unit.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  MonoidalCategory InfinityCat InfinityFoundations CategoryTheory.Triangulated

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (DGAlgebra k)]
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hT hq

/-- The sheaves on the path replacement of a map out of an affine prestack are the modules over a
semifree algebra, by a symmetric monoidal functor. -/
theorem exists_monoidalEquivalence_modules {V : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (t : Spec A ⟶ V) :
    ∃ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (E : (QCohTensor (pathReplacement t) : SSet.{u + 1}) ⟶ Mod (algebraVertex R))
      (hE : IsSymMonFunctor (qcohProj (pathReplacement t)) (modProj (algebraVertex R)) E),
      InfinityCat.IsEquivalence (InfinityCat.underlyingMap E hE.1) := by
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨y, hy⟩ := exists_dgPoint_isStronglyInitial hT A
  have hy' := isStronglyInitial_dgPoint_of_point hT (Spec A) hy
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra (Spec A)).app _ y)
  suffices key : ∀ (v : (DGAlgebra k) _⦋0⦌) (E : (QCohTensor (Spec A) : SSet.{u + 1}) ⟶ Mod v)
      (hE : IsSymMonFunctor (qcohProj (Spec A)) (modProj v) E),
      InfinityCat.IsEquivalence (InfinityCat.underlyingMap E hE.1) → algebraVertex R = v →
      ∃ (E' : (QCohTensor (pathReplacement t) : SSet.{u + 1}) ⟶ Mod (algebraVertex R))
        (hE' : IsSymMonFunctor (qcohProj (pathReplacement t)) (modProj (algebraVertex R)) E'),
        InfinityCat.IsEquivalence (InfinityCat.underlyingMap E' hE'.1) by
    refine ⟨R, key _ (evaluation (Spec A) y) (isSymMonFunctor_evaluation hq (Spec A) y) ?_ hR⟩
    have : Quasicategory (underlying (modProj ((dgPoints.algebra (Spec A)).app _ y)) :
        SSet.{u + 1}) := by
      rw [← hR]
      exact quasicategory_moduleCategory R
    obtain ⟨e, he, hee⟩ := exists_isEquivalence_of_isStronglyInitial hq.1 (Spec A) hy'
    exact ((cancel_mono (underlying _).ι).1 (hee.trans (underlyingMap_ι _ _).symm)) ▸ he
  rintro v E hE hEe rfl
  have hi := isSymMonFunctor_pullback hq (pathReplacement.incl t)
  refine ⟨pullback (pathReplacement.incl t) ≫ E,
    ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hE.1).trans hi.1),
      fun e he => hE.2 _ (hi.2 e he)⟩, ?_⟩
  have h := (pathReplacement.isEquivalence_underlyingPullback_incl t).comp hEe
  refine (congrArg InfinityCat.IsEquivalence ?_).mp h
  rw [← cancel_mono (underlying (modProj (algebraVertex R))).ι]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underlyingMap_ι _ _)).trans
    ((Subcomplex.lift_ι_assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (underlyingMap_ι _ _).symm)))

variable (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hgen : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ z : (moduleCategory R) _⦋0⦌, SymmetricMonoidalInfinityCategory.IsUnitObject
      ⟨Mod (algebraVertex R), modProj (algebraVertex R), hsm R⟩ z ∧ IsCompactGenerator.{u} z)
  (htri : ∀ C : SSet.{u + 1}, SSet.IsStableCategory C →
    ∃ (_ : HasZeroObject (SSet.hoFunctor.obj C))
      (_ : Preadditive (SSet.hoFunctor.obj C)) (_ : HasShift (SSet.hoFunctor.obj C) ℤ)
      (_ : ∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj C) n).Additive)
      (_ : Pretriangulated (SSet.hoFunctor.obj C))
      (φ : SuspensionIso C (shiftFunctor (SSet.hoFunctor.obj C) (1 : ℤ))),
        CategoryTheory.IsTriangulated (SSet.hoFunctor.obj C) ∧
          ∀ T : Triangle (SSet.hoFunctor.obj C),
            T ∈ distTriang (SSet.hoFunctor.obj C) ↔ IsCofiberTriangle φ T)

include hsm hpres hst hgen htri in
/-- The unit of the sheaves on the path replacement of an affine point is compact in the homotopy
category and detects zero objects, and the homotopy category is locally small. -/
theorem exists_compact_detecting_unit_pathReplacement {V : Prestack k}
    {A : (animatedAlgebras k) _⦋0⦌} (t : Spec A ⟶ V)
    (hP : IsSymmetricMonoidal (qcohProj (pathReplacement t)))
    [HasShift (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})) ℤ]
    [HasZeroObject (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1}))]
    [Preadditive (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})) n).Additive]
    [Pretriangulated (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1}))]
    (φ : SuspensionIso (QCoh (pathReplacement t) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hS : IsStableCategory (QCoh (pathReplacement t) : SSet.{u + 1}))
    (hco : SSet.IsCocomplete.{u} (QCoh (pathReplacement t) : SSet.{u + 1})) :
    LocallySmall.{u} (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})) ∧
      ∃ o : (QCoh (pathReplacement t) : SSet.{u + 1}) _⦋0⦌,
        SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (pathReplacement t), hP⟩ o ∧
        CompactThick.factorsFiniteSums.{u}
          (hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1})) (hoObj o) ∧
        ∀ X : hoFunctor.obj (QCoh (pathReplacement t) : SSet.{u + 1}),
          (∀ (n : ℤ) (g : (hoObj o)⟦n⟧ ⟶ X), g = 0) → IsZero X := by
  obtain ⟨R, E, hE, hEe⟩ := exists_monoidalEquivalence_modules hT hq t
  obtain ⟨z, hz, hzg⟩ := hgen R
  obtain ⟨_, _, _, _, _, ψ, -, hdM⟩ := htri _ (hst R)
  obtain ⟨hQ, hp⟩ := hpres R
  have : LocallySmall.{u} (hoFunctor.obj (moduleCategory R)) := locallySmall_hoFunctor hp.2.1
  exact Operators.exists_compact_detecting_unit
    (C := ⟨_, qcohProj (pathReplacement t), hP⟩)
    (M := ⟨Mod (algebraVertex R), modProj (algebraVertex R), hsm R⟩)
    (f := E) hE hEe φ hd ψ hdM hS (hst R) hco hz hzg

end DerivedGeometry.Prestack
