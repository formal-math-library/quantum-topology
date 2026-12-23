import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.DGCategories.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable.UnitShifts
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction

/-!
# DG categories are modules over complexes, assembled

Over a field of characteristic zero the modules over a semifree algebra are presentable, stable
and compatible with small colimits, and base change is left adjoint to restriction, so `Vect` is
rigid and the modules over every algebra are a DG category.  As dg algebras model the animated
algebras, this is the whole of the step on DG categories, granted that exterior products of affine
schemes are tensor products over `Vect`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9-10.

## Main results

* `DerivedGeometry.dgCategories_modules_over_vect_of`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **DG categories are modules over complexes**, granted that exterior products of affine schemes
are tensor products over `Vect`. -/
theorem dgCategories_modules_over_vect_of
    (huniv : ∀ (A B C : (animatedAlgebras k) _⦋0⦌) (p : Prestack.SpecHom C A)
      (q : Prestack.SpecHom C B), Prestack.IsProduct p q →
        ∀ P, Prestack.IsExteriorProduct p q P → Prestack.IsTensorProductOverVect P) :
    (∃ h : IsSymmetricMonoidal (vectProj k),
      SymmetricMonoidalInfinityCategory.IsUnitObject ⟨Vect k, vectProj k, h⟩ (vectUnit k) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (vectUnit k) ∧
        IsCompactlyGenerated.{u} (underlying (vectProj k)) ∧
        ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x →
            InfinityCat.IsDualisable (vectProj k) x) ∧
    (∀ R : (DGAlgebra k) _⦋0⦌, ∃ F, IsDGCategoryByBaseChange R F) ∧
    IsEquivalence (toAnimated k) ∧
    (∀ R : (DGAlgebra k) _⦋0⦌, Prestack.IsModulesAtIdentity R) ∧
    Prestack.IsVectAtGround k ∧
    (∀ R S : (DGAlgebra k) _⦋0⦌,
      ∃ (T : (DGAlgebra k) _⦋0⦌)
        (p : Prestack.SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ R))
        (q : Prestack.SpecHom ((toAnimated k).app _ T) ((toAnimated k).app _ S)),
        IsTensorModel R S T ∧ Prestack.IsProduct p q) ∧
    ∀ (A B C : (animatedAlgebras k) _⦋0⦌) (p : Prestack.SpecHom C A)
      (q : Prestack.SpecHom C B), Prestack.IsProduct p q →
        (∃ P, Prestack.IsExteriorProduct p q P) ∧
        ∀ P, Prestack.IsExteriorProduct p q P → Prestack.IsTensorProductOverVect P :=
  dgCategories_modules_over_vect_of_modules (isEquivalence_toAnimated k)
    (isCardinalCompact_unitObject (groundSemifree k))
    isCardinalCompact_shift_unit huniv

end DerivedGeometry
