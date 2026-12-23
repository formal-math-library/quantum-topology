import Canon.Bridge.Proofs.DerivedGeometry.ExteriorProductExistence
import Canon.Bridge.Proofs.DerivedGeometry.VectRigid
import Canon.Lemmas.DerivedGeometry.AffineProduct.SpecProduct
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.FurtherNotions.AffineSheaves.Modules
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories

/-!
# DG categories are modules over complexes, from the clauses on modules

The clauses of the theorem that DG categories are modules over complexes follow from those on
modules over semifree algebras: dg algebras model animated algebras and the shifts of units are
compact, together with the universality of exterior products on affine prestacks.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9-I.1.10.

Route: `Vect` is rigid because its compact objects are retracts of finite modules, which have
strict duals; the modules over an algebra form a DG category as the functor module of base change;
sheaves on an affine prestack are evaluated at its strongly initial dg point, where pullback from
the point becomes the base change of complexes; the product of two spectra is read off from the
tensor product of semifree algebras.

## Main results

* `DerivedGeometry.dgCategories_modules_over_vect_of_modules`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet (Quasicategory)

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- DG categories are modules over complexes, given the clauses on modules over semifree algebras
and the universality of exterior products. -/
theorem dgCategories_modules_over_vect_of_modules
    (hT : IsEquivalence (toAnimated k))
    (hu₀ : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (vectUnit k))
    (hu : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (n : ℤ),
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
        (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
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
        ∀ P, Prestack.IsExteriorProduct p q P → Prestack.IsTensorProductOverVect P := by
  have := quasicategory_dgAlgebra (k := k)
  refine ⟨vect_rigid_of_compact_unitShifts hu₀ (hu (groundSemifree k)),
    FurtherNotions.PerfectModules.exists_isDGCategoryByBaseChange,
    hT, FurtherNotions.isModulesAtIdentity_spec hT, FurtherNotions.isVectAtGround_point k,
    Prestack.exists_isTensorModel_isProduct hT, fun A B C p q hpq => ⟨?_, huniv A B C p q hpq⟩⟩
  exact Prestack.exists_isExteriorProduct (isCoCartesianFamily_moduleFamilyProj k) hpq

end DerivedGeometry
