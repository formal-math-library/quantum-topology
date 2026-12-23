import Canon.Bridge.Proofs.DerivedGeometry.DGCategories.Universality
import Canon.Bridge.Proofs.DerivedGeometry.DGCategoriesOverVect
import Canon.DerivedGeometry.DGCategory.Statements

/-!
# Proof that DG categories are modules over complexes

Over a field of characteristic zero `Vect` is rigid, the modules over every dg algebra form a DG
category by base change and the exterior product of affine schemes is the tensor product over
`Vect`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

/-- **DG categories are modules over complexes**, proved.

Route: (1) the shifts of the unit are compact and detect invertible maps, and compact complexes are
retracts of finite modules, which have duals, so `Vect` is rigid
(`vect_rigid_of_compact_unitShifts`); the modules over an algebra are a DG category by base change
(`FurtherNotions.PerfectModules.exists_isDGCategoryByBaseChange`); (2) dg algebras model animated
algebras (`isEquivalence_toAnimated`) and their tensor product gives the product of affines
(`Prestack.exists_isTensorModel_isProduct`); sheaves on the point are `Vect`
(`FurtherNotions.isVectAtGround_point`) and sheaves on an affine prestack are the modules at its initial
dg point (`FurtherNotions.isModulesAtIdentity_spec`), so pushforwards between affines are conservative,
preserve colimits and satisfy the projection formula
(`Prestack.exists_pushforward_of_isStronglyInitial`), and base change holds on a product
(`Prestack.isExchangeEquivalence_pullback_of_isProduct`); (3) exterior products exist
(`Prestack.exists_isExteriorProduct`); the source deduces the tensor product from Barr–Beck–Lurie;
here the functors out of the pairs of sheaves, balanced or bilinear, are compared with those out of
the target through the linear right adjoints, the mate on free objects being invertible by base
change and the projection formula (`InfinityCat.IsExternalTensorProduct.isModuleTensorProduct`, from
`FurtherNotions.isModuleTensorProduct_of_adjunctions` for the balanced functors and
`InfinityCat.isUniversalBilinear_of_adjunctions` for the bilinear ones). -/
theorem dgCategories_modules_over_vect_proved (k : Type u) [Field k] [CharZero k] :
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
  dgCategories_modules_over_vect_of fun _ _ _ p q h _ hP =>
    Prestack.isTensorProductOverVect_of_isProduct p q h hP

end DerivedGeometry
