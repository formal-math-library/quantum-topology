import Canon.DerivedGeometry.DG.ModuleFamily.Statements
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.OperatorsLocalization
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Bridge.Proofs.DerivedGeometry.ModuleGenerates
import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DGModule.HeartEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection

/-!
# Modules and base change form a symmetric monoidal family: proof

Every clause is read off the dg model of the module family, and carried to the animated algebras
along their equivalence with the dg algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- Proof of `modules_form_symmetricMonoidalFamily`.

Route: the page only asserts these facts; here each is proved on the dg model rather than
quoted from Lurie.  The equivalence with animated algebras is `isEquivalence_toAnimated`; the
family is `isCoCartesianFamily_moduleFamilyProj`, moved to animated algebras by
`IsCoCartesianFamily.exists_replacement`; presentability is
`isPresentable_moduleCategory_of_detecting` applied to the shifts of the unit, which detect
invertible edges (`detectsInvertible_unitShifts`) and are compact
(`isCardinalCompact_shift_unit`); stability is
`isStableCategory_moduleCategory`; the unit is `isUnitObject_unitObject` and generates by
`forall_of_unitObject_of_closed`; colimits in each variable are
`isCompatibleWithColimitsOfShape_modProj`; the heart is `exists_isEquivalence_heart`; the
derived category is `exists_isEquivalence_moduleCategory_derivedInfinityCategory`; the localised
tuples are `exists_isLocalization_semifreeOperators`; base change and its right adjoint are
`isCoCartesianEdge_baseChangeEdge` and `exists_transport_restriction`, a departure from the
adjoint functor theorem: restriction is built from semifree resolutions. -/
theorem modules_form_symmetricMonoidalFamily_proved (k : Type u) [Field k] [CharZero k] :
    IsEquivalence (toAnimated k) ∧
    IsCoCartesianFamily (moduleFamilyProj k) ∧
    (∃ (X : SSet.{u + 1}) (q : X ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (j : moduleFamily k ⟶ X),
        IsCoCartesianFamily q ∧ IsEquivalence j ∧
          j ≫ q = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1}) ∧
    (∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h) ∧
      IsStableCategory (moduleCategory R) ∧
      (∃ h : IsSymmetricMonoidal (modProj (algebraVertex R)),
        SymmetricMonoidalInfinityCategory.IsUnitObject
          ⟨Mod (algebraVertex R), modProj (algebraVertex R), h⟩ (unitObject R)) ∧
      IsCompactGenerator.{u} (unitObject R) ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R))) ∧
      (∃ H : (InfinityCat.fullSubcomplex (moduleCategory R) (heartObjects R) : SSet.{u + 1}) ⟶
          nerve (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)), IsEquivalence H) ∧
      ((∀ i : ℤ, i ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes i) →
        ∃ E : moduleCategory R ⟶
            derivedInfinityCategory (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)),
          IsEquivalence E) ∧
      ∀ n : ℕ, R.1.obj.deg 0 = ⊤ → Nonempty (R.1.obj.carrier ≃ₐ[k] MvPolynomial (Fin n) k) →
        ∃ L : nerve (SemifreeOperators R.1) ⟶ (Mod (algebraVertex R) : SSet.{u + 1}),
          L ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 ∧
            InfinityCat.IsLocalization L (SemifreeOperators.quasiIsos R.1)) ∧
    ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      (∀ (n : ℕ) (M : Fin n → SemifreeModule R.1.obj),
        IsCoCartesianEdge (moduleFamilyToAlgebra k) (baseChangeEdge φ n M)) ∧
      ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
        (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
        IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
          IsSymMonFunctor (modProj (algebraVertex R)) (modProj (algebraVertex S)) F ∧
          F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
            (underlying (modProj (algebraVertex R))).ι ≫ F ∧
          IsRestrictionOfScalars φ G ∧
          ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
            Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
              (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
                (InducedCategory.homMk G)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hagree := isEquivalence_toAnimated k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  refine ⟨hagree, hfam, hfam.exists_replacement hagree, fun R =>
    ⟨isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0 _
        (Set.forall_mem_range.2 (isCardinalCompact_shift_unit R))
        (detectsInvertible_unitShifts R),
      isStableCategory_moduleCategory R,
      ⟨isSymmetricMonoidal_modProj R, isUnitObject_unitObject R _⟩,
      ⟨isCardinalCompact_unitObject R, forall_of_unitObject_of_closed R
        (isCardinalCompact_shift_unit R) (detectsInvertible_unitShifts R)⟩,
      fun K hK => isCompatibleWithColimitsOfShape_modProj R K hK,
      exists_isEquivalence_heart R,
      fun h => exists_isEquivalence_moduleCategory_derivedInfinityCategory R h,
      fun _ _ _ => exists_isLocalization_semifreeOperators R⟩,
    fun R S φ => ⟨fun n M => isCoCartesianEdge_baseChangeEdge φ n M,
      exists_transport_restriction φ⟩⟩

end DerivedGeometry
