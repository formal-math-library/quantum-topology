import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.ModulePair
import Canon.InfinityCat.ModuleTransport
import Canon.InfinityCat.TensorColimits
import Canon.InfinityCat.UnitAndTensor

/-!
# Modules over commutative algebra objects: the relative tensor product and change of algebra

The statement that modules over commutative algebra objects form a coCartesian family of
symmetric monoidal infinity-categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- **Modules over commutative algebra objects.**  Let `q` be a symmetric monoidal
infinity-category with geometric realisations, preserved by the tensor product in each
variable.  Then:

* the projection `Mod(C)^⊗ ⟶ CAlg(C) × N(Fin_*)` is a coCartesian fibration;
* for each `A` its fibre is a symmetric monoidal infinity-category with unit object `A`, whose
  tensor product is `M ⊗_A N`, with underlying object the geometric realisation of the bar
  construction;
* for each edge `f : A ⟶ B`, transport exists and every transport is a symmetric monoidal
  functor whose functor `F` on modules is left adjoint to every restriction, of which there is
  one, and sends `M` to a module that restricts to the relative tensor product `B ⊗_A M`.

Catalogue: qt-thm-w-gl-modules-over-commutative-algebras
First proved or stated (we believe): Lurie (2007), Derived Algebraic Geometry III: Commutative Algebra. -/
theorem commutativeModules_isCoCartesianFamily {C : SSet.{u}} (q : C ⟶ NFin.{u})
    [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (nerve ((DeltaCat.{u} 1 : Type u))ᵒᵖ) (𝟙 NFin.{u}) q) :
    IsCoCartesianFibration (commutativeModules.proj q) ∧
    (∀ A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌,
      ∃ h : IsSymmetricMonoidal (commutativeModulesOver.proj q A),
        SymmetricMonoidalInfinityCategory.IsUnitObject
            ⟨_, commutativeModulesOver.proj q A, h⟩ (regularModule q A) ∧
          ∀ T, SymmetricMonoidalInfinityCategory.IsTensorProduct
              ⟨_, commutativeModulesOver.proj q A, h⟩ T →
            ∀ M N : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌,
              IsModuleTensor q A M N (T.app _ (M, N))) ∧
    ∀ (A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) (f : Edge A B),
      (∃ T, IsModuleTransport q f T) ∧ (∃ R, IsModuleRestriction q f R) ∧
      ∀ T, IsModuleTransport q f T →
        IsSymMonFunctor (commutativeModulesOver.proj q A) (commutativeModulesOver.proj q B) T ∧
        ∃ F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
            underlying (commutativeModulesOver.proj q B),
          F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
              (underlying (commutativeModulesOver.proj q A)).ι ≫ T ∧
          ∀ R, IsModuleRestriction q f R →
            (∃ (hA : Quasicategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}))
              (hB : Quasicategory (underlying (commutativeModulesOver.proj q B) : SSet.{u})),
              Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
                (ObjectProperty.homMk F) (ObjectProperty.homMk R))) ∧
            ∀ M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌,
              IsModuleTensor q A (R.app _ (regularModule q B)) M (R.app _ (F.app _ M)) := sorry

end InfinityCat
