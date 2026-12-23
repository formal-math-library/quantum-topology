import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.LeftModuleObjects
import Canon.InfinityCat.LeftModules
import Canon.InfinityCat.LeftModules.CartesianAssociatedFunctor
import Canon.InfinityCat.LeftTensored
import Canon.InfinityCat.PresentableFibration
import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.SiftedColimitPreservation

/-!
# Algebras and modules are presentable

For a presentably symmetric monoidal infinity-category, the associative and the commutative
algebra objects form presentable infinity-categories.  For any monoidal infinity-category acting
on a presentable one by functors that preserve small colimits, the left modules over each algebra
form a presentable infinity-category, and the left modules over all algebras a presentable
fibration over the algebras.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.StatementNotions

/-- Algebras and modules are presentable.

* For a presentably symmetric monoidal infinity-category `C`, the infinity-categories `Alg(C)`
  and `CAlg(C)` are presentable, and their forgetful functors to `C` are conservative, preserve
  small limits and sifted colimits and have left adjoints.
* For every monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` and every `r : M ⟶ A` left tensored over
  it, with presentable underlying infinity-category on which each object of `A` acts by a functor
  that preserves small colimits (so in particular for a presentably left-tensored one over the
  monoidal infinity-category underlying such a `C`):
  * for an algebra `a`, `LMod_a(M)` is presentable, and its forgetful functor is conservative,
    preserves small limits and colimits and has a left adjoint whose composite with it is
    `m ↦ a ⊗ m`;
  * restriction along a morphism of algebras, the functor associated to the forgetful map to the
    algebras and that morphism, exists and preserves small limits and colimits;
  * the forgetful map from modules to their algebras is a presentable fibration.

Catalogue: qt-thm-w-gl-algebras-and-modules-are-presentable
First proved or stated (we believe): Lurie (2007), Derived Algebraic Geometry II: Noncommutative Algebra and Derived Algebraic Geometry III: Commutative Algebra.
See more: lurie-ha p.529
Convention: algebras and modules are taken in the models over `N(Δᵒᵖ)`; small means `w`-small, the infinity-categories living in a universe above `w`. -/
theorem algebras_and_modules_are_presentable :
    (∀ C : SymmetricMonoidalInfinityCategory.{max u (w + 1)},
      C.IsPresentablySymmetricMonoidal.{w} →
      (∃ (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)))
          (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
          (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
        IsPresentable.{w} (algebraObjects (associativeMonoidal C.proj)) ∧
          IsConservative (associativeAlgebraForget C.proj) ∧
          PreservesSmallLimits.{w} (associativeAlgebraForget C.proj) ∧
          PreservesSiftedColimits.{w} (associativeAlgebraForget C.proj) ∧
          Nonempty (Adjunction F (ObjectProperty.homMk (associativeAlgebraForget C.proj)))) ∧
      ∃ (hX : Quasicategory (commutativeAlgebras C.proj))
          (hC' : Quasicategory (underlying C.proj : SSet.{max u (w + 1)}))
          (F : (⟨_, hC'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
        IsPresentable.{w} (commutativeAlgebras C.proj) ∧
          IsConservative (commutativeAlgebraForget C.proj) ∧
          PreservesSmallLimits.{w} (commutativeAlgebraForget C.proj) ∧
          PreservesSiftedColimits.{w} (commutativeAlgebraForget C.proj) ∧
          Nonempty (Adjunction F (ObjectProperty.homMk (commutativeAlgebraForget C.proj)))) ∧
    ∀ {A M : SSet.{max u (w + 1)}} (p : A ⟶ nerve (DeltaCat.{max u (w + 1)} 1)ᵒᵖ) (r : M ⟶ A),
      IsLeftTensored p r →
      (∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{max u (w + 1)}),
        IsPresentable.{w} (tensoredUnderlying p r : SSet.{max u (w + 1)})) →
      (∀ T, IsActionFunctor p r T →
        ∀ c : (deltaUnderlying 1 p : SSet.{max u (w + 1)}) _⦋0⦌,
          PreservesSmallColimits.{w}
            (lift (SSet.const c) (𝟙 (tensoredUnderlying p r : SSet.{max u (w + 1)})) ≫ T)) →
      (∀ a : (algebraObjects p) _⦋0⦌,
        ∃ (hX : Quasicategory (leftModulesOver p r a))
          (hM' : Quasicategory (tensoredUnderlying p r : SSet.{max u (w + 1)}))
          (F : (⟨_, hM'⟩ : QCat.{max u (w + 1)}) ⟶ ⟨_, hX⟩),
          IsPresentable.{w} (leftModulesOver p r a) ∧
            IsConservative (leftModulesForget p r a) ∧
            PreservesSmallLimits.{w} (leftModulesForget p r a) ∧
            PreservesSmallColimits.{w} (leftModulesForget p r a) ∧
            Nonempty (Adjunction F (ObjectProperty.homMk (leftModulesForget p r a))) ∧
            IsTensoringBy p r a (F.hom ≫ leftModulesForget p r a)) ∧
      (∀ (a b : (algebraObjects p) _⦋0⦌) (f : Edge a b),
        (∃ G : leftModulesOver p r b ⟶ leftModulesOver p r a,
          IsCartesianAssociatedFunctor (X := leftModuleObjects p r)
            (leftModulesToAlgebras p r) f G) ∧
          ∀ G : leftModulesOver p r b ⟶ leftModulesOver p r a,
            IsCartesianAssociatedFunctor (X := leftModuleObjects p r)
              (leftModulesToAlgebras p r) f G →
              PreservesSmallLimits.{w} G ∧ PreservesSmallColimits.{w} G) ∧
      IsPresentableFibration.{w} (X := leftModuleObjects p r) (leftModulesToAlgebras p r) :=
  sorry

end InfinityCat.StatementNotions
