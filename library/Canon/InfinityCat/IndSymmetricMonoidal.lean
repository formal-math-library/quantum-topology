import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.InfinityCat.FilteredExtension
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.UnitAndTensor

/-!
# Ind-completions of symmetric monoidal infinity-categories

The Ind-category of a small symmetric monoidal infinity-category has one symmetric monoidal
structure for which the Yoneda embedding is symmetric monoidal and the tensor product preserves
filtered colimits in each variable: the extended tensor product.  It is given here by these
properties.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.HasExactTensorProduct C`: the tensor product of
  `C` is exact in each variable.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsIndExtension C A j`: the symmetric monoidal
  functor `j : C ⟶ A` exhibits `A` as `Ind(C)` with the extended tensor product.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- The tensor product of a symmetric monoidal infinity-category `C` is *exact* if tensoring
with a fixed object preserves finite colimits, on either side. When the underlying infinity-category
is stable, this says that tensoring with an object, on either side, is exact in the sense of the
source: it carries zero objects to zero objects and fibre sequences to fibre sequences
(`InfinityCat.SymmetricMonoidalInfinityCategory.hasExactTensorProduct_iff_map_fibreSequences`).

See more: lurie-ha p.33
Convention: exactness of a functor of stable infinity-categories is taken in the equivalent form of preserving finite colimits; C need not be stable, and then this is right exactness in each variable. -/
def HasExactTensorProduct (C : SymmetricMonoidalInfinityCategory.{u}) : Prop :=
  ∀ T, C.IsTensorProduct T → ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌,
    SSet.IsRightExact (lift (𝟙 _) (SSet.const x) ≫ T) ∧
      SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ T)

/-- A map `j : C ⟶ A` of symmetric monoidal infinity-categories *exhibits `A` as `Ind(C)` with
the extended tensor product* if it is a symmetric monoidal functor, its underlying functor is an
Ind-completion and the tensor product of `A` preserves small filtered colimits separately in
each variable.

See more: lurie-ha p.711
Convention: the source's two characterising properties are taken as the definition, with Ind-completion as in HTT 5.3.5.11; small means `w`-small. -/
def IsIndExtension (C A : SymmetricMonoidalInfinityCategory.{u}) (j : C.total ⟶ A.total) : Prop :=
  ∃ h : IsSymMonFunctor C.proj A.proj j,
    IsIndCompletion.{w} (fibreMap j h.1 (NFin.pt 1)) ∧
      ∀ T, A.IsTensorProduct T → ∀ a : (underlying A.proj : SSet.{u}) _⦋0⦌,
        PreservesFilteredColimits.{w} (lift (𝟙 _) (SSet.const a) ≫ T) ∧
          PreservesFilteredColimits.{w} (lift (SSet.const a) (𝟙 _) ≫ T)

end SymmetricMonoidalInfinityCategory

end InfinityCat
