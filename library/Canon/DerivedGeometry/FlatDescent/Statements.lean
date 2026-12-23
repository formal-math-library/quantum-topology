import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.DerivedGeometry.DG.ModuleFamily
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.InfinityCat.AugmentedCechNerve
import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.SymmetricMonoidal

/-!
# Flat descent for modules

The step of geometric Langlands on faithfully flat descent of modules over animated algebras.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat Opposite

namespace DerivedGeometry

/-- Flat descent for modules.  Let `k` be a field of characteristic zero.  The dg algebras are a
model of the animated algebras.  For a faithfully flat map `φ : R → S` of semifree algebras there
is an augmented Čech conerve `X` of `φ` starting at `R`, whose value at `[n]` is the
`(n + 1)`-fold tensor power of `S` over `R`; and for each one the coCartesian sections of the
family of modules over `X` and over its restriction to the simplex category, the latter being the
limit of the cosimplicial infinity-category `[n] ↦ Mod (X [n])`, are symmetric monoidal, restriction
between them is a symmetric monoidal equivalence, and so is evaluation at the augmentation, with
values in `Mod R`.  So base change, evaluation followed backwards and then restriction, is a
symmetric monoidal equivalence of `Mod R` with the limit.

Catalogue: qt-thm-w-gl-modules-satisfy-flat-descent
First proved or stated (we believe): Grothendieck (1959), Technique de descente et théorèmes d'existence en géométrie algébrique I (classical modules); Toën, Vezzosi (2008), Homotopical Algebraic Geometry II (derived setting). -/
theorem modules_satisfy_flatDescent (k : Type u) [Field k] [CharZero k] :
    InfinityCat.IsEquivalence (toAnimated k) ∧
    ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      (∃ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X ∧
          X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R) ∧
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          let q := moduleFamilyProj k
          let g := X ▷ NFin.{u + 1}
          let ι := nerveMap ((AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up) :
            AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory)
          IsSymmetricMonoidal (coCartesianSectionsProj q g) ∧
          IsSymmetricMonoidal (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g)) ∧
          IsSymMonFunctor (coCartesianSectionsProj q g)
            (coCartesianSectionsProj q (ι ▷ NFin.{u + 1} ≫ g))
            (coCartesianSectionsRestrict q g ι) ∧
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict q g ι) ∧
          ∃ e : (coCartesianSections q g : SSet.{u + 1}) ⟶ Mod (algebraVertex R),
            e ≫ (Mod (algebraVertex R)).ι = coCartesianSectionsEval q g
                (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) ∧
              IsSymMonFunctor (coCartesianSectionsProj q g) (modProj (algebraVertex R)) e ∧
              InfinityCat.IsEquivalence e := sorry

end DerivedGeometry
