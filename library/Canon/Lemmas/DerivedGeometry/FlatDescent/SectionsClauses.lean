import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.FlatDescent.Evaluation
import Canon.Lemmas.DerivedGeometry.FlatDescent.RestrictionEquivalence

/-!
# CoCartesian sections over an augmented cosimplicial algebra

For a `ℚ`-algebra `k` and an augmented cosimplicial object `X` of semifree algebras with value
`R` at the augmentation, the coCartesian sections of the family of modules over `X` and over its
restriction to the simplex category are symmetric monoidal, and restriction and evaluation at the
augmentation are symmetric monoidal equivalences, given that sections of single modules are limit
cones and extend to the augmentation.

## Main results

* `DerivedGeometry.sections_clauses_of_cones`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

/-- The symmetric monoidal equivalences between modules over the value at the augmentation,
coCartesian sections over the augmented object and those over the cosimplicial object, given
limit cones and extensions for single modules. -/
theorem sections_clauses_of_cones {k : Type u} [CommRing k] [Algebra ℚ k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R)
    (hD : ∀ c : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
        (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ConeCylinder.IsLimitCone (singleModulesProj k) c)
    (hE : ∀ c : nerve (AsSmall.{u + 1} SimplexCategory) ⟶ (singleModules k : SSet.{u + 1}),
      c ≫ singleModulesProj k = ConeCylinder.inclMap _ ≫ augmentedNerveIso.hom ≫ X →
      (∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c.app _ e).1) →
        ∃ c' : nerve (WithInitial (AsSmall.{u + 1} SimplexCategory)) ⟶
            (singleModules k : SSet.{u + 1}),
          ConeCylinder.inclMap _ ≫ c' = c ∧ c' ≫ singleModulesProj k = augmentedNerveIso.hom ≫ X ∧
            ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (c'.app _ e).1) :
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
          InfinityCat.IsEquivalence e := by
  intro q g ι
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine ⟨hq.isSymmetricMonoidal_sections X, ?_, hq.isSymMonFunctor_restrict X ι,
    isEquivalence_restrict_of_cones hq X hD hE, exists_augmentationEvaluation hq X hR⟩
  rw [show ι ▷ NFin.{u + 1} ≫ g = (ι ≫ X) ▷ NFin.{u + 1} from (comp_whiskerRight _ _ _).symm]
  exact hq.isSymmetricMonoidal_sections (ι ≫ X)

end DerivedGeometry
