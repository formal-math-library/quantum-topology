import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.FlatDescent.Statements
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections

/-!
# Flat descent for modules

Modules over semifree algebras descend along Čech conerves of faithfully flat maps.

## Main results

* `DerivedGeometry.modules_satisfy_flatDescent_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat Opposite

namespace DerivedGeometry

/-- **Flat descent for modules.**

Route: that the dg algebras are a model of the animated algebras is `isEquivalence_toAnimated`.
Gaitsgory–Rozenblyum take flat descent from Lurie, *DAG VIII*, Proposition 2.7.14, and print no
proof of it.  The conerve is that of the copowers of a cell extension (`exists_conerve`).
Departure: the proof of descent does not pass through the conditions of Beck–Chevalley for monadic
descent: coherent cones into a diagram of modules form complexes of abelian groups, whose homology
is computed by the Amitsur complex of the homology in each degree, so coCartesian sections of single
modules over the augmented object are limit cones (`isLimitCone_of_conerve`) and those over the
simplex category extend to the augmentation by resolving their cones, coCartesian by effective
descent of the homology (`exists_extension_of_conerve`); tuples follow by the Segal condition.
Evaluation at the augmentation identifies the sections over the augmented object with the modules
over its value there (`exists_augmentationEvaluation`). -/
theorem modules_satisfy_flatDescent_proved (k : Type u) [Field k] [CharZero k] :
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
              InfinityCat.IsEquivalence e :=
  ⟨isEquivalence_toAnimated k, fun _ _ φ hφ =>
    ⟨exists_conerve φ, fun _ hX hR => sections_clauses_of_conerve hX hφ hR⟩⟩

end DerivedGeometry
