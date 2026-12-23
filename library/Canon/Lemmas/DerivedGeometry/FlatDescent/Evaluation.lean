import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.InfinityCat.BeckChevalleyDescent
import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Evaluation at the augmentation

The augmented simplex category contracts onto its initial object, so evaluation there of the
coCartesian sections of the family of modules over an augmented cosimplicial algebra `X` is a
trivial fibration onto the modules over the value of `X`.  It is symmetric monoidal.

## Main results

* `DerivedGeometry.exists_augmentationEvaluation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Evaluation at the augmentation is a symmetric monoidal equivalence with the modules over the
value there. -/
theorem exists_augmentationEvaluation [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k)
    {R : (DGAlgebra k) _⦋0⦌}
    (hR : X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = R) :
    ∃ e : (coCartesianSections (moduleFamilyProj k) (X ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ Mod R,
      e ≫ (Mod R).ι = coCartesianSectionsEval (moduleFamilyProj k) (X ▷ NFin.{u + 1})
          (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) ∧
        IsSymMonFunctor (coCartesianSectionsProj (moduleFamilyProj k) (X ▷ NFin.{u + 1}))
          (modProj R) e ∧
        InfinityCat.IsEquivalence e := by
  subst hR
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let v : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory)) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  obtain ⟨c, hc₀, hc₁, hcv⟩ := AugDelta.exists_contraction.{u + 1}
  have hv : lift (SSet.const v) (𝟙 NFin.{u + 1}) ≫ X ▷ NFin.{u + 1} =
      lift (SSet.const (X.app _ v)) (𝟙 NFin.{u + 1}) := by
    rw [lift_whiskerRight, const_comp]
  obtain ⟨e, he, hev, hrlp⟩ := hq.1.exists_evaluation_trivialFibration_of_contraction
    (g := X ▷ NFin.{u + 1}) hc₀ hc₁ hcv (hv ▸ Prestack.isPullback_mod (X.app _ v))
  refine ⟨e, hev, ⟨he, fun z hz => ?_⟩, ?_⟩
  · refine IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (X.app _ v)) ?_
    have h := (hq.1.isCoCartesianEdge_familiesProj_iff (g := X ▷ _) z).1 hz v
    refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr h
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hev (op ⦋1⦌)) z).trans
      (congrArg (fun w => (familiesMap (moduleFamilyProj k) _).app _ (w, z))
        (const_app_one (A := (coCartesianSections (moduleFamilyProj k) (X ▷ NFin.{u + 1}) :
          SSet.{u + 1})) v z))
  · have hp := hq.1.isCoCartesianFibration_familiesProj (g := X ▷ NFin.{u + 1})
    have := hp.1
    have : Quasicategory NFin.{u + 1} :=
      inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    have := quasicategory_of_innerFibration
      (coCartesianSectionsProj (moduleFamilyProj k) (X ▷ NFin.{u + 1}))
    have hm := hq.1.of_isPullback (Prestack.isPullback_mod (X.app _ v))
    have := hm.1
    have := quasicategory_of_innerFibration (modProj (X.app _ v))
    exact isEquivalence_of_trivialFibration e fun n =>
      hrlp _ (MorphismProperty.monomorphisms.infer_property _)

end DerivedGeometry
