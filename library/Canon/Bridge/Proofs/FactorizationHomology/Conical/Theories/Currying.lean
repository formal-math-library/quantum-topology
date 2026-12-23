/-
The adjoint equivalence of disk algebras and homology theories given by a map of two variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Evaluation
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion

/-!
# The adjoint equivalence given by an extension of all algebras

A map of two variables on `B`-manifolds and `Disk(B)`-algebras that is a homology theory at
every algebra and the evaluation on disks is, curried, a functor inverse to restriction to disks
up to invertible transformations, provided it gives back every homology theory from its
restriction.

## Main results

* `BManifold.exists_adjointEquivalence_of_extension`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- A map of two variables on `B`-manifolds and disk algebras that is ⊗-excisive and continuous
at every algebra and restricts on disks to the evaluation, and that, with restriction to disks
substituted, is equivalent to the evaluation of homology theories, gives an adjoint equivalence
between disk algebras and homology theories whose left adjoint it is and whose right adjoint is
restriction to disks. -/
theorem exists_adjointEquivalence_of_extension
    (hι : IsSymMonFunctor (Disk.proj B P) (mfldTensor.proj B P) (Disk B P).ι)
    (G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V) (hG : G ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hex : ∀ A, IsExcisive B q (lift (𝟙 _) (SSet.const A) ≫ G) ∧
      IsContinuous B q (lift (𝟙 _) (SSet.const A) ≫ G))
    (hev : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q)
    (huniq : ∀ res : HomologyTheory B q P ⟶ AlgDisk B q P, IsDiskRestriction q res →
      AreNaturallyEquivalentOver q (mfldTensor B P ◁ res.hom ≫ G) (evalHomologyTheory B P q)) :
    ∃ (int : AlgDisk B q P ⟶ HomologyTheory B q P) (res : HomologyTheory B q P ⟶ AlgDisk B q P)
      (adj : InfinityCat.Adjunction int res),
      (∀ A, HomologyTheory.toHom q (int.hom.app _ A) = lift (𝟙 _) (SSet.const A) ≫ G) ∧
        IsDiskRestriction q res ∧ adj.IsAdjointEquivalence := by
  obtain ⟨φ, hφ⟩ := exists_toHomologyTheory B P q G hG hex
  obtain ⟨res, hres⟩ := exists_isDiskRestriction B P q hι
  have hid : φ ≫ res.hom = 𝟙 (AlgDisk B q P).obj := by
    refine (cancel_mono (FunTensor (Disk.proj B P) q).ι).1 (MonoidalClosed.uncurry_injective ?_)
    exact (((MonoidalClosed.uncurry_natural_left _ _).trans
      (whiskerLeft_comp_diskRestriction_evalAlgDisk hres hφ)).trans hev).trans
      (congrArg MonoidalClosed.uncurry (Category.id_comp _).symm)
  have hcounit : AreNaturallyEquivalent (res.hom ≫ φ) (𝟙 (HomologyTheory B q P).obj) := by
    refine areNaturallyEquivalent_of_evalHomologyTheory B P q ?_
    rw [whiskerLeft_comp, Category.assoc, hφ, whiskerLeft_id, Category.id_comp]
    exact huniq res hres
  have : Quasicategory (AlgDisk B q P).obj := (AlgDisk B q P).property
  have hunit : AreNaturallyEquivalent (𝟙 (AlgDisk B q P).obj) (φ ≫ res.hom) :=
    ⟨fst _ _ ≫ 𝟙 _, ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans hid.symm,
      isInvertibleTransformation_fst _⟩
  obtain ⟨adj, hadj⟩ := HomologyTheories.exists_isAdjointEquivalence
    (ObjectProperty.homMk φ : AlgDisk B q P ⟶ HomologyTheory B q P) res hunit hcounit
  refine ⟨ObjectProperty.homMk φ, res, adj, fun A => ?_, hres, hadj⟩
  exact ((congrArg (lift (𝟙 _) (SSet.const A) ≫ ·) hφ).symm.trans
    (lift_const_whiskerLeft_evalHomologyTheory B P q φ A)).symm

end BManifold
