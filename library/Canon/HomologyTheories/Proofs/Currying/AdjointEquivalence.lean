/-
The adjoint equivalence of disk algebras and homology theories given by a map of two variables.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalenceCriterion
import Canon.HomologyTheories.Proofs.Currying.Equivalence
import Canon.HomologyTheories.Proofs.Currying.Restriction

/-!
# The adjoint equivalence given by a parametrised extension

A map of two variables on manifolds and disk algebras that extends evaluation is, curried, a
functor inverse to restriction to disks up to invertible transformations.

## Main results

* `HomologyTheories.exists_adjointEquivalence_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FactorizationHomology

namespace HomologyTheories

noncomputable section

variable (n : ℕ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]

/-- A map of two variables on manifolds and disk algebras that is excisive at every algebra and
restricts on disks to the evaluation, and that, with restriction to disks substituted, is
equivalent to the evaluation of homology theories, gives an adjoint equivalence between disk
algebras and homology theories whose left adjoint it is and whose right adjoint is restriction
to disks. -/
theorem exists_adjointEquivalence_of_extension
    (G : MfldOp.{u} n ⊗ (AlgDisk n q).obj ⟶ V) (hG : G ≫ q = fst _ _ ≫ MfldOp.proj n)
    (hex : ∀ A, IsExcisive n q (lift (𝟙 _) (SSet.const A) ≫ G))
    (hres : (DiskOp.{u} n).ι ▷ (AlgDisk n q).obj ≫ G = evalAlgDisk n q)
    (huniq : ∀ ev : HomologyTheory n q ⟶ AlgDisk n q, IsDiskRestriction n q ev →
      AreNaturallyEquivalentOver q (MfldOp.{u} n ◁ ev.hom ≫ G) (evalHomologyTheory n q)) :
    ∃ (int : AlgDisk n q ⟶ HomologyTheory n q) (ev : HomologyTheory n q ⟶ AlgDisk n q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A, HomologyTheory.toHom n q (int.hom.app _ A) = lift (𝟙 _) (SSet.const A) ≫ G) ∧
        IsDiskRestriction n q ev ∧ adj.IsAdjointEquivalence := by
  obtain ⟨φ, hφ⟩ := exists_toHomologyTheory n q G hG hex
  obtain ⟨ev, hev⟩ := exists_diskRestriction n q
  have hid : φ ≫ ev.hom = 𝟙 (AlgDisk n q).obj := by
    refine (cancel_mono (FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q).ι).1
      (MonoidalClosed.uncurry_injective ?_)
    exact (((MonoidalClosed.uncurry_natural_left _ _).trans
      (whiskerLeft_comp_diskRestriction_evalAlgDisk hev hφ)).trans hres).trans
      (congrArg MonoidalClosed.uncurry (Category.id_comp _).symm)
  have hcounit : AreNaturallyEquivalent (ev.hom ≫ φ) (𝟙 (HomologyTheory n q).obj) := by
    refine areNaturallyEquivalent_of_evalHomologyTheory n q ?_
    rw [whiskerLeft_comp, Category.assoc, hφ, whiskerLeft_id, Category.id_comp]
    exact huniq ev hev
  have : Quasicategory (AlgDisk n q).obj := (AlgDisk n q).property
  have hunit : AreNaturallyEquivalent (𝟙 (AlgDisk n q).obj) (φ ≫ ev.hom) :=
    ⟨fst _ _ ≫ 𝟙 _, ι₀_fst_assoc _ _, (ι₁_fst_assoc _ _).trans hid.symm,
      isInvertibleTransformation_fst _⟩
  obtain ⟨adj, hadj⟩ := exists_isAdjointEquivalence
    (ObjectProperty.homMk φ : AlgDisk n q ⟶ HomologyTheory n q) ev hunit hcounit
  refine ⟨ObjectProperty.homMk φ, ev, adj, fun A => ?_, hev, hadj⟩
  exact ((congrArg (lift (𝟙 _) (SSet.const A) ≫ ·) hφ).symm.trans
    (lift_const_whiskerLeft_evalHomologyTheory n q φ A)).symm

end

end HomologyTheories
