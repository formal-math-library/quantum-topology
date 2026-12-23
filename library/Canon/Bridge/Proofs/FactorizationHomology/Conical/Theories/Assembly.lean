/-
Disk algebras and homology theories from an extension of all algebras by left Kan extensions.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.LeftKanExtension
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Currying

/-!
# Disk algebras and homology theories from an extension

Suppose that a map of two variables on `B`-manifolds and `Disk(B)`-algebras is the evaluation on
disks and is, at every algebra, a homology theory that is the left Kan extension of its
restriction to disks, and that it gives back every homology theory from its restriction.  Then
disk algebras and homology theories are adjointly equivalent by it and restriction to disks, and
its values are the colimits of the algebras over disks.

## Main results

* `BManifold.adjointEquivalence_algDisk_homologyTheory_of_extension`
-/

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
open Topology InfinityCat

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- A map of two variables that is evaluation on disks and a left Kan extended homology theory at
every algebra has, at every algebra, the colimits over disks as its values. -/
theorem exists_isDiskColimit_of_extension (G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V)
    (hev : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q)
    (A : (AlgDisk B q P).obj _⦋0⦌)
    (hA : IsLeftKanExtendedFromDisks B q (lift (𝟙 _) (SSet.const A) ≫ G))
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = (lift (𝟙 _) (SSet.const A) ≫ G).app _ M.1 ∧
      IsDiskColimit M q (AlgDisk.toHom q A) x := by
  have : InnerFibration q := ‹IsSymmetricMonoidal q›.isCoCartesianFibration.1
  have : Quasicategory (NFin.{1}) := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine exists_isDiskColimit_of_equivalent hA ?_ M
  rw [ι_comp_lift_const_comp hev A]
  exact .refl_of_quasicategory q _

/-- **Factorization homology is characterised by ⊗-excision**, given a map of two variables that
is evaluation on disks, is at every algebra a homology theory left Kan extended from disks, and
gives back every homology theory from its restriction to disks. -/
theorem adjointEquivalence_algDisk_homologyTheory_of_extension
    [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [IsManifoldProperty P] [Quasicategory snglrNerve]
    (G : mfldTensor B P ⊗ (AlgDisk B q P).obj ⟶ V) (hG : G ≫ q = fst _ _ ≫ mfldTensor.proj B P)
    (hev : (Disk B P).ι ▷ (AlgDisk B q P).obj ≫ G = evalAlgDisk B P q)
    (hA : ∀ A, IsExcisive B q (lift (𝟙 _) (SSet.const A) ≫ G) ∧
      IsContinuous B q (lift (𝟙 _) (SSet.const A) ≫ G) ∧
      IsLeftKanExtendedFromDisks B q (lift (𝟙 _) (SSet.const A) ≫ G))
    (huniq : ∀ res : HomologyTheory B q P ⟶ AlgDisk B q P, IsDiskRestriction q res →
      AreNaturallyEquivalentOver q (mfldTensor B P ◁ res.hom ≫ G) (evalHomologyTheory B P q)) :
    IsSymmetricMonoidal (mfldTensor.proj B P) ∧
    ∃ (int : AlgDisk B q P ⟶ HomologyTheory B q P) (res : HomologyTheory B q P ⟶ AlgDisk B q P)
      (adj : InfinityCat.Adjunction int res),
      (∀ (A : (AlgDisk B q P).obj _⦋0⦌) (F : mfldTensor B P ⟶ V),
        F = HomologyTheory.toHom q (int.hom.app _ A) →
        IsLeftKanExtendedFromDisks B q F ∧
          ∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = F.app _ M.1 ∧
            IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
      IsDiskRestriction q res ∧ adj.IsAdjointEquivalence := by
  obtain ⟨int, res, adj, hint, hres, hadj⟩ :=
    exists_adjointEquivalence_of_extension B P q (isSymMonFunctor_diskι B P) G hG
      (fun A => ⟨(hA A).1, (hA A).2.1⟩) hev huniq
  refine ⟨isSymmetricMonoidal_mfldTensor B P, int, res, adj, fun A F hF => ?_, hres, hadj⟩
  obtain rfl : F = lift (𝟙 _) (SSet.const A) ≫ G := hF.trans (hint A)
  exact ⟨(hA A).2.2, exists_isDiskColimit_of_extension B P q G hev A (hA A).2.2⟩

end BManifold
