/-
Disk algebras and homology theories, in every dimension in which excision determines a functor.
-/
import Canon.HomologyTheories.Proofs.Assembly.Extension
import Canon.HomologyTheories.Proofs.Assembly.Uniqueness
import Canon.HomologyTheories.Proofs.Currying.AdjointEquivalence

/-!
# The adjoint equivalence in the dimensions with determination

Let `n` be a dimension in which the disks over the families of manifolds have small sifted parts,
left Kan extensions from disks are symmetric monoidal and excisive, and excisive functors are
left Kan extensions from disks.  Then factorization homology and restriction to disks are an
adjoint equivalence between disk algebras and homology theories.

## Main results

* `HomologyTheories.exists_adjointEquivalence_of_determination`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- If excisive functors are left Kan extensions from disks, and those are symmetric monoidal and
excisive, then factorization homology and restriction to disks are an adjoint equivalence. -/
theorem exists_adjointEquivalence_of_determination [hq : IsSymmetricMonoidal q]
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hsmall : ∀ x, ¬ IsDiskVertex n x → ∃ (K : SSet.{u + 1})
      (i : K ⟶ (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
        SSet.rightAnodyne i)
    (hsymmon : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
        ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q))
    (hexc : ∀ {F : MfldOp.{u} n ⟶ V}, IsSymMonFunctor (MfldOp.proj.{u} n) q F →
      LeftKanExtendedFromDisks n q F → IsExcisive n q F)
    (hdet : ∀ {F : MfldOp.{u} n ⟶ V}, IsExcisive n q F → LeftKanExtendedFromDisks n q F) :
    ∃ (int : AlgDisk n q ⟶ HomologyTheory n q) (ev : HomologyTheory n q ⟶ AlgDisk n q)
      (adj : InfinityCat.Adjunction int ev),
      (∀ A (F : MfldOp.{u} n ⟶ V), F = HomologyTheory.toHom n q (int.hom.app _ A) →
        (∀ (M : TopCat.{u}) (hM : IsFinitaryManifold n M),
          IsFactorizationHomology n q A ⟨M, hM⟩ F) ∧ LeftKanExtendedFromDisks n q F) ∧
        IsDiskRestriction n q ev ∧ adj.IsAdjointEquivalence := by
  obtain ⟨G, hG, hex, hres⟩ := exists_extension_evalAlgDisk hV hsmall hsymmon hexc
  obtain ⟨int, ev, adj, hint, hev, hadj⟩ := exists_adjointEquivalence_of_extension n q G hG
    (fun A => (hex A).1) hres
    (areNaturallyEquivalentOver_evalHomologyTheory hV hsmall hsymmon hdet hG
      (fun A => (hex A).1) hres)
  refine ⟨int, ev, adj, fun A F hF => ?_, hev, hadj⟩
  have hk : LeftKanExtendedFromDisks n q F := by
    rw [hF, hint]
    exact (hex A).2
  refine ⟨fun M hM => isFactorizationHomology_of_restriction_eq hk A ?_ ⟨M, hM⟩, hk⟩
  rw [hF, hint]
  exact (ι_comp_lift_const_comp hres A).symm

end HomologyTheories

end
