/-
Homology theories are factorization homology of their restrictions to disks.
-/
import Canon.HomologyTheories.Proofs.Currying.Equivalence
import Canon.HomologyTheories.Proofs.Currying.Restriction
import Canon.HomologyTheories.Proofs.Parametrised.Uniqueness

/-!
# Factorization homology after restriction to disks

Where excision forces a functor on finitary manifolds to be a left Kan extension from disks,
every homology theory is, naturally in the theory, the left Kan extension of its restriction
to disks.

## Main results

* `HomologyTheories.areNaturallyEquivalentOver_evalHomologyTheory`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- If excisive functors are left Kan extensions from disks, an excisive extension of the
evaluation of disk algebras, composed with restriction to disks, is equivalent to the evaluation
of homology theories. -/
theorem areNaturallyEquivalentOver_evalHomologyTheory [hq : IsSymmetricMonoidal q]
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
    (hdet : ∀ {F : MfldOp.{u} n ⟶ V}, IsExcisive n q F → LeftKanExtendedFromDisks n q F)
    {G : MfldOp.{u} n ⊗ (AlgDisk n q).obj ⟶ V} (hG : G ≫ q = fst _ _ ≫ MfldOp.proj n)
    (hex : ∀ A : (AlgDisk n q).obj _⦋0⦌, IsExcisive n q (atVertex A ≫ G))
    (hres : (DiskOp.{u} n).ι ▷ (AlgDisk n q).obj ≫ G = evalAlgDisk n q)
    (ev : HomologyTheory n q ⟶ AlgDisk n q) (hev : IsDiskRestriction n q ev) :
    AreNaturallyEquivalentOver q ((MfldOp.{u} n ◁ ev.hom) ≫ G) (evalHomologyTheory n q) := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have : Quasicategory (HomologyTheory n q).obj := (HomologyTheory n q).property
  have h₁ : ∀ F, atVertex F ≫ (MfldOp.{u} n ◁ ev.hom) ≫ G = atVertex (ev.hom.app _ F) ≫ G :=
    fun F => by rw [lift_whiskerLeft_assoc, const_comp]
  have h₂ : ∀ F, atVertex F ≫ evalHomologyTheory n q = HomologyTheory.toHom n q F :=
    lift_const_evalHomologyTheory n q
  have hF : ∀ F, IsExcisive n q (HomologyTheory.toHom n q F) := fun F =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 F.2
  refine areNaturallyEquivalentOver_of_restrict_disks hV hsmall hsymmon
    (by rw [Category.assoc, hG, whiskerLeft_fst_assoc]) (evalHomologyTheory_comp_proj n q)
    (fun F => h₁ F ▸ (hex _).1) (fun F => h₂ F ▸ (hF F).1)
    (fun F => h₁ F ▸ hdet (hex _)) (fun F => h₂ F ▸ hdet (hF F)) ?_
  exact whiskerRight_comp_whiskerLeft_comp hev hres ▸
    AreNaturallyEquivalentOver.refl_of_quasicategory q _

end HomologyTheories

end
