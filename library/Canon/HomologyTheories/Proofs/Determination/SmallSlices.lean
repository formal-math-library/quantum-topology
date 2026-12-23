/-
Homology theories are left Kan extensions from disks, given small sifted parts of the disks over
every manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.Colimits
import Canon.HomologyTheories.Proofs.Determination.Basic
import Canon.HomologyTheories.Proofs.Parametrised.Restriction

/-!
# Homology theories as left Kan extensions from disks

When the disks over every family of manifolds have small sifted right anodyne parts and the
target is compatible with small sifted colimits, the colimits that the extension from disks
needs exist, and the extension of an excisive functor is symmetric monoidal and so excisive.

## Main results

* `HomologyTheories.leftKanExtendedFromDisks_of_isExcisive_of_small`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]

/-- Excisive functors are left Kan extensions from disks when the disks detect invertibility, the
disks over the families have small sifted right anodyne parts, and sections with colimit cocones
give symmetric monoidal left Kan extensions that are excisive. -/
theorem leftKanExtendedFromDisks_of_isExcisive_of_small
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → InfinityCat.IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hsmall : ∀ x, ¬ IsDiskVertex n x → ∃ (K : SSet.{u + 1})
      (i : K ⟶ (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1})),
      (∀ m, Small.{u} (K.obj m)) ∧ InfinityCat.IsSifted K ∧ SSet.IsSifted_o K ∧
        SSet.rightAnodyne i)
    (hdetect : DisksDetectInvertible n q)
    (hsymmon : ∀ (b : MfldOp.{u} n ⟶ elements q)
      (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = MfldOp.proj n),
      (∀ x, HasSectionColimit (IsDiskVertex n) b hb x) →
      IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
        ((DiskOp.{u} n).ι ≫ b ≫ elementsToTotal q) →
      IsSymMonFunctor (MfldOp.proj.{u} n) q (b ≫ elementsToTotal q))
    (hexc : ∀ {F : MfldOp.{u} n ⟶ V}, IsSymMonFunctor (MfldOp.proj.{u} n) q F →
      LeftKanExtendedFromDisks n q F → IsExcisive n q F)
    {F : MfldOp.{u} n ⟶ V} (hF : IsExcisive n q F) :
    LeftKanExtendedFromDisks n q F := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  refine leftKanExtendedFromDisks_of_isExcisive hdetect (fun l hl x hx => ?_) hF
    fun b hb hcolb hres => ?_
  · obtain ⟨K, i, hs, hK, hK', hi⟩ := hsmall x hx
    exact exists_isColimitCylinder_of_rightAnodyne hq i hi hK' (hV K hs hK) _ _
  have hdisks : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q ((DiskOp.{u} n).ι ≫ F) :=
    ⟨by rw [Category.assoc, hF.1.1], fun e he => hF.1.2 _ ((isSymMonFunctor_diskOp_ι n).2 e he)⟩
  have hsym := hsymmon b hb hcolb
    (isSymMonFunctor_of_areNaturallyEquivalentOver hin hdisks hres.symm_of_nerve)
  exact hexc hsym ((leftKanExtendedFromDisks_iff_hasSectionColimit b hb).2 fun M => hcolb _)

end HomologyTheories

end
