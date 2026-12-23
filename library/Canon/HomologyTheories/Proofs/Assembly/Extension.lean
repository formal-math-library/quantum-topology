/-
Factorization homology as a map of two variables.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.HomologyTheories.Proofs.Currying.Restriction
import Canon.HomologyTheories.Proofs.Model.DiskVertex
import Canon.HomologyTheories.Proofs.Parametrised.Extension
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.HomologyTheories.Proofs.KanExtension.Invariance

/-!
# The extension of all disk algebras at once

The evaluation of disk algebras, a map of two variables on disks and on the infinity-category
of disk algebras, extends to finitary manifolds by left Kan extension in the first variable.
At every disk algebra the extension satisfies excision and is a left Kan extension from disks.

## Main results

* `HomologyTheories.exists_extension_evalAlgDisk`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification FactorizationHomology
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The evaluation of disk algebras extends to finitary manifolds, excisively and by left Kan
extension at every disk algebra. -/
theorem exists_extension_evalAlgDisk [hq : IsSymmetricMonoidal q]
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
      LeftKanExtendedFromDisks n q F → IsExcisive n q F) :
    ∃ G : MfldOp.{u} n ⊗ (AlgDisk n q).obj ⟶ V, G ≫ q = fst _ _ ≫ MfldOp.proj n ∧
      (∀ A : (AlgDisk n q).obj _⦋0⦌,
        IsExcisive n q (atVertex A ≫ G) ∧ LeftKanExtendedFromDisks n q (atVertex A ≫ G)) ∧
      (DiskOp.{u} n).ι ▷ (AlgDisk n q).obj ≫ G = evalAlgDisk n q := by
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hin
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  have hC : Quasicategory (AlgDisk n q).obj := (AlgDisk n q).property
  let C := (AlgDisk n q).obj
  let W := (MfldOp.{u} n).fullSubcomplex_o (IsDiskVertex n)
  let W' := (MfldOp.{u} n ⊗ C).fullSubcomplex_o (prodVertices (IsDiskVertex n) C)
  obtain ⟨e, he⟩ : ∃ e : (W : SSet.{u + 1}) ≅ (DiskOp.{u} n : SSet.{u + 1}),
      e.hom ≫ (DiskOp.{u} n).ι = W.ι := by
    have key : ∀ {A B : (MfldOp.{u} n).Subcomplex}, A = B →
        ∃ e : (A : SSet.{u + 1}) ≅ (B : SSet.{u + 1}), e.hom ≫ B.ι = A.ι := by
      rintro A _ rfl
      exact ⟨Iso.refl _, Category.id_comp _⟩
    exact key (fullSubcomplex_isDiskVertex n)
  let j : (W' : SSet.{u + 1}) ⟶ (DiskOp.{u} n : SSet.{u + 1}) ⊗ C :=
    (fullSubcomplexProdIso (IsDiskVertex n)).hom ≫ e.hom ▷ C
  have hj : j ≫ (DiskOp.{u} n).ι ▷ C = W'.ι := by
    rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, he,
      ← fullSubcomplexProdIso_inv_ι, Iso.hom_inv_id_assoc]
  have hg₀ : (j ≫ evalAlgDisk n q) ≫ q = W'.ι ≫ fst _ C ≫ MfldOp.proj n :=
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ((evalAlgDisk_comp_proj n q).trans
      (whiskerRight_fst_assoc _ _ _).symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hj)))
  obtain ⟨-, -, -, g, hg, -, -, -, hgq, hcol, hres, -⟩ :=
    exists_parametrised_extension (C := C) hq hV hsmall (j ≫ evalAlgDisk n q) hg₀
  obtain ⟨G, hG, hGE⟩ := hres.exists_extension
  let k := e.inv ▷ C ≫ (fullSubcomplexProdIso (IsDiskVertex n)).inv
  have hk : k ≫ j = 𝟙 ((DiskOp.{u} n : SSet.{u + 1}) ⊗ C) := by
    simp only [k, j, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]
  have hres' : (DiskOp.{u} n).ι ▷ C ≫ G = evalAlgDisk n q := by
    rw [← Category.id_comp ((DiskOp.{u} n).ι ▷ C), ← hk, Category.assoc k j, hj, Category.assoc,
      hGE, ← Category.assoc, hk, Category.id_comp]
  have hGq : G ≫ q = fst _ C ≫ MfldOp.proj n := by
    obtain ⟨-, H, -, h₁, hH, -⟩ := id hG
    exact (congrArg (· ≫ q) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (ι₁ ≫ ·) hH).trans ((ι₁_fst_assoc _ _).trans hgq)))
  refine ⟨G, hGq, fun A => ?_, hres'⟩
  have hdisks : IsSymMonFunctor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q
      ((DiskOp.{u} n).ι ≫ atVertex A ≫ G) :=
    ι_comp_lift_const_comp hres' A ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A.2.2
  exact isExcisive_atVertex g hg hcol hG A hdisks hsymmon
    (fun b hb => (leftKanExtendedFromDisks_iff_hasSectionColimit b hb).2)
    leftKanExtendedFromDisks_of_areNaturallyEquivalentOver hexc

end HomologyTheories

end
