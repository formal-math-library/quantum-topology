/-
Restriction to disks of functors into the ∞-category of homology theories.
-/
import Canon.FactorizationHomology.Models.OpenDisks
import Canon.HomologyTheories.Proofs.Currying.Basic
import Canon.Lemmas.HigherCat.UpleSubspace

/-!
# Restriction to disks and evaluation

Restriction to disks is a functor from homology theories to disk algebras.  In terms of maps of
two variables, composition with it after a functor restricts the first variable to disks, and
composition with it before one substitutes it in the second variable.

## Main results

* `HomologyTheories.exists_diskRestriction`: restriction to disks exists.
* `HomologyTheories.whiskerLeft_comp_evalAlgDisk`: evaluation after restriction to disks is
  evaluation of homology theories on disks.
* `HomologyTheories.whiskerRight_comp_whiskerLeft_comp`: if a map of two variables on manifolds
  and disk algebras is evaluation on disks, then, with restriction to disks substituted in it, it
  is evaluation of homology theories there.
* `HomologyTheories.ι_comp_lift_const_comp`: such a map restricts at each disk algebra to a map
  that extends it.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat FactorizationHomology

namespace HomologyTheories

variable (n : ℕ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1}) [IsSymmetricMonoidal q]

/-- Restriction to disks is a functor from homology theories to disk algebras, as the inclusion
of disks in manifolds is symmetric monoidal. -/
theorem exists_diskRestriction :
    ∃ ev : HomologyTheory n q ⟶ AlgDisk n q, IsDiskRestriction n q ev := by
  have hι := isSymMonFunctor_diskOp_ι.{u} n
  have hle : Subcomplex.range ((fullSubcomplex _ _).ι ≫
      (FunTensor (MfldOp.proj.{u} n) q).ι ≫ (MonoidalClosed.pre (DiskOp.{u} n).ι).app V :
        (HomologyTheory n q).obj ⟶ _) ≤
        FunTensor ((DiskOp.{u} n).ι ≫ MfldOp.proj n) q := by
    refine ((congrArg Subcomplex.range (Category.assoc _ _ _).symm).trans
      (Subcomplex.range_comp _ _)).trans_le ?_
    refine le_trans (Subcomplex.image_monotone _ ?_)
      (HigherCat.image_fibre_inf_fullSubcomplex_pre_le
        (P := IsSymMonFunctor (MfldOp.proj n) q) (DiskOp.{u} n).ι q (MfldOp.proj n)
        fun M hM => ⟨(Category.assoc _ _ _).trans (congrArg _ hM.1),
          fun e he => hM.2 _ (hι.2 e he)⟩)
    rintro Δ _ ⟨x, rfl⟩
    exact x.1.2
  exact ⟨ObjectProperty.homMk (Subcomplex.lift _ hle), Subcomplex.lift_ι _ hle⟩

/-- A square of maps into simplicial sets of maps with a restriction on one side is a square of
maps of two variables. -/
theorem whiskerLeft_comp_uncurry_eq {X W C D T : SSet.{u}} {i : W ⟶ X} {f : C ⟶ D}
    {a : D ⟶ (ihom W).obj T} {b : C ⟶ (ihom X).obj T}
    (h : f ≫ a = b ≫ (MonoidalClosed.pre i).app T) :
    W ◁ f ≫ MonoidalClosed.uncurry a = i ▷ C ≫ MonoidalClosed.uncurry b := by
  apply MonoidalClosed.curry_injective
  rw [← MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry_uncurry,
    ← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry, h]

variable {n q}

/-- Evaluation after restriction to disks is evaluation of homology theories on disks. -/
theorem whiskerLeft_comp_evalAlgDisk {ev : HomologyTheory n q ⟶ AlgDisk n q}
    (hev : IsDiskRestriction n q ev) :
    (DiskOp.{u} n : SSet.{u + 1}) ◁ ev.hom ≫ evalAlgDisk n q =
      (DiskOp.{u} n).ι ▷ (HomologyTheory n q).obj ≫ evalHomologyTheory n q :=
  whiskerLeft_comp_uncurry_eq (hev.trans (Category.assoc _ _ _).symm)

/-- A functor into homology theories followed by restriction to disks is, as a map of two
variables, that functor with the first variable restricted to disks. -/
theorem whiskerLeft_comp_diskRestriction_evalAlgDisk {ev : HomologyTheory n q ⟶ AlgDisk n q}
    (hev : IsDiskRestriction n q ev) {C : SSet.{u + 1}} {φ : C ⟶ (HomologyTheory n q).obj}
    {G : MfldOp.{u} n ⊗ C ⟶ V} (hφ : MfldOp.{u} n ◁ φ ≫ evalHomologyTheory n q = G) :
    (DiskOp.{u} n : SSet.{u + 1}) ◁ (φ ≫ ev.hom) ≫ evalAlgDisk n q =
      (DiskOp.{u} n).ι ▷ C ≫ G := by
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_comp_evalAlgDisk hev,
    whisker_exchange_assoc, hφ]

/-- If a map of two variables on manifolds and disk algebras is evaluation on disks, then, with
restriction to disks substituted in its second variable, it is evaluation of homology theories
on disks. -/
theorem whiskerRight_comp_whiskerLeft_comp {ev : HomologyTheory n q ⟶ AlgDisk n q}
    (hev : IsDiskRestriction n q ev) {G : MfldOp.{u} n ⊗ (AlgDisk n q).obj ⟶ V}
    (hres : (DiskOp.{u} n).ι ▷ (AlgDisk n q).obj ≫ G = evalAlgDisk n q) :
    (DiskOp.{u} n).ι ▷ (HomologyTheory n q).obj ≫ MfldOp.{u} n ◁ ev.hom ≫ G =
      (DiskOp.{u} n).ι ▷ (HomologyTheory n q).obj ≫ evalHomologyTheory n q := by
  rw [← whiskerLeft_comp_evalAlgDisk hev, ← hres, whisker_exchange_assoc]

/-- A map of two variables that is evaluation on disks restricts at each disk algebra to a map
that extends it. -/
theorem ι_comp_lift_const_comp {G : MfldOp.{u} n ⊗ (AlgDisk n q).obj ⟶ V}
    (hres : (DiskOp.{u} n).ι ▷ (AlgDisk n q).obj ≫ G = evalAlgDisk n q)
    (A : (AlgDisk n q).obj _⦋0⦌) :
    (DiskOp.{u} n).ι ≫ lift (𝟙 _) (SSet.const A) ≫ G = AlgDisk.toHom n q A := by
  rw [← lift_const_evalAlgDisk, ← hres, lift_whiskerRight_assoc, Category.id_comp,
    comp_lift_assoc, Category.comp_id, SSet.comp_const]

end HomologyTheories
