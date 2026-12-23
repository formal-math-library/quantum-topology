/-
Factorization homology of stratified spaces as a left adjoint: statement.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.ChainFactorization.CollarAlgebra
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.TensorPresentable

/-!
# Factorization homology is left adjoint to restriction to disks

* `FurtherTheorems.StratifiedHomology.exists_adjunction_restriction`: for a category of basics `B`,
  factorization homology is a functor from `Disk(B)`-algebras to symmetric monoidal functors on
  `B`-manifolds, and it is left adjoint to restriction along the inclusion of disks.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat BManifold

namespace FurtherTheorems.StratifiedHomology

variable (B : CategoryOfBasics) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- **Factorization homology is left adjoint to restriction to disks.**  Let `B` be a category of
basics, that is, a right fibration over the `∞`-category of all basics, and let `V` be a
⊗-presentable symmetric monoidal `∞`-category.  The singular manifolds with a `B`-structure and
the disks among them are symmetric monoidal `∞`-categories under disjoint union, and the inclusion
`ι` of disks is a symmetric monoidal functor.  There are functors

* `int` from `Disk(B)`-algebras in `V` to all symmetric monoidal functors `Mfld(B) ⟶ V`, excisive
  or not, whose value at an algebra `A` is the factorization homology of `A`: a functor `F` that
  takes every `B`-manifold `M` to `∫_M A`, the colimit of `A` over the disks over `M`, and that is
  the left Kan extension of its restriction to disks;
* `res` in the other direction, the restriction along `ι`;

and `int` is left adjoint to `res`.  So the unit `A ⟶ res (int A)` of an adjunction gives an
equivalence between the maps from `int A` to `F` and those from `A` to `res F`, for every algebra
`A` and every symmetric monoidal functor `F`.

Catalogue: qt-thm-w-part-stratified-factorization-homology-1
See more: ayala-francis-primer p.46
Convention: `Mfld(B)` is formed by all singular manifolds with a `B`-structure, finitary or not; adjunctions between ∞-categories are given by a unit and a counit with the triangle equalities; ⊗-presentable is relative to some cardinal, and small means small in the lower universe. -/
theorem exists_adjunction_restriction (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B ⊤) ∧
      IsSymmetricMonoidal (Disk.inclusion B ⊤).left.hom ∧
      IsSymMonFunctor (Disk.inclusion B ⊤).left.hom (mfldTensor.proj B ⊤)
        (Disk.inclusion B ⊤).hom.left ∧
      ∃ (int : AlgDisk B q ⊤ ⟶
          ⟨(FunTensor (mfldTensor.proj B ⊤) q : SSet.{1}), inferInstance⟩)
        (res : ⟨(FunTensor (mfldTensor.proj B ⊤) q : SSet.{1}), inferInstance⟩ ⟶ AlgDisk B q ⊤),
        (∀ A : (AlgDisk B q ⊤).obj _⦋0⦌, ∃ F : mfldTensor B ⊤ ⟶ V,
          SimplicialCategory.homEquiv' _ V F = (int.hom.app _ A).1 ∧
          IsLeftKanExtendedFromDisks B q F ∧
            ∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = F.app _ M.1 ∧
              IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        ChainFactorization.IsRestrictionAlong (Disk.inclusion B ⊤).left.hom
          (mfldTensor.proj B ⊤) q (Disk.inclusion B ⊤).hom.left res.hom ∧
        Nonempty (InfinityCat.Adjunction int res) :=
  sorry

end FurtherTheorems.StratifiedHomology
