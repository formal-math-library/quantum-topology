/-
Factorization homology of stratified spaces as a left adjoint: proof.
-/
import Canon.Lemmas.FurtherTheorems.DiskRestriction.Proofs.Manifolds
import Canon.FurtherTheorems.StratifiedHomology.Statements

/-!
# Factorization homology is left adjoint to restriction to disks: proof

* `FurtherTheorems.StratifiedHomology.exists_adjunction_restriction_proved`: factorization homology
  is left adjoint to restriction along the inclusion of disks.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat BManifold

namespace FurtherTheorems.StratifiedHomology

variable (B : CategoryOfBasics) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- Proof of `FurtherTheorems.StratifiedHomology.exists_adjunction_restriction`.

Route: the primer takes the result from Ayala–Francis–Tanaka, Theorem 2.15, which applies a
criterion for symmetric monoidal left Kan extensions (Lemma 2.16) to three facts on disks.

* The criterion is `FurtherTheorems.DiskRestriction.exists_adjunction`.
* The disks over a manifold have a small final part that is weakly contractible:
  `BManifold.isSmallContractibleShape_memberDiskSlice`.
* The disks over a family are the product of those over its members:
  `BManifold.splitsInto_diskFamilies`.
* Disjoint unions push disks forward cofinally:
  `BManifold.exists_lift_hasCofinalCylinder`.

They are put together in `FurtherTheorems.DiskRestriction.exists_adjunction_algDisk`.  Departures: the
published criterion obtains the adjoint from Kan extensions of single functors, while here the
evaluation of all algebras is extended at once, as a family with a parameter
(`FurtherTheorems.DiskRestriction.exists_kanFamily`), so that the left adjoint is a strict section of
restriction and the unit is the identity. -/
theorem exists_adjunction_restriction_proved (κ : Cardinal.{0})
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
        Nonempty (InfinityCat.Adjunction int res) := by
  obtain ⟨int, res, ⟨adj, -⟩, hres, hint⟩ := DiskRestriction.exists_adjunction_algDisk B ⊤ q κ hV
  refine ⟨isSymmetricMonoidal_mfldTensor B ⊤, isSymmetricMonoidal_diskProj B ⊤,
    isSymMonFunctor_diskι B ⊤, int, res, fun A => ?_, hres, ⟨adj⟩⟩
  obtain ⟨F, hF, -, -, hKan, hcol⟩ := hint A
  exact ⟨F, hF, hKan, hcol⟩

end FurtherTheorems.StratifiedHomology
