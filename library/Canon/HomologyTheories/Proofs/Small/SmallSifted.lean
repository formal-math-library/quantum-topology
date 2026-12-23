/-
Small sifted parts of the disks over a family of manifolds.
-/
import Canon.HomologyTheories.Proofs.Model.DiskVertex
import Canon.HomologyTheories.Proofs.Small.MemberSlices
import Canon.HomologyTheories.Proofs.Small.SiftedRetract
import Canon.HomologyTheories.Proofs.Small.SmallSlices
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.VertexSlices

/-!
# Small sifted parts of the disks over a family

When the disks over every manifold are sifted, the disks over a family of manifolds contain a
small sifted simplicial set by a right anodyne map.  So a symmetric monoidal infinity-category
compatible with small sifted colimits has colimits of the diagrams on these disks.

## Main results

* `HomologyTheories.exists_small_sifted_diskSlice`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- If the disks over every manifold are sifted, the disks over a family of manifolds have a
small sifted part with right anodyne inclusion. -/
theorem exists_small_sifted_diskSlice
    (hS : ∀ M : Mfld.{u} n, SSet.IsSifted_o (memberSlice M : SSet.{u + 1}))
    (x : (MfldOp.{u} n) _⦋0⦌) :
    ∃ (K' : SSet.{u + 1})
      (i : K' ⟶ (Canon.RelativeExtension.slice (IsDiskVertex n) x : SSet.{u + 1})),
      (∀ m, Small.{u} (K'.obj m)) ∧ InfinityCat.IsSifted K' ∧ SSet.IsSifted_o K' ∧
        SSet.rightAnodyne i := by
  obtain ⟨K, i, hsmall, hK, hK', hi⟩ := exists_small_sifted_rightAnodyne_pi
    (fun j : Fin (MfldOp.family x).1 => (memberSlice ((MfldOp.family x).2 j) : SSet.{u + 1}))
    (fun j => hS _) (fun j => exists_small_retract_memberSlice _)
  obtain ⟨e⟩ := nonempty_disksFibreIso x
  exact ⟨K, i ≫ e.hom ≫ (fibre (slicePart (MfldOp.proj n) x (IsDiskVertex n))
    (SSet.overVertex.idVertex ((MfldOp.proj n).app _ x))).ι, hsmall, hK, hK',
    SSet.rightAnodyne.comp_mem _ _ hi (SSet.rightAnodyne.comp_mem _ _
      (SSet.rightAnodyne.of_isIso _) (rightAnodyne_fibre_diskSlice n x))⟩

end HomologyTheories
