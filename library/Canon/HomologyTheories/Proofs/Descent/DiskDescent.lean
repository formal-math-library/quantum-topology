/-
Left Kan extensions from disks have descent along disks.
-/
import Canon.HomologyTheories.Proofs.Descent.DiscFinality
import Canon.HomologyTheories.Proofs.Descent.OrderCocone
import Canon.HomologyTheories.Proofs.Descent.SlimCocone
import Canon.HomologyTheories.Proofs.Descent.UnderlyingNerve

/-!
# Left Kan extensions from disks have descent along disks

A functor on finitary manifolds that is left Kan extended from disks takes at a manifold, and at
each of its finitary open subsets, the value that is the colimit over the disks in the members of
any family of open subsets with a member around each finite set of points.

## Main results

* `HomologyTheories.hasDiskDescent_of_leftKanExtendedFromDisks`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat TopologicalSpace
open FactorizationHomology
open FactorizationHomology.IsFactorizationHomology (mfldVertex)
open InfinityCat.altSliceOver (slimCocone ι₁_slimCocone)
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {F : MfldOp.{u} n ⟶ V}

/-- **Descent along disks.** The map of underlying ∞-categories of a functor that is left Kan
extended from disks has descent along disks at every finitary manifold. -/
theorem hasDiskDescent_of_leftKanExtendedFromDisks (hF : F ≫ q = MfldOp.proj n)
    (hlan : LeftKanExtendedFromDisks n q F) (M : Mfld.{u} n) :
    HasDiskDescent (underlyingMap F hF) M := by
  intro a 𝒰 hle hcover
  let θ := simpToUnderlying.{u} n
  let G := underlyingMap F hF
  let x := objectVertex ((opensCat M).obj a)
  have hv : θ.app _ x = mfldVertex n (opensMfld a) := simpToUnderlying_vertex (opensMfld a)
  have hs : SSet.IsColimitCylinder (((disksPart n).preimage
      (SSet.overVertex.forget (θ.app _ x))).ι ▷ Δ[1] ≫ slimCocone _ ≫ G)
      (G.app _ (θ.app _ x)) := by
    rw [hv]
    exact isColimitCylinder_slimCocone_disksPart hF hlan (opensMfld a)
  have hκ : SSet.ι₁ ≫ SSet.overVertex.sliceMap θ x ▷ Δ[1] ≫ slimCocone _ ≫ G =
      SSet.const (G.app _ (θ.app _ x)) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% (ι₁_slimCocone (θ.app _ x)), SSet.const_comp,
      SSet.comp_const]
  have h := isColimitCylinder_orderSlim_diskOpensIn a 𝒰 hle hcover hκ
    (isColimitCylinder_fullSlice_of_isIso θ (preimage_disksPart n) x hs)
  dsimp only [x, Functor.comp_obj] at h
  rw [reassoc_of% (orderSlim_sliceMap_slimCocone (opensCat M) a
    (SSet.partIncl (diskOpensIn 𝒰)) (fun b ↦ diskOpensIn_le hle b.1 b.2) θ (opensMap M)
    fun _ c ↦ simpToUnderlying_opens M c)] at h
  have he : (opensMap M).app _ (SSet.elementVertex a) = θ.app _ x :=
    (opensMap_app M a).trans hv.symm
  exact (congrArg (G.app _) he).symm ▸ h

end HomologyTheories

end
