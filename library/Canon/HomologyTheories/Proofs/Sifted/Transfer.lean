/-
The disks over a manifold in the coherent nerve of manifolds and in `MfldOp n`.
-/
import Canon.HomologyTheories.Proofs.Descent.OrderCocone
import Canon.HomologyTheories.Proofs.Descent.UnderlyingNerve
import Canon.HomologyTheories.Proofs.Small.MemberSlices

/-!
# Siftedness of the disks over a manifold in `MfldOp n`

The isomorphism from the coherent nerve of finitary manifolds to the underlying ∞-category of
`MfldOp n` carries the slice of disks over a manifold to the slice of disks over this manifold,
so the latter is sifted when the former is.

## Main results

* `HomologyTheories.isSifted_memberSlice_of_nerve`: the transfer.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology
open FactorizationHomology.IsFactorizationHomology (mfldVertex)

noncomputable section

namespace HomologyTheories

variable {n : ℕ}

/-- If the disks over a manifold in the coherent nerve of finitary manifolds are sifted, so are
those over it in the underlying ∞-category of `MfldOp n`. -/
theorem isSifted_memberSlice_of_nerve (M : Mfld.{u} n)
    (hS : SSet.IsSifted_o (SSet.overVertex.fullSlice (MfldCat.nerveVertex M)
      MfldCat.IsNerveDiskVertex : SSet.{u + 1})) :
    SSet.IsSifted_o (memberSlice M : SSet.{u + 1}) := by
  let f := simpToUnderlying.{u} n
  let x := MfldCat.nerveVertex M
  have hpre := preimage_sliceMap_fullSlice f (preimage_disksPart n) x
  rw [← hpre] at hS
  have e := SSet.preimageSubcomplexIso (asIso (SSet.overVertex.sliceMap f x))
    ((disksPart n).preimage (SSet.overVertex.forget (f.app _ x)))
  have key : ∀ v, v = mfldVertex n M →
      SSet.IsSifted_o ((disksPart n).preimage (SSet.overVertex.forget v) : SSet.{u + 1}) →
        SSet.IsSifted_o (memberSlice M : SSet.{u + 1}) := by
    rintro _ rfl h
    exact h
  exact key _ (simpToUnderlying_vertex M) (@SSet.IsSifted_o.of_isIso _ _ hS e.hom e.isIso_hom)

end HomologyTheories

end
