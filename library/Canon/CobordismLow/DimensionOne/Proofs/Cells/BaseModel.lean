import Canon.CobordismLow.DimensionOne.Proofs.Cells.BaseClosure
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Closure
import Canon.CobordismLow.DimensionOne.Proofs.Cells.PairingData

/-!
# A pairing generates the straight components and caps

The diagram of a pairing is local in the families isomorphic to its images, and these are local
among all families of straight components and caps by the closure lemma.

## Main results

* `CobordismLow.DimensionOne.Cells.isLocal_baseToBase`: a pairing is local among straight
  components and caps.
-/

open CategoryTheory HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

/-- The diagram of a pairing is local among the families of straight components and caps. -/
theorem isLocal_baseToBase : IsLocal baseToBase :=
  isLocal_baseToPairs.comp (isLocal_closure pairClass_le_baseClass
    (fun _ hW h ↦ mem_pairClass_of_size_le_one hW h)
    (fun _ _ h₂ hφ h ↦ pairClass_of_merge h₂ hφ h)
    fun _ _ _ hφ h ↦ baseClass_of_merge hφ h)

end CobordismLow.DimensionOne.Cells
