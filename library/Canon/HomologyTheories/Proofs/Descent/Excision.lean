/-
Functors left Kan extended from disks satisfy excision.
-/
import Canon.HomologyTheories.Proofs.Descent.DiskDescent
import Canon.HomologyTheories.Proofs.Descent.ExcisionColimit

/-!
# Left Kan extensions from disks satisfy ⊗-excision

The values of a functor that is left Kan extended from disks have descent along disks at every
manifold, and so the preimages of the disc-like sets of a collar-gluing form a colimit.

## Main results

* `HomologyTheories.isExcisive_of_leftKanExtendedFromDisks`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

open CategoryTheory Simplicial Opposite FactorizationHomology InfinityCat

universe u

noncomputable section

namespace HomologyTheories

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {F : MfldOp.{u} n ⟶ V}

/-- **Excision.**  A symmetric monoidal functor on finitary manifolds that is left Kan extended
from disks satisfies ⊗-excision. -/
theorem isExcisive_of_leftKanExtendedFromDisks (hF : IsSymMonFunctor (MfldOp.proj n) q F)
    (hlan : LeftKanExtendedFromDisks n q F) : IsExcisive n q F :=
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  isExcisive_of_hasDiskDescent hF fun M ↦
    hasDiskDescent_of_leftKanExtendedFromDisks hF.1 hlan M

end HomologyTheories

end
