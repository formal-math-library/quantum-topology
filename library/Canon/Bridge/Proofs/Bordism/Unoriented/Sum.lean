/-
Disjoint unions of unoriented bordisms in the two parts of the library.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Bordism.Unoriented.Monoidal

/-!
# Disjoint unions of unoriented bordisms in the two parts of the library

The copy of a disjoint union of bordisms is, by the identity of the points, the disjoint union of
the copies.

## Main results

* `Unoriented.BordismB.isEquivalent_sum_toOther`: the equivalence.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedManifold m} (W : BordismB M N) (W' : BordismB M' N')

/-- The sum of the two identities onto the copies. -/
def sumCopyMap :
    (W.sum W').carrier ≃ₘ^∞⟮𝓡∂ (m + 1), Canon.collarModel m⟯
      W.toOther.carrier ⊕ W'.toOther.carrier where
  toEquiv := Equiv.sumCongr W.toOtherDiffeomorph.toEquiv W'.toOtherDiffeomorph.toEquiv
  contMDiff_toFun := ContMDiff.sumElim
    (ContMDiff.inl.comp W.toOtherDiffeomorph.contMDiff)
    (ContMDiff.inr.comp W'.toOtherDiffeomorph.contMDiff)
  contMDiff_invFun := ContMDiff.sumElim
    (ContMDiff.inl.comp W.toOtherDiffeomorph.symm.contMDiff)
    (ContMDiff.inr.comp W'.toOtherDiffeomorph.symm.contMDiff)

/-- **Disjoint unions in the two parts of the library.**  The copy of a disjoint union is the disjoint union
of the copies. -/
theorem isEquivalent_sum_toOther :
    (W.sum W').toOther.IsEquivalent (W.toOther.sum W'.toOther) :=
  ⟨(W.sum W').toOtherDiffeomorph.symm.trans (W.sumCopyMap W'),
    fun _ => .of_forall fun ⟨x, t⟩ => by rcases x with x | x <;> rfl,
    fun _ => .of_forall fun ⟨x, t⟩ => by rcases x with x | x <;> rfl⟩

end BordismB

end

end Unoriented
