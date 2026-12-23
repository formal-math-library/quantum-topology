import Canon.Lemmas.CobordismGeneral.Models.PathChains
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Chains of a preorder and its nerve

The simplicial set of monotone maps out of the finite linear orders into a preorder is the nerve
of the preorder seen as a category: a monotone map is a functor between the categories of the
orders.

## Main definitions

* `CobordismGeneral.Models.chainsIsoNerve`: the isomorphism.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral.Models

/-- The chains of a preorder are the simplices of its nerve. -/
def chainsIsoNerve (A : Type) [Preorder A] : chains A ≅ nerve A :=
  NatIso.ofComponents
    (fun q => (OrderHom.equivFunctor (X := Fin (q.unop.len + 1)) (Y := A)).toIso)
    fun _ => rfl

end CobordismGeneral.Models
