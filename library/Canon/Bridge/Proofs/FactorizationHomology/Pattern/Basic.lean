/-
Gluing patterns as bijections of ends and places.
-/
import Canon.Other.Proofs.FactorizationHomology.GluingPattern
import Canon.Surface.GluingPattern

/-!
# Gluing patterns of the two parts of the library

The two descriptions of a gluing pattern differ only in the type of the `2 n` ends.

## Main definitions

* `FactorizationHomology.Bridge.ofPattern`: a pattern as a bijection from ends named by a handle
  and whether it is the second end.
-/

namespace FactorizationHomology.Bridge

variable {n : ℕ}

/-- A gluing pattern as a bijection from the pairs of a handle and whether the end is the second
one. -/
def ofPattern (P : Surface.GluingPattern n) : Canon.GluingPattern n where
  place := ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).trans P.toEquiv
  lt i := P.lt' i

@[simp]
theorem ofPattern_fst (P : Surface.GluingPattern n) (i : Fin n) :
    (ofPattern P).fst i = P.toEquiv (Sum.inl i) :=
  rfl

@[simp]
theorem ofPattern_snd (P : Surface.GluingPattern n) (i : Fin n) :
    (ofPattern P).snd i = P.toEquiv (Sum.inr i) :=
  rfl

end FactorizationHomology.Bridge
