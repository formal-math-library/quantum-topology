import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Sign

namespace Fintype

abbrev TotalOrdering (T : Type*) [Fintype T] : Type _ := Fin (Fintype.card T) ≃ T

def TotalOrdering.parity {T : Type*} [Fintype T] [DecidableEq T] (x y : TotalOrdering T) :
    ZMod 2 :=
  if Equiv.Perm.sign (x.symm.trans y) = 1 then 0 else 1

end Fintype
