/-
Irreducible representations of the Drinfeld double of a semisimple Hopf algebra: statement.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Irreducible representations of the Drinfeld double: statement

* `FurtherTheorems.SemisimpleDouble.finrank_dvd_of_isSimpleModule`: the dimension of a simple module
  of the Drinfeld double of a semisimple Hopf algebra divides the dimension of the Hopf algebra.
-/

namespace FurtherTheorems.SemisimpleDouble

open Module

universe u v w

/-- **Dimensions of simple modules of a Drinfeld double** (Etingof and Gelaki).  Let `H` be a
semisimple Hopf algebra of finite dimension over an algebraically closed field `k` of
characteristic zero.  The Drinfeld double `D(H)` has dimension `(dim H) ^ 2`, and the dimension of
every simple left module of `D(H)` divides `dim H`, not only this square.

Catalogue: qt-thm-w-part-kaplansky-sixth-conjecture-1 -/
theorem finrank_dvd_of_isSimpleModule
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] :
    finrank k (Hopf.DrinfeldDouble k H) = finrank k H ^ 2 ∧
      ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module (Hopf.DrinfeldDouble k H) V]
        [@IsScalarTower k (Hopf.DrinfeldDouble k H) V
          (@Algebra.toSMul k (Hopf.DrinfeldDouble k H) _
            (@Ring.toSemiring (Hopf.DrinfeldDouble k H) inferInstance) inferInstance) _ _],
        IsSimpleModule (Hopf.DrinfeldDouble k H) V → finrank k V ∣ finrank k H := sorry

end FurtherTheorems.SemisimpleDouble
