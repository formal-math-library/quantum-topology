/-
The formal quantum group is adically separated and complete.
-/
import Canon.QuantumGroup.Uh
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The formal quantum group is `ℏ`-adically separated and complete
-/

namespace Export

open QuantumGroup

/-- For a field `k` of characteristic zero and a Cartan datum `C`, the formal quantized enveloping
algebra `U_ℏ` over `k⟦ℏ⟧`, at `q = e^{tℏ}`, is `ℏ`-adically separated and complete as a
`k⟦ℏ⟧`-module: only zero lies in all `ℏ ^ n U_ℏ`, and every Cauchy sequence has a limit.

Catalogue: qt-thm-w-export-isadiccomplete
Convention: `k` has characteristic zero, without which the exponentials in the relations are not defined; `q = e^{tℏ}` for any power series `t`, so that `t = 1/2` gives `q_i = e^{d_i ℏ/2}` and `t = 1` gives `q_i = e^{d_i ℏ}`; complete is Mathlib's adic completeness, whose Cauchy sequences have `x_m ≡ x_n` modulo `ℏ ^ m` for `m ≤ n`. -/
theorem isAdicComplete_uhB {I : Type*} (k : Type*) [Field k] [CharZero k] (C : CartanDatum I)
    (t : PowerSeries k) :
    IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries k)}) (UhB k C t) :=
  sorry

end Export
